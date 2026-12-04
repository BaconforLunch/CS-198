From Stdlib Require Export Strings.String.
From Logic Require Import Expr.
From Logic Require Import Maps.

(** Copied from PLF Imp.v *)

Module NonLocalImp.

Inductive result : Type :=
  | SNorm
  | SBreak
  | SCont
  | SExn
  | SRet (v : nat)
  .

Inductive com : Type :=
  | CSkip
  | CBreak
  | CAsgn (x : string) (a : aexp)
  | CSeq (c1 c2 : com)
  | CIf (b : bexp) (c1 c2 : com)
  | CWhile (b : bexp) (c : com)
  | CThrow 
  | CTry (c1 c2 : com)
  | CReturn (a : aexp)
  | CContinue
  .

Declare Custom Entry com. 

Notation "x" := x 
  (in custom com at level 0, x constr at level 0).
Notation "( x )" := x 
  (in custom com, x at level 99).
Notation "<{ e }>" := e 
  (at level 0, e custom com at level 99).

Notation "f x .. y" := (.. (f x) .. y)
  (in custom com at level 0, only parsing, f constr at level 0, x constr at level 1, y constr at level 1).
Notation "x + y"   := (APlus x y) 
  (in custom com at level 50, left associativity).
Notation "x - y"   := (AMinus x y) 
  (in custom com at level 50, left associativity).
Notation "x * y"   := (AMult x y) 
  (in custom com at level 40, left associativity).
Notation "'true'"  := true (at level 1).
Notation "'true'"  := BTrue 
  (in custom com at level 0).
Notation "'false'" := false (at level 1).
Notation "'false'" := BFalse 
  (in custom com at level 0).
Notation "x <= y"  := (BLe x y) 
  (in custom com at level 70, no associativity).
Notation "x > y"   := (BGt x y) 
  (in custom com at level 70, no associativity).
Notation "x = y"   := (BEq x y) 
  (in custom com at level 70, no associativity).
Notation "x <> y"  := (BNeq x y) 
  (in custom com at level 70, no associativity).
Notation "x && y"  := (BAnd x y) 
  (in custom com at level 80, left associativity).
Notation "'~' b"   := (BNot b) 
  (in custom com at level 75, right associativity).

Notation "'skip'" := CSkip 
  (in custom com at level 0).
Notation "'break'" := CBreak 
  (in custom com at level 0).
Notation "'continue'" := CContinue 
  (in custom com at level 0).
Notation "'throw'" := CThrow 
  (in custom com at level 0).

Notation "'let' x ':=' y" := (CAsgn x y)
  (in custom com at level 10, x constr, y constr, no associativity).
Notation "'return' x" := (CReturn x) 
  (in custom com at level 88, x constr).
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99, left associativity).
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99, left associativity).
Notation "'try' x 'catch' y 'end'" := (CTry x y)
  (in custom com at level 89, x at level 99, y at level 99, left associativity).
Notation "x ; y" := (CSeq x y) 
  (in custom com at level 90, right associativity).

Reserved Notation
  "st0 '=[' c ']=>' st1"
  (at level 40, c custom com at level 99,
  st0 constr, st1 constr at next level,
  format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1 ']'").

Inductive ceval : com -> state -> (state * result) -> Prop :=
  | E_Skip : forall st,
    st =[ skip ]=> (st, SNorm)
  | E_Break : forall st,
    st =[ break ]=> (st, SBreak)
  | E_Continue : forall st,
    st =[ continue ]=> (st, SCont)
  | E_Throw : forall st,
    st =[ throw ]=> (st, SExn)
  | E_Return : forall st a n,
    aeval st a = n ->
    st =[ return a ]=> (st, SRet n)
  | E_Asgn  : forall st a n x,
    aeval st a = n ->
    st =[ let x := a ]=> ((x !-> n ; st), SNorm)
  
  | E_SeqNorm : forall c1 c2 st st' st'' r2,
    st  =[ c1 ]=> (st', SNorm)  ->
    st' =[ c2 ]=> (st'', r2) ->
    st  =[ c1 ; c2 ]=> (st'', r2)
  | E_SeqShort : forall c1 c2 st st' r1,
    st  =[ c1 ]=> (st', r1) ->
    r1 <> SNorm ->
    st  =[ c1 ; c2 ]=> (st', r1)

  | E_IfTrue : forall st st' b c1 c2 r,
    beval st b = true ->
    st =[ c1 ]=> (st', r) ->
    st =[ if b then c1 else c2 end]=> (st', r)
  | E_IfFalse : forall st st' b c1 c2 r,
    beval st b = false ->
    st =[ c2 ]=> (st', r) ->
    st =[ if b then c1 else c2 end]=> (st', r)

  | E_WhileFalse : forall b st c,
    beval st b = false ->
    st =[ while b do c end ]=> (st, SNorm)
  | E_WhileTrue : forall b st st' st'' c r1 rn,
    beval st b = true ->
    st  =[ c ]=> (st', r1) ->
    (r1 = SNorm \/ r1 = SCont) ->
    st' =[ while b do c end ]=> (st'', rn) ->
    st  =[ while b do c end ]=> (st'', rn)
  | E_WhileBreak : forall b st st' c,
    beval st b = true ->
    st  =[ c ]=> (st', SBreak) ->
    st  =[ while b do c end ]=> (st', SNorm)
  | E_WhileStop : forall b st st' c r,
    beval st b = true ->
    st  =[ c ]=> (st', r) ->
    r <> SNorm -> r <> SCont -> r <> SBreak ->
    st  =[ while b do c end ]=> (st', r)
  
  | E_TryNorm : forall st st' c1 c2 r,
    st  =[ c1 ]=> (st', r) ->
    r <> SExn ->
    st  =[ try c1 catch c2 end ]=> (st', r)
  | E_TryCatch : forall st st' st'' c1 c2 r,
    st  =[ c1 ]=> (st', SExn) ->
    st' =[ c2 ]=> (st'', r) ->
    st  =[ try c1 catch c2 end ]=> (st'', r)

  where "st0 =[ c ]=> st1" := (ceval c st0 st1).


Check <{ skip }>.
Check <{ break }>.
Check <{ continue }>.
Check <{ throw }>.
Check <{ let X := 0 }>.
Check <{ let X := Y }>.
Check <{ return 42 }>.
Check <{ return X }>.
Check <{ let X := 1; let Y := 2; return X }>.

Check <{
  if (BEq X 0) then
    let X := 1;
    break
  else
    continue
  end
}>.

Check <{
  while (BLe X 10) do
    if (BEq X 5) then
      break
    else
      let X := APlus X 1
    end
  end
}>.

Check <{
  try
    if (BEq Y 0) then
      throw
    else
      let Z := AMinus Y 1
    end;
    return Z
  catch
    let Z := 0;
    return Z
  end
}>.

Definition my_subprog : com := <{ let X := APlus X 1 }>.
Check <{ my_subprog; (let Y := X; skip) }>.

Example ceval_example1:
  empty_st =[
    let X := 2;
    if (X <= 1) then 
      let Y := 3
    else 
      let Z := 4
    end
  ]=> ((Z !-> 4 ; X !-> 2), SNorm).
Proof. 
  eapply E_SeqNorm.
  {
    apply E_Asgn. 
    reflexivity.
  }
  {
    apply E_IfFalse.
    { reflexivity. }
    { 
      apply E_Asgn. 
      reflexivity. 
    }
  }
Qed.

End NonLocalImp.

