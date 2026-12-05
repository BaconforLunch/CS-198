From Stdlib Require Export Strings.String.
From Logic Require Import Expr.
From Logic Require Import Maps.

(** Copied from PLF Imp.v *)

Inductive result : Type :=
  | RNorm
  | RBreak
  | RCont
  | RExn
  | RRet (v : nat)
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
  | CChoice (c1 c2 : com)
  .

Declare Custom Entry com. 

Notation "'true'"  := true (at level 1).
Notation "'true'"  := BTrue 
  (in custom com at level 0).
Notation "'false'" := false (at level 1).
Notation "'false'" := BFalse 
  (in custom com at level 0).
Notation "x" := x 
  (in custom com at level 0, x constr at level 0).
Notation "( x )" := x 
  (in custom com, x at level 99).
Notation "<{ e }>" := e 
  (at level 0, e custom com at level 99).
Notation "f x .. y" := (.. (f x) .. y)
  (in custom com at level 0, only parsing, f constr at level 0, x constr at level 1, y constr at level 1).
Notation "x * y"   := (AMult x y) 
  (in custom com at level 40, left associativity).
Notation "x + y"   := (APlus x y) 
  (in custom com at level 50, left associativity).
Notation "x - y"   := (AMinus x y) 
  (in custom com at level 50, left associativity).
Notation "x <= y"  := (BLe x y) 
  (in custom com at level 55, no associativity).
Notation "x > y"   := (BGt x y) 
  (in custom com at level 55, no associativity).
Notation "x = y"   := (BEq x y) 
  (in custom com at level 55, no associativity).
Notation "x <> y"  := (BNeq x y) 
  (in custom com at level 55, no associativity).
Notation "'~' b"   := (BNot b) 
  (in custom com at level 60, right associativity).
Notation "x && y"  := (BAnd x y) 
  (in custom com at level 65, left associativity).

Notation "'skip'" := CSkip 
  (in custom com at level 0).
Notation "'break'" := CBreak 
  (in custom com at level 0).
Notation "'continue'" := CContinue 
  (in custom com at level 0).
Notation "'throw'" := CThrow 
  (in custom com at level 0).

Notation "'let' x ':=' y" := (CAsgn x y)
  (in custom com at level 85, x constr at level 0, y at level 85, no associativity).
Notation "'return' x" := (CReturn x) 
  (in custom com at level 88, x at level 85).
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99, left associativity).
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99, left associativity).
Notation "'try' x 'catch' y 'end'" := (CTry x y)
  (in custom com at level 89, x at level 99, y at level 99, left associativity).
Notation "x ; y" := (CSeq x y) 
  (in custom com at level 90, right associativity).
Notation "x '|' y" := (CChoice x y)
  (in custom com at level 91, left associativity).

Reserved Notation
  "st0 '=[' c ']=>' st1_r"
  (at level 40, c custom com at level 99, st0 constr, st1_r constr at next level, format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1_r ']'").

Inductive ceval : com -> state -> (state * result) -> Prop :=
  | E_Skip : forall st,
    st =[ skip ]=> (st, RNorm)
  | E_Break : forall st,
    st =[ break ]=> (st, RBreak)
  | E_Continue : forall st,
    st =[ continue ]=> (st, RCont)
  | E_Throw : forall st,
    st =[ throw ]=> (st, RExn)
  | E_Return : forall st a n,
    aeval st a = n ->
    st =[ return a ]=> (st, RRet n)
  | E_Asgn  : forall st a n x,
    aeval st a = n ->
    st =[ let x := a ]=> ((x !-> n ; st), RNorm)
  
  | E_SeqNorm : forall c1 c2 st st' st'' r2,
    st  =[ c1 ]=> (st', RNorm)  ->
    st' =[ c2 ]=> (st'', r2) ->
    st  =[ c1 ; c2 ]=> (st'', r2)
  | E_SeqShort : forall c1 c2 st st' r1,
    st  =[ c1 ]=> (st', r1) ->
    r1 <> RNorm ->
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
    st =[ while b do c end ]=> (st, RNorm)
  | E_WhileTrue : forall b st st' st'' c r1 rn,
    beval st b = true ->
    st  =[ c ]=> (st', r1) ->
    (r1 = RNorm \/ r1 = RCont) ->
    st' =[ while b do c end ]=> (st'', rn) ->
    st  =[ while b do c end ]=> (st'', rn)
  | E_WhileBreak : forall b st st' c,
    beval st b = true ->
    st  =[ c ]=> (st', RBreak) ->
    st  =[ while b do c end ]=> (st', RNorm)
  | E_WhileStop : forall b st st' c r,
    beval st b = true ->
    st  =[ c ]=> (st', r) ->
    r <> RNorm -> r <> RCont -> r <> RBreak ->
    st  =[ while b do c end ]=> (st', r)
  
  | E_TryNorm : forall st st' c1 c2 r,
    st  =[ c1 ]=> (st', r) ->
    r <> RExn ->
    st  =[ try c1 catch c2 end ]=> (st', r)
  | E_TryCatch : forall st st' st'' c1 c2 r,
    st  =[ c1 ]=> (st', RExn) ->
    st' =[ c2 ]=> (st'', r) ->
    st  =[ try c1 catch c2 end ]=> (st'', r)
  
  | E_ChoiceL : forall st st' c1 c2 r,
    st  =[ c1 ]=> (st', r) ->
    st  =[ c1 | c2 ]=> (st', r)
  | E_ChoiceR : forall st st' c1 c2 r,
    st  =[ c2 ]=> (st', r) ->
    st  =[ c1 | c2 ]=> (st', r)

  where "st0 =[ c ]=> st1_r" := (ceval c st0 st1_r).

Module TestDefinitions.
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
    if (X = 0) then
      let X := 1;
      break
    else
      continue
    end
  }>.

  Check <{
    while (X <= 10) do
      if (X =5) then
        break
      else
        let X := X + 1
      end
    end
  }>.

  Check <{
    try
      if (Y = 0) then
        throw
      else
        let Z := Y - 1
      end;
      return Z
    catch
      let Z := 0;
      return Z
    end
  }>.

  Check <{
    if (X = 0) then
      let X := 1;
      break
    else
      continue
    end
  }>.

  Check <{
    while (X <= 10) do
      if (X = 5) then
        break
      else
        let X := (X + 1)
      end
    end
  }>.

  Check <{
    try
      if (Y = 0) then
        throw
      else
        let Z := Y - 1
      end;
      return Z
    catch
      let Z := 0;
      return Z
    end
  }>.

  Definition my_subprog : com := <{ let X := X + 1 }>.
  Check <{ my_subprog; (let Y := X; skip) }>.

  Example ceval_example1:
    empty_st =[
      let X := 2;
      if (X <= 1) then 
        let Y := 3
      else 
        let Z := 4
      end
    ]=> ((Z !-> 4 ; X !-> 2), RNorm).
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

  Example ceval_example2:
    empty_st =[
      let X := 0;
      let Y := 1;
      let Z := 2
    ]=> ((Z !-> 2 ; Y !-> 1 ; X !-> 0), RNorm).
  Proof.
    eapply E_SeqNorm.
    {
      apply E_Asgn. 
      reflexivity.
    }
    {
      eapply E_SeqNorm.
      {
        apply E_Asgn.
        reflexivity.
      }
      {
        apply E_Asgn. 
        reflexivity.
      }
    }
  Qed.

  Example ceval_while_throw_caught :
    empty_st =[
      try
        while (X <= 5) do
          if (X = 2) then
            throw
          else
            let X := X + 1
          end
        end
      catch
        let Z := 99
      end
    ]=> ((Z !-> 99 ; X !-> 2), RNorm).
  Proof.
    Admitted.

  Example ceval_while_return :
    empty_st =[
      while (X <= 10) do
        if (X = 1) then
          return (X + 41)
        else
          let X := X + 1
        end
      end;
      let Y := 100
    ]=> ((X !-> 1), RRet 42).
  Proof.
    Admitted.

  Example ceval_try_return_no_catch :
    empty_st =[
      try
        let X := 3;
        return (X * 2);
        throw
      catch
        let X := 0
      end
    ]=> ((X !-> 3), RRet 6).
  Proof.
    Admitted.

  Example ceval_nested_try_rethrow :
    empty_st =[
      try
        try
          throw
        catch
          let X := 1;
          throw
        end
      catch
        let Y := X + 1
      end
    ]=> ((Y !-> 2 ; X !-> 1), RNorm).
  Proof.
    Admitted.

  Example ceval_while_false :
    empty_st =[
      let X := 10;
      while (X <= 5) do
        let X := 0
      end
    ]=> ((X !-> 10), RNorm).
  Proof.
    Admitted.
  
  Example ceval_choice_right :
    empty_st =[
      let X := 1 | let X := 2
    ]=> ((X !-> 2), RNorm).
  Proof.
    Admitted.

  Example ceval_choice_impossible :
    ~ (empty_st =[
      let X := 1 | let X := 2
    ]=> ((X !-> 3), RNorm)).
  Proof.
    Admitted.
End TestDefinitions.
