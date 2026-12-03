From Stdlib Require Export Strings.String.
From Logic Require Import Expr.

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

Notation "<{ e }>" := e 
  (at level 0, e custom com at level 99).
Notation "( x )" := x 
  (in custom com, x at level 99).
Notation "{ x }" := x 
  (in custom com, x constr).

Notation "'skip'" := CSkip 
  (in custom com at level 0).
Notation "'break'" := CBreak 
  (in custom com at level 0).
Notation "'continue'" := CContinue 
  (in custom com at level 0).
Notation "'throw'" := CThrow 
  (in custom com at level 0).

Notation "'return' x" := (CReturn x) 
  (in custom com at level 88, x constr).
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x constr, y at level 99, z at level 99, left associativity).
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x constr, y at level 99, left associativity).
Notation "'try' x 'catch' y 'end'" := (CTry x y)
  (in custom com at level 89, x at level 99, y at level 99, left associativity).

Notation "x := y" := (CAsgn x y) 
  (in custom com at level 0, x constr at level 0, y constr at level 85, no associativity, format "x  :=  y").
Notation "x ; y" := (CSeq x y) 
  (in custom com at level 90, right associativity).

Reserved Notation
  "st0 '=[' c ']=>' st1"
  (at level 40, c custom com at level 99,
  st0 constr, st1 constr at next level,
  format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1 ']'").

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
    st =[ skip ]=> st
  | E_Asgn  : forall st a n x,
    aeval st a = n ->
    st =[ x := a ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
    st  =[ c1 ]=> st'  ->
    st' =[ c2 ]=> st'' ->
    st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
    beval st b = true ->
    st =[ c1 ]=> st' ->
    st =[ if b then c1 else c2 end]=> st'
  | E_IfFalse : forall st st' b c1 c2,
    beval st b = false ->
    st =[ c2 ]=> st' ->
    st =[ if b then c1 else c2 end]=> st'
  | E_WhileFalse : forall b st c,
    beval st b = false ->
    st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
    beval st b = true ->
    st  =[ c ]=> st' ->
    st' =[ while b do c end ]=> st'' ->
    st  =[ while b do c end ]=> st''

  where "st0 =[ c ]=> st1" := (ceval c st0 st1).


Check <{ skip }>.
Check <{ break }>.
Check <{ continue }>.
Check <{ throw }>.
Check <{ X := 0 }>.
Check <{ X := Y }>.
Check <{ return 42 }>.
Check <{ return X }>.
Check <{ X := 1; Y := 2; return X }>.

Check <{
  if (BEq X 0) then
    X := 1;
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
      X := APlus X 1
    end
  end
}>.

Check <{
  try
    if (BEq Y 0) then
      throw
    else
      Z := AMinus Y 1
    end;
    return Z
  catch
    Z := 0;
    return Z
  end
}>.

Definition my_subprog : com := <{ X := APlus X 1 }>.
Check <{ {my_subprog}; (Y := X; skip) }>.

End NonLocalImp.
