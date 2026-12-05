From Logic Require Import Lang.
From Logic Require Import Maps.
From Logic Require Import Expr.

(** Copied from PLF Hoare.v *)

Definition Assertion := state -> Prop.
Definition ResultAssn := result -> Assertion.
Definition Aexp : Type := state -> nat.

Definition assert_of_Prop (P : Prop) : Assertion := fun _ => P.
Definition Aexp_of_nat (n : nat) : Aexp := fun _ => n.
Definition Aexp_of_aexp (a : aexp) : Aexp := fun st => aeval st a.
Definition bassertion b : Assertion := fun st => (beval st b = true).
Definition rassert (P : Assertion) : ResultAssn := fun _ => P.

Coercion assert_of_Prop : Sortclass >-> Assertion.
Coercion Aexp_of_nat : nat >-> Aexp.
Coercion Aexp_of_aexp : aexp >-> Aexp.
Coercion bassertion : bexp >-> Assertion.
Coercion rassert : Assertion >-> ResultAssn.

Arguments assert_of_Prop /.
Arguments Aexp_of_nat /.
Arguments Aexp_of_aexp /.
Arguments bassertion /.
Arguments rassert /.

Declare Custom Entry assn. (* The grammar for Hoare logic Assertions *)
Declare Scope assertion_scope.
Bind Scope assertion_scope with Assertion.
Bind Scope assertion_scope with Aexp.
Delimit Scope assertion_scope with assertion.

Notation "'True'" := True.
Notation "'True'" := (fun st => True) 
  (in custom assn at level 0) : assertion_scope.
Notation "'False'" := False.
Notation "'False'" := (fun st => False) 
  (in custom assn at level 0) : assertion_scope.
Notation "x" := x 
  (in custom assn at level 0, x constr at level 0) : assertion_scope.
Notation "( x )" := x 
  (in custom assn at level 0, x at level 99) : assertion_scope.
Notation "$ f" := f 
  (in custom assn at level 0, f constr at level 0) : assertion_scope.
Notation "# f x .. y" := (fun st => (.. (f ((x:Aexp) st)) .. ((y:Aexp) st))) 
  (in custom assn at level 2, f constr at level 0, x custom assn at level 1, y custom assn at level 1) : assertion_scope.
Notation "a * b" := (fun st => (a:Aexp) st * (b:Aexp) st) 
  (in custom assn at level 40, left associativity) : assertion_scope.
Notation "a + b" := (fun st => (a:Aexp) st + (b:Aexp) st) 
  (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a - b" := (fun st => (a:Aexp) st - (b:Aexp) st) 
  (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a = b" := (fun st => (a:Aexp) st = (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "a <> b" := (fun st => (a:Aexp) st <> (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "a <= b" := (fun st => (a:Aexp) st <= (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "a < b" := (fun st => (a:Aexp) st < (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "a >= b" := (fun st => (a:Aexp) st >= (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "a > b" := (fun st => (a:Aexp) st > (b:Aexp) st) 
  (in custom assn at level 70) : assertion_scope.
Notation "~ P" := (fun st => ~ ((P:Assertion) st)) 
  (in custom assn at level 75, right associativity) : assertion_scope.
Notation "P /\ Q" := (fun st => (P:Assertion) st /\ (Q:Assertion) st) 
  (in custom assn at level 80, right associativity) : assertion_scope.
Notation "P \/ Q" := (fun st => (P:Assertion) st \/ (Q:Assertion) st) 
  (in custom assn at level 85, right associativity) : assertion_scope.
Notation "P <-> Q" := (fun st => (P:Assertion) st <-> (Q:Assertion) st) 
  (in custom assn at level 95) : assertion_scope.
Notation "P -> Q" := (fun st => (P:Assertion) st -> (Q:Assertion) st) 
  (in custom assn at level 99, right associativity) : assertion_scope.


Declare Scope hoare_spec_scope.
Open Scope hoare_spec_scope.

Notation "{{ e }}" := e (at level 2, e custom assn at level 99) : assertion_scope.
Open Scope assertion_scope.

Module  ExamplePrettyAssertions.
  Definition assertion1 : Assertion := {{ X = 3 }}.
  Definition assertion2 : Assertion := {{ True }}.
  Definition assertion3 : Assertion := {{ False }}.
  Definition assertion4 : Assertion := {{ True \/ False }}.
  Definition assertion5 : Assertion := {{ X <= Y }}.
  Definition assertion6 : Assertion := {{ X = 3 \/ X <= Y }}.
  Definition assertion7 : Assertion := {{ Z = (#max X Y) }}.
  Definition assertion8 : Assertion := {{ Z * Z <= X /\  ~ (((#S Z) * (#S Z)) <= X) }}.
  Definition assertion9 : Assertion := {{ #Nat.add X Y > #max Y X }}.
End ExamplePrettyAssertions.

(** Assertion Implication *)
Notation "P ->> Q" := (forall st, P st -> Q st)
  (at level 80) : hoare_spec_scope.
Notation "P <<->> Q" := (P ->> Q /\ Q ->> P)
  (at level 80) : hoare_spec_scope.

(** Hoare Triple *)
Notation "{{ P }} c {{ Q }}" :=
  (forall st st' r,
    st =[ c ]=> (st', r) ->
    P st ->
    Q r st'
  )
  (at level 2, P custom assn at level 99, c custom com at level 99, Q custom assn at level 99): hoare_spec_scope.

Theorem hoare_post_true : forall (P : Assertion) (Q : ResultAssn) c,
  (forall r st, Q r st) ->
  {{P}} c {{Q}}.
Proof.
  intros.
  apply H.
Qed.

Theorem hoare_pre_false : forall (P : Assertion) (Q : ResultAssn) c,
  (forall st, ~ (P st)) ->
  {{P}} c {{Q}}.
Proof.
  intros.
  apply H in H1.
  inversion H1.
Qed.

(** Proof Rules*)

Theorem hoare_skip : forall P,
  {{P}} skip {{$(rassert P)}}.
Proof.
  Admitted.

Theorem hoare_seq : forall (P : Assertion) (Q R : ResultAssn) c1 c2,
  {{$(Q RNorm)}} c2 {{R}} ->
  (forall st r, r <> RNorm -> Q r st -> R r st) ->
  {{P}} c1 {{Q}} ->
  {{P}} c1; c2 {{R}}.
Proof.
  Admitted.

(** Assertion Substitution *)
Notation "P [ X |-> a ]" := (fun (st : state) => P (X !-> (aeval st a); st))
  (in custom assn at level 10, left associativity, P custom assn, X global, a custom com): assertion_scope.

Module ExampleAssertionSub.
  Example equivalent_assertion1 :
    {{ (X <= 5) [X |-> 3] }} <<->> {{ 3 <= 5 }}.
  Proof.
    split; intros st H; simpl in *; apply H.
  Qed.

  Example equivalent_assertion2 :
    {{ (X <= 5) [X |-> X + 1] }} <<->> {{ (X + 1) <= 5 }}.
  Proof.
    split; intros st H; simpl in *; apply H.
  Qed.
End ExampleAssertionSub.

Theorem hoare_asgn : forall Q X (a:aexp),
  {{$(Q RNorm) [X |-> a]}} let X := a {{Q}}.
Proof.
  Admitted.

Theorem hoare_if : forall P Q (b:bexp) c1 c2,
  {{ P /\ b }} c1 {{Q}} ->
  {{ P /\ ~ b}} c2 {{Q}} ->
  {{P}} if b then c1 else c2 end {{Q}}.
Proof.
  Admitted.

Theorem hoare_while : forall P (b:bexp) c,
  {{$(P RNorm) /\ b}} c {{P}} ->
  (forall st r, r = RNorm \/ r = RCont \/ r = RBreak -> P r st -> P RNorm st) ->
  {{$(P RNorm)}} while b do c end {{P}}.
Proof.
  Admitted.

Theorem hoare_break : forall P,
  {{P}} break {{$(rassert P)}}.
Proof.
  Admitted.

Theorem hoare_continue : forall P,
  {{P}} continue {{$(rassert P)}}.
Proof.
  Admitted.

Theorem hoare_throw : forall P,
  {{P}} throw {{$(rassert P)}}.
Proof.
  Admitted.

Theorem hoare_try : forall P Q c1 c2,
  {{P}} c1 {{Q}} ->
  {{$(Q RExn)}} c2 {{Q}} ->
  {{P}} try c1 catch c2 end {{Q}}.
Proof.
  Admitted.

Theorem hoare_return : forall P (a:aexp),
  {{P}} return a {{$(rassert P)}}.
Proof.
  Admitted.

Theorem hoare_choice : forall P Q c1 c2,
  {{P}} c1 {{Q}} ->
  {{P}} c2 {{Q}} ->
  {{P}} c1 | c2 {{Q}}.
Proof.
  Admitted.

(** Consequence Rules *)
Theorem hoare_consequence_pre : forall P P' Q c,
  {{P'}} c {{Q}} ->
  P ->> P' ->
  {{P}} c {{Q}}.
Proof.
  Admitted.

Theorem hoare_consequence_post : forall P Q Q' c,
  {{P}} c {{Q'}} ->
  (forall r, Q' r ->> Q r) ->
  {{P}} c {{Q}}.
Proof.
  Admitted.

Theorem hoare_consequence : forall P P' Q Q' c,
  {{P'}} c {{Q'}} ->
  P ->> P' ->
  (forall r, Q' r ->> Q r) ->
  {{P}} c {{Q}}.
Proof.
  Admitted.
