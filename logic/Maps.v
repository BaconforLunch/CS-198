From Stdlib Require Export Strings.String.

(** Copied from PLF Maps.v *)

Definition total_map (A : Type) := string -> A.

Definition t_empty {A : Type} (v : A) : total_map A := 
  (fun _ => v).

Definition t_update {A : Type} (m : total_map A) (x : string) (v : A) := 
  fun x' => if String.eqb x x' then v else m x'.

Notation "'__' '!->' v" := (t_empty v)
  (at level 100, right associativity).

Definition empty_st := (__ !-> 0).

Notation "x '!->' v ';' m" := (t_update m x v)
  (at level 100, v constr at level 100, right associativity).

Notation "x '!->' v" := (x !-> v ; empty_st) (at level 100, right associativity).

Module TestDefinitions.
  Check ( 
    "bar" !-> true;
    "foo" !-> true;
    __    !-> false
  ).
End TestDefinitions.
