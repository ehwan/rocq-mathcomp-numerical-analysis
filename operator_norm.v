(* Operator norm for continuous linear maps between real normed modules.
   Use the linear map type of the Frechet differential and require
   continuity where boundedness of the unit ball image is needed. *)

From mathcomp Require Import boot order ssralg ssrnum.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OperatorNorm.
Context (R : realType) (V W : normedModType R).

Local Abbreviation unit_values A :=
  [set r : R | exists2 v : V, `|v| <= 1 & r = `|A v|].

(* The real supremum defaults to zero for an unbounded set. *)
Definition op_norm (A : {linear V -> W}) : R := sup (unit_values A).

(* The image contains zero even before boundedness has been established. *)
Local Lemma unit_values_nonempty (A : {linear V -> W}) :
  unit_values A !=set0.
Proof.
exists 0.
exists 0.
- by rewrite normr0.
- by rewrite linear0 normr0.
Qed.

Local Lemma op_norm_unit (A : {linear V -> W}) :
  continuous A -> forall v : V, `|v| <= 1 -> `|A v| <= op_norm A.
Proof.
move=> cont_A v v_unit.
have bounded : has_sup (unit_values A).
- split.
  + exact: unit_values_nonempty.

  (* Continuity supplies a uniform upper bound on the unit ball. *)
  move/linear_bounded_continuous/bounded_funP: cont_A => /(_ 1) [M bound].
  exists M.
  move=> r [u u_unit ->].
  exact: (bound u u_unit).
apply: (sup_upper_bound bounded).
by exists v.
Qed.

Local Lemma op_norm_le (A : {linear V -> W}) (M : R) :
  (forall v : V, `|v| <= 1 -> `|A v| <= M) -> op_norm A <= M.
Proof.
move=> bound.
apply: ge_sup.
- exact: unit_values_nonempty.
- move=> r [v v_unit ->].
  exact: (bound v v_unit).
Qed.

Lemma op_norm_ge0 (A : {linear V -> W}) : 0 <= op_norm A.
Proof.
apply: sup_ge0.
move=> r [v v_unit ->].
exact: normr_ge0.
Qed.

(* Use continuity to rule out the fallback value for an unbounded image. *)
Lemma op_norm_apply (A : {linear V -> W}) (v : V) :
  continuous A -> `|A v| <= op_norm A * `|v|.
Proof.
move=> cont_A.
case: (eqVneq v 0) => [-> | v_neq0].
- by rewrite linear0 !normr0 mulr0.

(* Scaling to the unit sphere lets us use the defining supremum. *)
have v_pos : 0 < `|v|.
- by rewrite normr_gt0.
have unit : `|(`|v|^-1 *: v)| <= 1.
- by rewrite normrZ normfV ger0_norm // mulVf ?gt_eqF.
have bound := op_norm_unit cont_A unit.
by rewrite linearZ normrZ normfV ger0_norm // ler_pdivrMl // mulrC in bound.
Qed.

(* A zero norm characterizes the zero map among continuous linear maps. *)
Lemma op_norm_eq0 (A : {linear V -> W}) :
  continuous A -> (op_norm A = 0 <-> A = 0).
Proof.
move=> cont_A.
split.
- move=> norm_zero.
  apply: val_inj.
  apply: eq_fun.
  move=> v.
  change (A v = 0).
  apply/eqP.
  rewrite -normr_le0.
  have bound := op_norm_apply v cont_A.
  by rewrite norm_zero mul0r in bound.
- move=> ->.
  apply/eqP.
  rewrite eq_le op_norm_ge0 andbT.
  apply: op_norm_le.
  move=> v v_unit.
  change (`|(0 : W)| <= 0).
  by rewrite normr0.
Qed.

Lemma op_normZ (c : R) (A : {linear V -> W}) :
  continuous A -> op_norm (c *: A) = `|c| * op_norm A.
Proof.
move=> cont_A.
apply/eqP.
rewrite eq_le.
apply/andP.
split.
- apply: op_norm_le.
  move=> v v_unit.
  change (`|c *: A v| <= `|c| * op_norm A).
  rewrite normrZ.
  apply: ler_wpM2l.
  + exact: normr_ge0.
  + exact: (op_norm_unit cont_A v_unit).

(* For c != 0, divide by ||c|| before taking the supremum. *)
case: (eqVneq c 0) => [-> | c_neq0].
- by rewrite normr0 mul0r op_norm_ge0.
have c_pos : 0 < `|c|.
- by rewrite normr_gt0.
have cont_scaled : continuous (c *: A).
- move=> v.
  apply: cvgZ.
  + exact: cvg_cst.
  + exact: cont_A.
rewrite -ler_pdivlMl //.
apply: op_norm_le.
move=> v v_unit.
rewrite ler_pdivlMl // -normrZ.
exact: (op_norm_unit cont_scaled v_unit).
Qed.

(* Bound the two summands on the same unit vector before taking the supremum. *)
Lemma op_normD (A B : {linear V -> W}) :
  continuous A -> continuous B -> op_norm (A + B) <= op_norm A + op_norm B.
Proof.
move=> cont_A cont_B.
apply: op_norm_le.
move=> v v_unit.
change (`|A v + B v| <= op_norm A + op_norm B).
apply: le_trans.
- exact: ler_normD.
- apply: lerD.
  + exact: (op_norm_unit cont_A v_unit).
  + exact: (op_norm_unit cont_B v_unit).
Qed.

End OperatorNorm.
