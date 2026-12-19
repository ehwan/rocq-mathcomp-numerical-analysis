From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive sequences.
From mathcomp Require Import arithmetic_tactic.

Require Import taylor_poly taylor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Definition analytic_derivative_bound (R : realType) (W : normedModType R)
    (f : R -> W) (a b : R) : Prop :=
  exists C : R,
    forall (k : nat), {in `[a, b], forall (x : R),
      `|f^`(k) x| <= C^+k.+1 * k`!%:R}.

Section analytic.
Context (R : realType) (W : normedModType R) (f : R -> W).

(* If f has analytic derivative bounds on every closed interval,
   its Taylor series at a converges to f(x) within a positive radius. *)
Theorem taylor_theorem2 (a x : R) :
  (forall (k : nat) (y : R), derivable (derive1n k f) y 1) ->
  (forall (u v : R), analytic_derivative_bound f u v) ->
  exists Radius : R,
    Radius > 0 -> `|x - a| < Radius ->
    (fun n => f x - taylor_sum f n a x) @\oo --> 0.
Proof.
move=> F_derivable F_analytic.
have [C C_bound] := F_analytic (minr a x) (maxr a x).
exists C^-1.
rewrite invr_gt0.
move=> C_pos.
rewrite -div1r.
rewrite ltr_pdivlMr // mulrC.
move=> xa_lt1.

(* Upper bound sequence X_n = C (C |x - a|)^{n+1} --> 0 *)
pose X_n (n : nat) := C * (C * `|x - a|)^+n.+1.
have X_cvgr : X_n @\oo --> 0.
- apply: cvgM0.
  + exact: cvg_cst.
  + rewrite cvg_shiftS.
    apply: cvg_expr.
    rewrite ger0_norm.
    * have norm_ge0 : 0 <= `|x - a|.
      -- exact: normr_ge0.
      by nra.
    exact: xa_lt1.

(* Apply the interval bound with L = C^(n+2) (n+1)!. *)
pose I := `[minr a x, maxr a x]%R.
have a_in : a \in I.
- by rewrite /I in_itv /= ge_min le_max lexx.
have x_in : x \in I.
- by rewrite /I in_itv /= ge_min le_max lexx !orbT.
have remainder_bound (n : nat) :
    `|f x - taylor_sum f n a x| <= X_n n.
- have bound : `|f x - taylor_sum f n a x| <=
      C^+n.+2 * n.+1`!%:R / n.+1`!%:R * `|x - a|^+n.+1.
  + apply: taylor_expansion_bound_derivative.
    * exact: a_in.
    * move=> k _ y _.
      exact: F_derivable.
    * move=> y y_in.
      apply: C_bound.
      by rewrite inE.
    * exact: x_in.
  rewrite mulfK ?pnatr_eq0 ?fact_gt0 // in bound.
  by rewrite /X_n exprMn mulrA -exprS.

(* Squeeze the norm between zero and X_n. *)
apply: norm_cvg0.
apply: squeeze_cvgr.
- apply: nearW.
  move=> n.
  apply/andP.
  split.
  + exact: normr_ge0.
  + exact: remainder_bound.
- exact: cvg_cst.
- exact: X_cvgr.
Qed.

End analytic.
