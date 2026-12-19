From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive realfun.
From mathcomp Require Import ring_tactic field_tactic arithmetic_tactic.

Require Import taylor_poly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section lagrange.
Context (R : realType) (f : R -> R) (n : nat) (a : R).
Context (taylor_interval : interval R) (a_in : a \in taylor_interval).
Context (F_derivable : forall d : nat, (d <= n)%N ->
  {in taylor_interval, forall y : R, derivable (f^`(d)) y 1}).

(* D = taylor_interval. a, x in D => [min(a,x), max(a,x)] subset D. *)
Local Lemma taylor_segment_subset (x : R) : x \in taylor_interval ->
  {subset `[minr a x, maxr a x]%R <= taylor_interval}.
Proof.
case: taylor_interval a_in => l u.
rewrite !itv_boundlr.
move=> /andP [la au] /andP [lx xu].
apply: interval.subset_itv.
- rewrite /minr.
  by case: ifP.
- rewrite /maxr.
  by case: ifP.
Qed.

(* Taylor term viewed as a function of the expansion center *)
Local Abbreviation taylor_center_term x :=
  (fun d : nat => f^`(d) * cst d`!%:R^-1 * (cst x - id)^+d).

Local Lemma taylor_center_sumE (x : R) (d : nat) (a' : R) :
  (\sum_(i < d.+1) taylor_center_term x i) a' = taylor_sum f d a' x.
Proof.
rewrite /taylor_sum !fct_sumE.
apply: eq_bigr.
move=> i _.
rewrite /taylor_term !fctE.
by rewrite -mulrA mulrC.
Qed.

Local Lemma taylor_center_term_derivable (x : R) (d : nat) (a' : R) :
  (d <= n)%N -> a' \in taylor_interval ->
  derivable (taylor_center_term x d) a' 1.
Proof.
move=> d_le_n center_in.
have df : is_derive a' 1 (f^`(d)) ('D_1 (f^`(d)) a').
- apply: derivableP.
  exact: (F_derivable d_le_n center_in).
by apply: ex_derive.
Qed.

(* Differentiate G(a') = f(x) - T_n[f](a'; x) with respect to the center a' *)
Local Lemma derive_taylor_center_remainder (x a' : R) :
  a' \in taylor_interval ->
  (cst (f x) - \sum_(i < n.+1) taylor_center_term x i)^`() a' =
    (- f^`(n.+1) * cst n`!%:R^-1 * (cst x - id)^+n) a'.
Proof.
move=> center_in.
have terms_derivable (i : 'I_n.+1) : derivable (taylor_center_term x i) a' 1.
- apply: taylor_center_term_derivable.
  + by rewrite -ltnS.
  + exact: center_in.

(* Differentiate term by term *)
rewrite derive1E /=.
rewrite deriveB.
- exact: derivable_cst.
- exact: (derivable_sum terms_derivable).
rewrite derive_cst sub0r.
rewrite !fctE.
apply: oppr_inj.
rewrite !mulNr !opprK.
rewrite derive_sum //=.

(* Express each term derivative as a telescoping difference *)
rewrite (_ :
    (\sum_(i < n.+1) 'D_1 (taylor_center_term x i) a') =
      \sum_(i < n.+1)
        (f^`(i.+1) a' * i`!%:R^-1 * (x - a')^+i -
         f^`(i) a' * i`!%:R^-1 * i%:R * (x - a')^+i.-1)).
- apply: eq_bigr.
  move=> i _.
  have df : is_derive a' 1 (f^`(i)) ('D_1 (f^`(i)) a').
  + apply: derivableP.
    apply: F_derivable.
    * by rewrite -ltnS.
    * exact: center_in.
  rewrite derive_val !fctE /GRing.scale /=.
  rewrite -derive1E -derive1nS.
  by ring.

(* Telescope the sum by induction on n *)
elim: n.
- rewrite big_ord1 /=.
  rewrite !fact0 !expr0.
  by field.
- move=> m IH.
  rewrite big_ord_recr /=.
  rewrite IH.
  rewrite -derive1nS.
  rewrite factS natrM.
  by field.
Qed.

(* Lagrange remainder:
   exists xi in D, f(x) = T_n[f](x) + (f^{(n+1)}(xi) / (n+1)!) (x - a)^{n+1}. *)
Lemma taylor_expansion_lagrange (x : R) :
  x \in taylor_interval ->
  exists2 xi : R, xi \in taylor_interval &
    f x = taylor_sum f n a x + f^`(n.+1) xi / n.+1`!%:R * (x - a)^+n.+1.
Proof.
move=> x_in.
case: (eqVneq x a) => [-> | x_neq_a].
- (* Trivial case x = a *)
  exists a.
  + exact: a_in.
  + rewrite taylor_sum_center.
    rewrite subrr expr0n /=.
    by lra.
- (* Define G(b) = f(x) - T_n[f](b; x) and P(b) = (x - b)^{n+1} *)
  pose G := cst (f x) - \sum_(i < n.+1) taylor_center_term x i.
  pose P := (cst x - id)^+n.+1.
  have G_derivable (b : R) : b \in taylor_interval -> derivable G b 1.
  + move=> b_in.
    apply: derivableB.
    * exact: derivable_cst.
    * apply: derivable_sum.
      move=> i.
      apply: taylor_center_term_derivable.
      -- by rewrite -ltnS.
      -- exact: b_in.
  have P_derivable (b : R) : derivable P b 1.
  + by apply: ex_derive.
  have dG (b : R) : b \in taylor_interval ->
      'D_1 G b = - f^`(n.+1) b * n`!%:R^-1 * (x - b)^+n.
  + move=> b_in.
    rewrite -derive1E /G.
    rewrite derive_taylor_center_remainder //=.
    by rewrite !fctE.
  have dP (b : R) : 'D_1 P b = - (n.+1%:R * (x - b)^+n).
  + rewrite /P.
    rewrite derive_val !fctE /GRing.scale /=.
    by ring.

  (* Interval and non-vanishing properties on [min(a, x), max(a, x)] *)
  have closed_subset : {subset `[minr a x, maxr a x]%R <= taylor_interval}.
  + exact: (taylor_segment_subset x_in).
  have min_lt_max : minr a x < maxr a x.
  + rewrite lt_max !gt_min !ltxx /= orbF.
    exact: lt_total.
  have sub_neq (b : R) : b \in `]minr a x, maxr a x[%R -> x - b != 0.
  + rewrite subr_eq0.
    move=> b_in.
    apply/eqP.
    move=> xb.
    move: b_in.
    rewrite -xb in_itv /=.
    by rewrite gt_min lt_max ltxx !orbF lt_asym.
  have succ_neq : n.+1%:R != 0 :> R.
  + by rewrite pnatr_eq0.

  (* Apply Cauchy MVT to G and P on [min(a, x), max(a, x)] *)
  have [xi xi_in ratio] :
      exists2 xi : R, xi \in `]minr a x, maxr a x[%R &
        'D_1 G xi / 'D_1 P xi =
          (G (maxr a x) - G (minr a x)) / (P (maxr a x) - P (minr a x)).
  + apply: cauchy_MVT.
    * exact: min_lt_max.
    * apply: derivable_within_continuous.
      move=> b b_in.
      apply: G_derivable.
      exact: (closed_subset b b_in).
    * apply: derivable_within_continuous.
      move=> b _.
      exact: P_derivable.
    * move=> b b_in.
      apply: derivableP.
      apply: G_derivable.
      apply: closed_subset.
      exact: (subset_itv_oo_cc b_in).
    * move=> b _.
      exact: (derivableP (P_derivable b)).
    * move=> b b_in.
      rewrite dP oppr_eq0.
      apply: mulf_neq0.
      -- exact: succ_neq.
      -- apply: expf_neq0.
         exact: (sub_neq b b_in).

  (* Simplify derivative and endpoint ratios to isolate f(x) *)
  have xi_in_interval : xi \in taylor_interval.
  + apply: closed_subset.
    exact: (subset_itv_oo_cc xi_in).
  have derivative_ratio :
      'D_1 G xi / 'D_1 P xi = f^`(n.+1) xi / n.+1`!%:R.
  + rewrite dG //= dP.
    rewrite factS natrM.
    have fact_neq : n`!%:R != 0 :> R.
    * by rewrite pnatr_eq0 -lt0n fact_gt0.
    have xi_power_neq : (x - xi)^+n != 0.
    * apply: expf_neq0.
      exact: (sub_neq xi xi_in).
    by field.
  have endpoint_ratio :
      (G (maxr a x) - G (minr a x)) / (P (maxr a x) - P (minr a x)) =
      (G a - G x) / (P a - P x).
  + rewrite /minr /maxr.
    case: ifP.
    * move=> _.
      rewrite -[G x - G a]opprB -[P x - P a]opprB.
      by rewrite divrNN.
    * by [].
  have power_neq : (x - a)^+n.+1 != 0.
  + apply: expf_neq0.
    by rewrite subr_eq0.

  exists xi.
  + exact: xi_in_interval.
  + rewrite -derivative_ratio ratio endpoint_ratio.
    rewrite /G /P !fctE.
    rewrite !taylor_center_sumE taylor_sum_center.
    rewrite !subrr expr0n /=.
    by field.
Qed.

End lagrange.
