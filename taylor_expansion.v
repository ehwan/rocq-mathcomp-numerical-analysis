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

Section expansion.
Context (R : realType) (f : R -> R) (n : nat) (a : R).

Context (taylor_interval : interval R).
Context (a_in : a \in taylor_interval).

(* D = taylor_interval.  a, x in D => [min(a,x), max(a,x)] subset D. *)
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

Section lagrange.

Context (F_Derivable : forall (k : nat), (k <= n)%N ->
  {in taylor_interval, forall (x' : R), derivable (derive1n k f) x' 1}).

Context (x : R) (x_in : x \in taylor_interval).

(* Taylor term as a function of the center. *)
Local Abbreviation taylor_center_term :=
  (fun k : nat => f^`(k) * cst k`!%:R^-1 * (cst x - id)^+k).

Local Lemma taylor_center_sumE (k : nat) (a' : R) :
  (\sum_(i < k.+1) taylor_center_term i) a' = taylor_sum f k a' x.
Proof.
rewrite /taylor_sum !fct_sumE.
apply: eq_bigr.
move=> i _.
by rewrite /taylor_term !fctE.
Qed.

Local Lemma taylor_center_term_derivable (k : nat) (a' : R) :
  (k <= n)%N -> a' \in taylor_interval -> derivable (taylor_center_term k) a' 1.
Proof.
move=> k_le_n center_in.
have df : is_derive a' 1 (f^`(k)) ('D_1 (f^`(k)) a').
- apply: derivableP.
  apply: F_Derivable.
  + exact: k_le_n.
  + exact: center_in.
by apply: ex_derive.
Qed.

Local Lemma derive_taylor_center_remainder (a' : R) :
  a' \in taylor_interval ->
  (cst (f x) - \sum_(i < n.+1) taylor_center_term i)^`() a' =
    (- f^`(n.+1) * cst n`!%:R^-1 * (cst x - id)^+n) a'.
Proof.
move=> center_in.
have terms_derivable (i : 'I_n.+1) : derivable (taylor_center_term i) a' 1.
- apply: taylor_center_term_derivable.
  + by rewrite -ltnS.
  + exact: center_in.
rewrite derive1E /=.
rewrite deriveB.
- exact: derivable_cst.
- apply: derivable_sum.
  exact: terms_derivable.
rewrite derive_cst sub0r.
rewrite !fctE.
apply: oppr_inj.
rewrite !mulNr !opprK.
rewrite derive_sum //=.
rewrite (_ :
    (\sum_(i < n.+1) 'D_1 (taylor_center_term i) a') =
      \sum_(i < n.+1)
        (f^`(i.+1) a' * i`!%:R^-1 * (x - a')^+i -
         f^`(i) a' * i`!%:R^-1 * i%:R * (x - a')^+i.-1)).
- apply: eq_bigr.
  move=> i _.
  have df : is_derive a' 1 (f^`(i)) ('D_1 (f^`(i)) a').
  + apply: derivableP.
    apply: F_Derivable.
    * by rewrite -ltnS.
    * exact: center_in.
  rewrite derive_val !fctE /GRing.scale /=.
  rewrite -derive1E -derive1nS.
  by ring.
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

Lemma taylor_expansion_lagrange :
  exists2 xi : R, xi \in taylor_interval &
    f x = taylor_sum f n a x + f^`(n.+1) xi / (n.+1)`!%:R * (x - a)^+n.+1.
Proof.
case: (eqVneq x a) => [-> | x_neq_a].
- exists a.
  + exact: a_in.
  + rewrite taylor_sum_center.
    rewrite subrr expr0n /=.
    by lra.
- pose G := cst (f x) - \sum_(i < n.+1) taylor_center_term i.
  pose P := (cst x - id)^+n.+1.
  have G_derivable b : b \in taylor_interval -> derivable G b 1.
  + move=> b_in.
    apply: derivableB.
    * exact: derivable_cst.
    * apply: derivable_sum.
      move=> i.
      apply: taylor_center_term_derivable.
      -- by rewrite -ltnS.
      -- exact: b_in.
  have P_derivable b : derivable P b 1.
  + by apply: ex_derive.
  have dG b : b \in taylor_interval ->
      'D_1 G b = - f^`(n.+1) b * n`!%:R^-1 * (x - b)^+n.
  + move=> b_in.
    rewrite -derive1E.
    rewrite /G.
    rewrite derive_taylor_center_remainder //=.
    by rewrite !fctE.
  have dP b : 'D_1 P b = - (n.+1%:R * (x - b)^+n).
  + rewrite /P.
    rewrite derive_val !fctE /GRing.scale /=.
    by ring.
  have closed_subset : {subset `[minr a x, maxr a x]%R <= taylor_interval}.
  + exact: taylor_segment_subset.
  have min_lt_max : minr a x < maxr a x.
  + rewrite lt_max !gt_min !ltxx /= orbF.
    apply: lt_total.
    exact: x_neq_a.
  have sub_neq b : b \in `]minr a x, maxr a x[%R -> x - b != 0.
  + rewrite subr_eq0.
    move=> b_in.
    apply/eqP.
    move=> xb.
    move: b_in.
    rewrite -xb in_itv /=.
    by rewrite gt_min lt_max ltxx !orbF lt_asym.
  have succ_neq : n.+1%:R != 0 :> R.
  + by rewrite pnatr_eq0.
  have [xi xi_in ratio] :
      exists2 xi : R, xi \in `]minr a x, maxr a x[%R &
        'D_1 G xi / 'D_1 P xi =
          (G (maxr a x) - G (minr a x)) / (P (maxr a x) - P (minr a x)).
  + apply: cauchy_MVT.
    * exact: min_lt_max.
    * apply: derivable_within_continuous.
      move=> b b_in.
      apply: G_derivable.
      apply: closed_subset.
      exact: b_in.
    * apply: derivable_within_continuous.
      move=> b _.
      exact: P_derivable.
    * move=> b b_in.
      apply: derivableP.
      apply: G_derivable.
      apply: closed_subset.
      apply: subset_itv_oo_cc.
      exact: b_in.
    * move=> b _.
      apply: derivableP.
      exact: P_derivable.
    * move=> b b_in.
      rewrite dP oppr_eq0.
      apply: mulf_neq0.
      -- exact: succ_neq.
      -- apply: expf_neq0.
        apply: sub_neq.
        exact: b_in.
  have xi_in_interval : xi \in taylor_interval.
  + apply: closed_subset.
    apply: subset_itv_oo_cc.
    exact: xi_in.
  have derivative_ratio :
      'D_1 G xi / 'D_1 P xi = f^`(n.+1) xi / (n.+1)`!%:R.
  + rewrite dG //= dP.
    rewrite factS natrM.
    have fact_neq : n`!%:R != 0 :> R.
    * by rewrite pnatr_eq0 -lt0n fact_gt0.
    have xi_power_neq : (x - xi)^+n != 0.
    * apply: expf_neq0.
      apply: sub_neq.
      exact: xi_in.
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

Section anchored_bound.

(* R_{d,i}(y) = f^{(d)}(y) - T_{i,a}[f^{(d)}](y). *)
Local Notation "'R_' '(' d ';' i ')'" := (f^`(d) - taylor_sum (f^`(d)) i a).

(* R_{d,i}(a) = f^{(d)}(a) - T_{i,a}[f^{(d)}](a)
              = f^{(d)}(a) - f^{(d)}(a) = 0. *)
Local Lemma taylor_remainder_center (d i : nat) : R_(d; i) a = 0.
Proof. by rewrite !fctE taylor_sum_center subrr. Qed.

(* R'_{d,i+1}(y) = f^{(d+1)}(y) - T_{i,a}[f^{(d+1)}](y)
                 = R_{d+1,i}(y). *)
Local Lemma is_derive_taylor_remainderS (d i : nat) (y : R) :
  derivable (f^`(d)) y 1 -> is_derive y 1 R_(d; i.+1) (R_(d.+1; i) y).
Proof.
move=> df.
apply: DeriveDef.
- apply: derivableB.
  + exact: df.
  + exact: taylor_sum_derivable.
- rewrite deriveB.
  + exact: df.
  + exact: taylor_sum_derivable.
  by rewrite !fctE -derive1E -derive1nS derive_taylor_sumS -derive1nS.
Qed.

Context (F_Derivable : forall k : nat, (k < n)%N ->
  {in taylor_interval, forall y : R, derivable (f^`(k)) y 1}).

(* For d + i = n and every y in D,
     |R_{d,i}(y)| = |R_{n-i,i}(y)| <= (L / (i+1)!) |y-a|^{i+1}. *)
Local Lemma taylor_remainder_bound (L : R) (i d : nat) :
  {in taylor_interval, forall y : R, `|f^`(n) y - f^`(n) a| <= L * `|y - a|} ->
  (d + i = n)%N ->
  {in taylor_interval, forall y : R, `|R_(d; i) y| <= L / i.+1`!%:R * `|y - a|^+i.+1}.
Proof.
move=> bound.
(* Induction on i.  d + (i+1) = (d+1) + i = n. *)
elim: i d => [|i IH] d.
(* i = 0, d = n
   |R_{n,0}(y)| = |f^{(n)}(y) - f^{(n)}(a)| <= L |y-a|. *)
- rewrite addn0.
  move=> -> y y_in.
  rewrite !fctE taylor_sum0 expr1.
  rewrite (_ : 1`! = 1%N) // -natr1 mulr0n add0r divr1.
  exact: bound.
(* Goal at i+1
   |R_{d,i+1}(y)| <= (L / (i+2)!) |y-a|^{i+2},  d + (i+1) = n. *)
- rewrite addnS.
  move=> dn y y_in.
  case: (eqVneq y a) y_in => [-> | ya] y_in.
  (* y = a => |R_{d,i+1}(a)| = 0 = (L / (i+2)!) |a-a|^{i+2}. *)
  * by rewrite taylor_remainder_center subrr normr0 expr0n mulr0.
  (* y <> a => u = min(a,y) < v = max(a,y),  (u,v) subset [u,v] subset D. *)
  have closed_subset : {subset `[minr a y, maxr a y]%R <= taylor_interval}.
  * exact: taylor_segment_subset.
  have open_subset : {subset `]minr a y, maxr a y[%R <= taylor_interval}.
  * move=> z z_in.
    apply: closed_subset.
    apply: subset_itv_oo_cc.
    exact: z_in.
  (* d < d + (i+1) = n => f^{(d)} differentiable on D. *)
  have df : {in taylor_interval, forall z : R, derivable (f^`(d)) z 1}.
  * apply: F_Derivable.
    by rewrite -dn ltnS leq_addr.
  (* P(z) = (z-a)^{i+2},  P'(z) = (i+2) (z-a)^{i+1}.
     u < z < v => z <> a => P'(z) <> 0. *)
  pose P := (id - cst a)^+i.+2.
  pose dP (z : R) := i.+2%:R * (z - a)^+i.+1.
  have P_derivable (z : R) : derivable P z 1.
  * by apply: ex_derive.
  have z_neq_a (z : R) : z \in `]minr a y, maxr a y[%R -> z != a.
  * move=> z_in.
    apply/eqP=> za.
    move: z_in.
    by rewrite za in_itv /= gt_min lt_max !ltxx ?orbF ?orFb lt_asym.
  (* Cauchy MVT gives u < xi < v with

     R_{d,i+1}(v) - R_{d,i+1}(u)     R'_{d,i+1}(xi)     R_{d+1,i}(xi)
     ---------------------------  =  --------------  =  -------------
             P(v) - P(u)                 P'(xi)            P'(xi)
  *)
  have [xi xi_in ratio] :
      exists2 xi : R, xi \in `]minr a y, maxr a y[%R &
        R_(d.+1; i) xi / dP xi =
          (R_(d; i.+1) (maxr a y) - R_(d; i.+1) (minr a y)) /
            (P (maxr a y) - P (minr a y)).
  * apply: cauchy_MVT.
    (* u < v *)
    -- rewrite lt_max !gt_min !ltxx /= orbF.
       exact: lt_total.
    (* R_{d,i+1}, P continuous on [u,v]. *)
    -- apply: derivable_within_continuous.
       move=> z z_in.
       apply: ex_derive.
       apply: is_derive_taylor_remainderS.
       apply: df.
       exact: closed_subset.
    -- apply: derivable_within_continuous.
       move=> z _.
       exact: P_derivable.
    (* u < z < v => R'_{d,i+1}(z) = R_{d+1,i}(z),  P'(z) = dP(z). *)
    -- move=> z z_in.
       apply: is_derive_taylor_remainderS.
       apply: df.
       exact: open_subset.
    -- move=> z _.
       apply: DeriveDef.
       ++ exact: P_derivable.
       ++ rewrite /P /dP.
          rewrite derive_val !fctE /GRing.scale /=.
          by ring.
    (* u < z < v => P'(z) <> 0. *)
    -- move=> z z_in.
       rewrite /dP.
       apply: mulf_neq0.
       ++ by rewrite pnatr_eq0.
       ++ apply: expf_neq0.
          rewrite subr_eq0.
          exact: z_neq_a.
  (* (-A)/(-B) = A/B,  R_{d,i+1}(a) = P(a) = 0.

     R_{d,i+1}(y) - R_{d,i+1}(a)     R_{d,i+1}(y)
     ---------------------------  =  ------------
             P(y) - P(a)             (y-a)^{i+2}
  *)
  have rem_ratio : R_(d.+1; i) xi / dP xi = R_(d; i.+1) y / (y - a)^+i.+2.
  * rewrite ratio /minr /maxr.
    case: ifP => _.
    -- by rewrite taylor_remainder_center /P !fctE subrr expr0n !subr0.
    -- rewrite -[R_(d; i.+1) a - R_(d; i.+1) y]opprB -[P a - P y]opprB divrNN.
       by rewrite taylor_remainder_center /P !fctE subrr expr0n !subr0.
  have y_power_pos : 0 < `|y - a|^+i.+2.
  * by rewrite exprn_gt0 // normr_gt0 subr_eq0.
  have xi_dist_pos : 0 < `|xi - a|.
  * rewrite normr_gt0 subr_eq0.
    exact: z_neq_a.
  (* Absolute values

     |R_{d,i+1}(y)|      |R_{d+1,i}(xi)|
     --------------  =  ------------------
      |y-a|^{i+2}       (i+2) |xi-a|^{i+1}
  *)
  rewrite -ler_pdivrMr //.
  rewrite -normrX -normf_div -rem_ratio.
  rewrite normf_div /dP normrM normr_nat normrX.
  (*  |R_{d+1,i}(xi)|          L
     ------------------  <=  ------
     (i+2) |xi-a|^{i+1}      (i+2)!

     <=> |R_{d+1,i}(xi)| <= (L / (i+2)!) (i+2) |xi-a|^{i+1}. *)
  rewrite ler_pdivrMr.
  * apply: mulr_gt0.
    -- by rewrite ltr0n.
    -- by rewrite exprn_gt0.
  (* (i+2)! = (i+2) (i+1)! => (L / (i+2)!) (i+2) = L / (i+1)!. *)
  rewrite factS natrM [i.+2%:R * i.+1`!%:R]mulrC invfM.
  rewrite !mulrA divfK ?pnatr_eq0 //.
  (* IH at (d+1) + i = n and xi in D
     |R_{d+1,i}(xi)| <= (L / (i+1)!) |xi-a|^{i+1}. *)
  apply: IH.
  * by rewrite addSn.
  exact: open_subset.
Qed.

(* (d,i) = (0,n) => R_{0,n}(x) = f(x) - T_{n,a}[f](x). *)
Lemma taylor_expansion_bound (x L : R) :
  x \in taylor_interval ->
  {in taylor_interval, forall y : R, `|f^`(n) y - f^`(n) a| <= L * `|y - a|} ->
  `|f x - taylor_sum f n a x| <= L / n.+1`!%:R * `|x - a|^+n.+1.
Proof.
move=> x_in bound.
change (`|R_(0; n) x| <= L / n.+1`!%:R * `|x - a|^+n.+1).
apply: taylor_remainder_bound.
- exact: bound.
- exact: add0n.
- exact: x_in.
Qed.

End anchored_bound.

End expansion.
