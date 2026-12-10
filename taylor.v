From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive realfun.
From mathcomp Require Import arithmetic_tactic zify.

Require Import taylor_poly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section taylor_bound.
Context (R : realType) (f : R -> R) (n : nat) (a : R).
Context (taylor_interval : interval R) (a_in : a \in taylor_interval).
Context (F_Derivable : forall d : nat, (d < n)%N ->
  {in taylor_interval, forall y : R, derivable (f^`(d)) y 1}).

(* D = taylor_interval.  a, x in D  =>  [min(a,x), max(a,x)] subset D. *)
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

(* d + i = n,  y in D  =>  |R_{d,i}(y)| <= (L / (i+1)!) |y - a|^{i+1}. *)
Local Lemma taylor_remainder_bound (L : R) (i d : nat) :
  {in taylor_interval, forall y : R, `|f^`(n) y - f^`(n) a| <= L * `|y - a|} ->
  (d + i = n)%N ->
  {in taylor_interval, forall y : R, `|R_(d; i) y| <= L / i.+1`!%:R * `|y - a|^+i.+1}.
Proof.
move=> bound.
(* Induction on i.  d + (i+1) = (d+1) + i = n. *)
elim: i d => [|i IH] d.
(* i = 0, d = n:
     |R_{n,0}(y)| = |f^{(n)}(y) - f^{(n)}(a)| <= L |y - a|. *)
- rewrite addn0.
  move=> -> y y_in.
  rewrite !fctE taylor_sum0 expr1.
  rewrite (_ : 1`! = 1%N) // -natr1 mulr0n add0r divr1.
  exact: bound.
(* i + 1, d + (i+1) = n:
     |R_{d,i+1}(y)| <= (L / (i+2)!) |y - a|^{i+2}. *)
- rewrite addnS.
  move=> dn y y_in.
  case: (eqVneq y a) y_in => [-> | ya] y_in.
  (* y = a  =>  |R_{d,i+1}(a)| = 0 = (L / (i+2)!) |a - a|^{i+2}. *)
  * by rewrite taylor_remainder_center subrr normr0 expr0n mulr0.
  (* y <> a  =>  u = min(a,y) < v = max(a,y),  (u,v) subset [u,v] subset D. *)
  have closed_subset : {subset `[minr a y, maxr a y]%R <= taylor_interval}.
  * exact: taylor_segment_subset.
  have open_subset : {subset `]minr a y, maxr a y[%R <= taylor_interval}.
  * move=> z z_in.
    apply: closed_subset.
    apply: subset_itv_oo_cc.
    exact: z_in.
  (* d < d + (i+1) = n  =>  f^{(d)} differentiable on D. *)
  have df : {in taylor_interval, forall z : R, derivable (f^`(d)) z 1}.
  * apply: F_Derivable.
    by lia.
  (* P(z) = (z - a)^{i+2},  P'(z) = (i+2) (z - a)^{i+1}.
     u < z < v  =>  z <> a  =>  P'(z) <> 0. *)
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
    (* u < z < v  =>  R'_{d,i+1}(z) = R_{d+1,i}(z),  P'(z) = dP(z). *)
    -- move=> z z_in.
       apply: is_derive_taylor_remainderS.
       apply: df.
       exact: open_subset.
    -- move=> z _.
       apply: DeriveDef.
       ++ exact: P_derivable.
       ++ rewrite /P /dP.
          by rewrite derive_val !fctE subr0 scaler1.
    (* u < z < v  =>  P'(z) <> 0. *)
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
             P(y) - P(a)             (y - a)^{i+2}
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
  (* Absolute values:

     |R_{d,i+1}(y)|      |R_{d+1,i}(xi)|
     --------------  =  ------------------
      |y - a|^{i+2}      (i+2) |xi - a|^{i+1}
  *)
  rewrite -ler_pdivrMr //.
  rewrite -normrX -normf_div -rem_ratio.
  rewrite normf_div /dP normrM normr_nat normrX.
  (*  |R_{d+1,i}(xi)|          L
     ------------------  <=  ------
     (i+2) |xi - a|^{i+1}    (i+2)!

     <=>  |R_{d+1,i}(xi)| <= (L / (i+2)!) (i+2) |xi - a|^{i+1}. *)
  rewrite ler_pdivrMr.
  * apply: mulr_gt0.
    -- by rewrite ltr0n.
    -- by rewrite exprn_gt0.
  (* (i+2)! = (i+2) (i+1)!  =>  (L / (i+2)!) (i+2) = L / (i+1)!. *)
  rewrite factS natrM [i.+2%:R * i.+1`!%:R]mulrC invfM.
  rewrite !mulrA divfK ?pnatr_eq0 //.
  (* IH at (d+1) + i = n and xi in D:
     |R_{d+1,i}(xi)| <= (L / (i+1)!) |xi - a|^{i+1}. *)
  apply: IH.
  * by rewrite addSn.
  exact: open_subset.
Qed.

(* (d,i) = (0,n)  =>  R_{0,n}(x) = f(x) - T_n[f](x)
                  =>  |f(x) - T_n[f](x)| <= (L / (n+1)!) |x - a|^{n+1}. *)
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

End taylor_bound.

Section local_taylor_helpers.
Context (R : realType).

(* (forall d < n, P_d near a)  =>  (forall d < n, P_d) near a. *)
Local Lemma near_all_below (P : nat -> R -> Prop) (a : R) (n : nat) :
  (forall d : nat, (d < n)%N -> \forall x \near a, P d x) ->
  \forall x \near a, forall d : nat, (d < n)%N -> P d x.
Proof.
elim: n => [|n IH] H.
- apply: nearW.
  move=> x d.
  by [].
- (* Split d < n + 1 into d < n (IH) and d = n (H n). *)
  have lower : \forall x \near a, forall d : nat, (d < n)%N -> P d x.
  + apply: IH.
    move=> d dn.
    apply: H.
    by lia.
  have top : \forall x \near a, P n x.
  + apply: H.
    exact: ltnSn.
  have both : \forall x \near a,
      (forall d : nat, (d < n)%N -> P d x) /\ P n x.
  + apply: filterI.
    * exact: lower.
    * exact: top.
  move: both.
  apply: filterS.
  move=> x [hx_lower hx_top] d.
  rewrite ltnS leq_eqVlt.
  move=> /orP [/eqP -> | dn].
  + exact: hx_top.
  + apply: hx_lower.
    exact: dn.
Qed.

(* P near a, Q near a  =>  exists r > 0, P and Q hold on (a - r, a + r). *)
Local Lemma nbhs_open_itv2 (P Q : R -> Prop) (a : R) :
  (\forall y \near a, P y) ->
  (\forall y \near a, Q y) ->
  exists r : R,
    0 < r /\
    {in `]a - r, a + r[%R, forall y : R, P y} /\
    {in `]a - r, a + r[%R, forall y : R, Q y}.
Proof.
move=> nearP nearQ.
have both : \forall y \near a, P y /\ Q y.
- apply: filterI.
  + exact: nearP.
  + exact: nearQ.
move/nbhs_normP: both => [r /= r_pos ball_pq].
exists r.
split.
- exact: r_pos.
- split.
  + move=> y y_in.
    have [hp _] : P y /\ Q y.
    * apply: ball_pq.
      rewrite /ball_ /= ltr_distlC.
      move: y_in.
      by rewrite in_itv /=.
    exact: hp.
  + move=> y y_in.
    have [_ hq] : P y /\ Q y.
    * apply: ball_pq.
      rewrite /ball_ /= ltr_distlC.
      move: y_in.
      by rewrite in_itv /=.
    exact: hq.
Qed.

(* y in (a - r, a + r)  =>  delta = min(y - (a - r), a + r - y) > 0
                        =>  (y - delta, y + delta) subset (a - r, a + r). *)
Local Lemma open_itv_nbhs (a r y : R) :
  y \in `]a - r, a + r[%R ->
  \forall z \near y, z \in `]a - r, a + r[%R.
Proof.
rewrite in_itv /=.
move=> /andP [ay yr].
pose delta := minr (y - (a - r)) (a + r - y).
have delta_pos : 0 < delta.
- rewrite /delta lt_min.
  apply/andP.
  split.
  + by lra.
  + by lra.
have delta_le_l : delta <= y - (a - r).
- by rewrite /delta ge_min lexx.
have delta_le_r : delta <= a + r - y.
- by rewrite /delta ge_min lexx orbT.
apply/nbhs_normP.
exists delta.
- exact: delta_pos.
- move=> z /= yz.
  rewrite /ball_ ltr_distlC in yz.
  rewrite in_itv /=.
  apply/andP.
  split.
  + by lra.
  + by lra.
Qed.

(* g1 = g2 near y  =>  h^{-1}(g1(y + h) - g1(y)) = h^{-1}(g2(y + h) - g2(y))
                       as h -> 0'. *)
Local Lemma near_eq_diff_quotient (g1 g2 : R -> R) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  (fun h : R => h^-1 *: ((g1 \o shift y) (h *: 1) - g1 y)) @ (0 : R)^' =
  (fun h : R => h^-1 *: ((g2 \o shift y) (h *: 1) - g2 y)) @ (0 : R)^'.
Proof.
move=> eq_near.
(* g1(y) = g2(y). *)
have eq_at_y : g1 y = g2 y.
- change ((fun z : R => g1 z = g2 z) y).
  apply: nbhs_singleton.
  exact: eq_near.
(* h -> 0'  =>  h + y -> y  =>  g1(h + y) = g2(h + y) near 0'. *)
have shift_cvg : (fun h : R => h + y) @ (0 : R)^' --> y.
- rewrite -[X in _ --> X](add0r y).
  apply: cvgD.
  + exact: nbhs_dnbhs.
  + exact: cvg_cst.
have near_shift : \forall h \near (0 : R)^', g1 (h + y) = g2 (h + y).
- change (((fun h : R => h + y) @ (0 : R)^') (fun z : R => g1 z = g2 z)).
  apply: shift_cvg.
  exact: eq_near.
apply: near_eq_cvg_eq.
move: near_shift.
apply: filterS.
move=> h eq_hy.
by rewrite /comp /shift scaler1 eq_hy eq_at_y.
Qed.

(* g1 = g2 near y  =>  (g1'(y) exists => g2'(y) exists). *)
Local Lemma near_eq_derivable (g1 g2 : R -> R) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  derivable g1 y 1 -> derivable g2 y 1.
Proof.
move=> eq_near.
have eq_q :
    (fun h : R => h^-1 *: ((g1 \o shift y) (h *: 1) - g1 y)) @ (0 : R)^' =
    (fun h : R => h^-1 *: ((g2 \o shift y) (h *: 1) - g2 y)) @ (0 : R)^'.
- apply: near_eq_diff_quotient.
  exact: eq_near.
by rewrite /derivable eq_q.
Qed.

(* g1 = g2 near y  =>  g1'(y) = g2'(y). *)
Local Lemma near_eq_derive1 (g1 g2 : R -> R) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  g1^`() y = g2^`() y.
Proof.
move=> eq_near.
have eq_q :
    (fun h : R => h^-1 *: ((g1 \o shift y) (h *: 1) - g1 y)) @ (0 : R)^' =
    (fun h : R => h^-1 *: ((g2 \o shift y) (h *: 1) - g2 y)) @ (0 : R)^'.
- apply: near_eq_diff_quotient.
  exact: eq_near.
by rewrite !derive1E /derive eq_q.
Qed.

(* I = (a - r, a + r).
   g1^{(j)}, g2^{(j)} differentiable on I (j < d)
     =>  (g1 - g2)^{(d)}(y) = g1^{(d)}(y) - g2^{(d)}(y)  for y in I. *)
Local Lemma derive1nB_in (g1 g2 : R -> R) (a r : R) (d : nat) :
  (forall j : nat, (j < d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g1^`(j)) y 1}) ->
  (forall j : nat, (j < d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g2^`(j)) y 1}) ->
  {in `]a - r, a + r[%R, forall y : R,
    (g1 - g2)^`(d) y = g1^`(d) y - g2^`(d) y}.
Proof.
elim: d => [|d IH] dg1 dg2 y y_in.
(* d = 0:  (g1 - g2)^{(0)}(y) = g1(y) - g2(y). *)
- by rewrite !derive1n0 !fctE.
(* d + 1:  (g1 - g2)^{(d)} = g1^{(d)} - g2^{(d)} on I (hence near y)
           =>  (g1 - g2)^{(d+1)}(y) = (g1^{(d)} - g2^{(d)})'(y)
                                    = g1^{(d+1)}(y) - g2^{(d+1)}(y). *)
- have eq_prev :
      {in `]a - r, a + r[%R, forall z : R,
        (g1 - g2)^`(d) z = (g1^`(d) - g2^`(d)) z}.
  + move=> z z_in.
    rewrite !fctE.
    apply: IH.
    * move=> j jd.
      apply: dg1.
      by lia.
    * move=> j jd.
      apply: dg2.
      by lia.
    * exact: z_in.
  have eq_near : \forall z \near y, (g1 - g2)^`(d) z = (g1^`(d) - g2^`(d)) z.
  + have in_near : \forall z \near y, z \in `]a - r, a + r[%R.
    * apply: open_itv_nbhs.
      exact: y_in.
    move: in_near.
    apply: filterS.
    exact: eq_prev.
  rewrite derive1nS.
  have eq_d : ((g1 - g2)^`(d))^`() y = (g1^`(d) - g2^`(d))^`() y.
  + apply: near_eq_derive1.
    exact: eq_near.
  rewrite eq_d derive1E.
  rewrite deriveB.
  + apply: dg1.
    * exact: ltnSn.
    * exact: y_in.
  + apply: dg2.
    * exact: ltnSn.
    * exact: y_in.
  by rewrite -!derive1E -!derive1nS.
Qed.

(* I = (a - r, a + r).
   g1^{(j)}, g2^{(j)} differentiable on I (j <= d)
     =>  (g1 - g2)^{(d)} differentiable on I. *)
Local Lemma derivable_derive1nB_in (g1 g2 : R -> R) (a r : R) (d : nat) :
  (forall j : nat, (j <= d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g1^`(j)) y 1}) ->
  (forall j : nat, (j <= d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g2^`(j)) y 1}) ->
  {in `]a - r, a + r[%R, forall y : R, derivable ((g1 - g2)^`(d)) y 1}.
Proof.
move=> dg1 dg2 y y_in.
(* g1^{(d)} - g2^{(d)} = (g1 - g2)^{(d)} on I (hence near y). *)
have eq_in :
    {in `]a - r, a + r[%R, forall z : R,
      (g1^`(d) - g2^`(d)) z = (g1 - g2)^`(d) z}.
- move=> z z_in.
  rewrite !fctE.
  symmetry.
  apply: derive1nB_in.
  + move=> j jd.
    apply: dg1.
    by lia.
  + move=> j jd.
    apply: dg2.
    by lia.
  + exact: z_in.
have eq_near : \forall z \near y, (g1^`(d) - g2^`(d)) z = (g1 - g2)^`(d) z.
- have in_near : \forall z \near y, z \in `]a - r, a + r[%R.
  + apply: open_itv_nbhs.
    exact: y_in.
  move: in_near.
  apply: filterS.
  exact: eq_in.
apply: near_eq_derivable.
- exact: eq_near.
- apply: derivableB.
  + apply: dg1.
    * exact: leqnn.
    * exact: y_in.
  + apply: dg2.
    * exact: leqnn.
    * exact: y_in.
Qed.

(* (T_{d+n}[f])^{(d)} = T_n[f^{(d)}]. *)
Local Lemma derive1n_taylor_sum (d n : nat) (f : R -> R) (a : R) :
  (taylor_sum f (d + n) a)^`(d) = taylor_sum (f^`(d)) n a.
Proof.
elim: d f => [|d IH] f.
(* d = 0:  (T_n[f])^{(0)} = T_n[f^{(0)}]. *)
- by rewrite add0n !derive1n0.
(* d + 1:  (T_{d+n+1}[f])^{(d+1)} = ((T_{d+n+1}[f])')^{(d)}
                                  = (T_{d+n}[f'])^{(d)} = T_n[f^{(d+1)}]. *)
- rewrite addSn derive1Sn.
  rewrite (_ : (taylor_sum f (d + n).+1 a)^`() = taylor_sum (f^`()) (d + n) a).
  + apply: funext.
    move=> x.
    rewrite derive1E.
    exact: derive_taylor_sumS.
  rewrite IH.
  by rewrite derive1Sn.
Qed.

(* g'(a) exists  =>  h^{-1} *: (g(a + h) - g(a)) -> g'(a)  (h -> 0'). *)
Local Lemma cvg_derive_increment (g : R -> R) (a : R) :
  derivable g a 1 ->
  h^-1 *: (g (a + h) - g a) @[h --> (0 : R)^'] --> g^`() a.
Proof.
move=> dg.
rewrite derive1E.
rewrite (_ : (fun h : R => h^-1 *: (g (a + h) - g a)) =
  (fun h : R => h^-1 *: ((g \o shift a) (h *: 1) - g a))).
- apply: eq_fun.
  move=> h.
  rewrite /comp /shift scaler1.
  by rewrite [h + a]addrC.
exact: dg.
Qed.

(* h = y - a:  g'(a) exists  =>  (y - a)^{-1} *: (g(y) - g(a)) -> g'(a)  (y -> a'). *)
Local Lemma cvg_derive_quotient (g : R -> R) (a : R) :
  derivable g a 1 ->
  (y - a)^-1 *: (g y - g a) @[y --> a^'] --> g^`() a.
Proof.
move=> dg.
rewrite (_ : (fun y : R => (y - a)^-1 *: (g y - g a)) =
  (fun h : R => h^-1 *: (g (a + h) - g a)) \o (fun y : R => y - a)).
- apply: eq_fun.
  move=> y.
  by rewrite /comp subrKC.
(* y -> a'  =>  y - a -> 0'. *)
have shift_cvgr : y - a @[y --> a^'] --> (0 : R)^'.
- rewrite /dnbhs.
  apply/cvg_to_withinP.
  split.
  + rewrite -(subrr a).
    apply: cvgB.
    * exact: nbhs_dnbhs.
    * exact: cvg_cst.
  + change (\forall y \near a^', y - a != 0).
    rewrite /dnbhs near_withinE.
    apply: nearW.
    move=> y.
    by rewrite subr_eq0.
apply: cvg_comp.
- exact: shift_cvgr.
- apply: cvg_derive_increment.
  exact: dg.
Qed.

(* g'(a) exists, eps > 0
     =>  |g(y) - g(a) - (y - a) *: g'(a)| <= eps |y - a|  near a. *)
Local Lemma derivable_linear_approx (g : R -> R) (a eps : R) :
  derivable g a 1 ->
  0 < eps ->
  \forall y \near a, `|g y - g a - (y - a) *: g^`() a| <= eps * `|y - a|.
Proof.
move=> dg eps_pos.
(* (y - a)^{-1} *: (g(y) - g(a)) -> g'(a) (y -> a')
     =>  |(y - a)^{-1} *: (g(y) - g(a)) - g'(a)| <= eps  near a'. *)
have diff_cvg : (y - a)^-1 *: (g y - g a) @[y --> a^'] --> g^`() a.
- apply: cvg_derive_quotient.
  exact: dg.
have near_quotient :
    \forall y \near a^', `|(y - a)^-1 *: (g y - g a) - g^`() a| <= eps.
- move/cvgrPdistC_le: diff_cvg.
  apply.
  exact: eps_pos.
rewrite /dnbhs near_withinE in near_quotient.
move: near_quotient.
apply: filterS.
move=> y hy.
case: (eqVneq y a) => [-> | ya].
(* y = a:  |0| = 0 <= eps * 0. *)
- by rewrite !subrr scale0r subrr normr0 mulr0.
(* y <> a:  g(y) - g(a) - (y - a) *: g'(a)
            = (y - a) *: ((y - a)^{-1} *: (g(y) - g(a)) - g'(a)). *)
- have sub_neq : y - a != 0.
  + by rewrite subr_eq0.
  rewrite (_ : g y - g a - (y - a) *: g^`() a =
      (y - a) *: ((y - a)^-1 *: (g y - g a) - g^`() a)).
  + rewrite scalerBr scalerA mulfV //.
    by rewrite scale1r.
  rewrite normrZ mulrC.
  apply: ler_wpM2r.
  + exact: normr_ge0.
  + apply: hy.
    exact: ya.
Qed.

End local_taylor_helpers.

Section taylor_peano.
Context (R : realType) (f : R -> R) (n : nat) (a : R).

(* n >= 1,  f^{(n-1)} differentiable at a,
   forall d < n - 1, f^{(d)} differentiable near a. *)
Context (n_gt0 : (0 < n)%N).
Context (F_Derivable : derivable (f^`(n.-1)) a 1).
Context (F_Derivable_Near : forall d : nat, (d < n.-1)%N ->
  \forall x \near a, derivable (f^`(d)) x 1).

(* Peano remainder (little-o):
     forall eps > 0,  |f(x) - T_n[f](x)| <= eps |x - a|^n  near a. *)
Theorem taylor_theorem (eps : R) :
  0 < eps ->
  \forall x \near a, `|f x - taylor_sum f n a x| <= eps * `|x - a|^+n.
Proof.
move=> eps_pos.
(* Write n = m + 1. *)
case: n n_gt0 F_Derivable F_Derivable_Near => [|m] // _ df_m df_near.
(* Find r > 0 with I = (a - r, a + r) such that on I:
     (1) f^{(d)} is differentiable for d < m,
     (2) |f^{(m)}(y) - f^{(m)}(a) - (y - a) *: f^{(m+1)}(a)| <= eps |y - a|. *)
have [r [r_pos [df_itv approx_itv]]] :
    exists r : R,
      0 < r /\
      {in `]a - r, a + r[%R, forall y : R,
        forall d : nat, (d < m)%N -> derivable (f^`(d)) y 1} /\
      {in `]a - r, a + r[%R, forall y : R,
        `|f^`(m) y - f^`(m) a - (y - a) *: f^`(m.+1) a| <= eps * `|y - a|}.
- apply: nbhs_open_itv2.
  + apply: near_all_below.
    exact: df_near.
  + rewrite derive1nS.
    apply: derivable_linear_approx.
    * exact: df_m.
    * exact: eps_pos.
pose I := (`]a - r, a + r[%R).
have a_in : a \in I.
- rewrite /I in_itv /=.
  by lra.
(* T := T_{m+1}[f],  g := f - T_{m+1}[f]. *)
pose T := taylor_sum f m.+1 a.
pose g := f - T.
(* d <= m + 1  =>  T^{(d)} = T_{m+1-d}[f^{(d)}]  and  T^{(d)} differentiable on I. *)
have dT_eq (d : nat) : (d <= m.+1)%N ->
    T^`(d) = taylor_sum (f^`(d)) (m.+1 - d) a.
- move=> dm.
  have mS_eq : (d + (m.+1 - d) = m.+1)%N.
  + apply: subnKC.
    exact: dm.
  rewrite /T -[in LHS]mS_eq.
  exact: derive1n_taylor_sum.
have dT_derivable (d : nat) : (d <= m.+1)%N ->
    {in I, forall y : R, derivable (T^`(d)) y 1}.
- move=> dm y _.
  rewrite dT_eq.
  + exact: dm.
  exact: taylor_sum_derivable.
(* d < m  =>  g^{(d)} differentiable on I. *)
have dg_derivable (d : nat) : (d < m)%N ->
    {in I, forall y : R, derivable (g^`(d)) y 1}.
- move=> dm.
  apply: derivable_derive1nB_in.
  + move=> j jd y y_in.
    apply: df_itv.
    * exact: y_in.
    * by lia.
  + move=> j jd.
    apply: dT_derivable.
    by lia.
(* d <= m  =>  g^{(d)} = f^{(d)} - T^{(d)} on I. *)
have dg_eq (d : nat) : (d <= m)%N ->
    {in I, forall y : R, g^`(d) y = f^`(d) y - T^`(d) y}.
- move=> dm.
  apply: derive1nB_in.
  + move=> j jd y y_in.
    apply: df_itv.
    * exact: y_in.
    * by lia.
  + move=> j jd.
    apply: dT_derivable.
    by lia.
(* d <= m  =>  g^{(d)}(a) = f^{(d)}(a) - T_{m+1-d}[f^{(d)}](a) = 0. *)
have dg_center (d : nat) : (d <= m)%N -> g^`(d) a = 0.
- move=> dm.
  rewrite dg_eq //.
  rewrite dT_eq.
  + by lia.
  by rewrite taylor_sum_center subrr.
(* T_m[g](x) = sum_{i <= m} (g^{(i)}(a) / i!) (x - a)^i = 0. *)
have taylor_g_zero (x : R) : taylor_sum g m a x = 0.
- rewrite /taylor_sum fct_sumE.
  apply: big1.
  move=> i _.
  rewrite /taylor_term !fctE.
  rewrite dg_center.
  + by rewrite -ltnS.
  by rewrite !mul0r.
(* y in I  =>  g^{(m)}(y) - g^{(m)}(a)
               = f^{(m)}(y) - T_1[f^{(m)}](y)
               = f^{(m)}(y) - f^{(m)}(a) - (y - a) *: f^{(m+1)}(a),
           =>  |g^{(m)}(y) - g^{(m)}(a)| <= eps |y - a|. *)
have dg_m_bound :
    {in I, forall y : R, `|g^`(m) y - g^`(m) a| <= eps * `|y - a|}.
- move=> y y_in.
  rewrite dg_center //.
  rewrite subr0.
  rewrite dg_eq //.
  rewrite dT_eq.
  + exact: leqnSn.
  rewrite subSnn.
  rewrite taylor_sumS taylor_sum0.
  rewrite /taylor_term !fctE.
  rewrite derive1n1 -derive1nS.
  rewrite factS fact0 muln1 invr1 mulr1 expr1.
  rewrite mulrC opprD addrA.
  apply: approx_itv.
  exact: y_in.
(* x in I  =>  |f(x) - T_{m+1}[f](x)| = |g(x) - T_m[g](x)|
                                     <= (eps / (m+1)!) |x - a|^{m+1}
                                     <= eps |x - a|^{m+1}. *)
have itv_near : \forall x \near a, x \in I.
- apply: open_itv_nbhs.
  exact: a_in.
move: itv_near.
apply: filterS.
move=> x x_in.
have rem_bound :
    `|f x - taylor_sum f m.+1 a x| <= eps / m.+1`!%:R * `|x - a|^+m.+1.
- have g_bound : `|g x - taylor_sum g m a x| <= eps / m.+1`!%:R * `|x - a|^+m.+1.
  + apply: taylor_expansion_bound.
    * exact: a_in.
    * exact: dg_derivable.
    * exact: x_in.
    * exact: dg_m_bound.
  rewrite taylor_g_zero subr0 /g /T !fctE in g_bound.
  exact: g_bound.
(* 1 <= (m+1)!  =>  eps / (m+1)! <= eps. *)
have fact_ge1 : (1 : R) <= m.+1`!%:R.
- rewrite ler1n.
  exact: fact_gt0.
have eps_div_le : eps / m.+1`!%:R <= eps.
- rewrite ler_pdivrMr.
  + by rewrite ltr0n fact_gt0.
  rewrite -{1}(mulr1 eps).
  apply: ler_wpM2l.
  + apply: ltW.
    exact: eps_pos.
  + exact: fact_ge1.
apply: le_trans.
- exact: rem_bound.
- apply: ler_wpM2r.
  + apply: exprn_ge0.
    exact: normr_ge0.
  + exact: eps_div_le.
Qed.

End taylor_peano.

Section taylor_big_O.
Context (R : realType) (f : R -> R) (n : nat) (a : R).

(* f^{(n)} differentiable at a,
   forall d < n, f^{(d)} differentiable near a. *)
Context (F_Derivable : derivable (f^`(n)) a 1).
Context (F_Derivable_Near : forall d : nat, (d < n)%N ->
  \forall x \near a, derivable (f^`(d)) x 1).

(* Local big-O remainder:
     exists C > 0,  |f(x) - T_n[f](x)| <= C |x - a|^{n+1}  near a. *)
Lemma taylor_expansion_big_O :
  exists2 C : R, 0 < C &
    \forall x \near a, `|f x - taylor_sum f n a x| <= C * `|x - a|^+n.+1.
Proof.
(* taylor_theorem at n + 1 with eps = 1:
     |f(x) - T_{n+1}[f](x)| <= 1 * |x - a|^{n+1}  near a. *)
have peano :
    \forall x \near a, `|f x - taylor_sum f n.+1 a x| <= 1 * `|x - a|^+n.+1.
- apply: taylor_theorem.
  + exact: ltn0Sn.
  + exact: F_Derivable.
  + exact: F_Derivable_Near.
  + exact: ltr01.
(* c = f^{(n+1)}(a) / (n+1)!,  C = 1 + |c| > 0. *)
pose c := f^`(n.+1) a / n.+1`!%:R.
exists (1 + `|c|).
- have c_ge0 : 0 <= `|c|.
  + exact: normr_ge0.
  by lra.
- move: peano.
  apply: filterS.
  move=> x rem_bound.
  (* f(x) - T_n[f](x) = (f(x) - T_{n+1}[f](x)) + c (x - a)^{n+1}.
     |f(x) - T_n[f](x)| <= |f(x) - T_{n+1}[f](x)| + |c| |x - a|^{n+1}
                        <= (1 + |c|) |x - a|^{n+1}. *)
  rewrite (_ : f x - taylor_sum f n a x =
      (f x - taylor_sum f n.+1 a x) + c * (x - a)^+n.+1).
  + rewrite taylor_sumS /taylor_term !fctE /c.
    by rewrite opprD addrA subrK.
  apply: le_trans.
  + exact: ler_normD.
  + rewrite mulrDl normrM normrX.
    rewrite lerD2r.
    exact: rem_bound.
Qed.

End taylor_big_O.
