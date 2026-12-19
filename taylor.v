(* Taylor remainder theorems:
   1. local_taylor_helpers and vector_comparison -- derivatives and norm bounds
   2. taylor_remainders    -- bounds at a fixed center and order
      - taylor_bound       -- interval bound for R -> W
      - local_taylor       -- Peano and local big-O remainder bounds
   3. taylor_bound_v       -- segment and convex set bounds for V -> W *)

From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive realfun convex.
From mathcomp Require Import arithmetic_tactic zify field_tactic.

Require Import taylor_poly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section local_taylor_helpers.
Context (R : realType).

(* (forall d < n, P_d near a) => (forall d < n, P_d) near a *)
Local Lemma near_all_below (P : nat -> R -> Prop) (a : R) (n : nat) :
  (forall d : nat, (d < n)%N -> \forall x \near a, P d x) ->
  \forall x \near a, forall d : nat, (d < n)%N -> P d x.
Proof.
elim: n => [|n IH] H.
- apply: nearW.
  move=> x d.
  by [].
- (* Split d < n + 1 into d < n (IH) and d = n (H n) *)
  have lower : \forall x \near a, forall d : nat, (d < n)%N -> P d x.
  + apply: IH.
    move=> d dn.
    apply: H.
    by lia.
  have top : \forall x \near a, P n x.
  + exact: (H n (ltnSn n)).
  have both : \forall x \near a,
      (forall d : nat, (d < n)%N -> P d x) /\ P n x.
  + exact: (filterI lower top).

  move: both.
  apply: filterS.
  move=> x [hx_lower hx_top] d.
  rewrite ltnS leq_eqVlt.
  move=> /orP [/eqP -> | dn].
  + exact: hx_top.
  + exact: (hx_lower d dn).
Qed.

(* P near a, Q near a => exists r > 0, P and Q hold on (a - r, a + r) *)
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
- exact: (filterI nearP nearQ).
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

(* y in (a - r, a + r) => (y - delta, y + delta) subset (a - r, a + r) *)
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

Context (W : normedModType R).

(* g1 = g2 near y => their difference quotient filters at 0' coincide *)
Local Lemma near_eq_diff_quotient (g1 g2 : R -> W) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  (fun h : R => h^-1 *: ((g1 \o shift y) (h *: 1) - g1 y)) @ (0 : R)^' =
  (fun h : R => h^-1 *: ((g2 \o shift y) (h *: 1) - g2 y)) @ (0 : R)^'.
Proof.
move=> eq_near.
have eq_at_y : g1 y = g2 y.
- change ((fun z : R => g1 z = g2 z) y).
  exact: (nbhs_singleton eq_near).

(* h -> 0' => h + y -> y => g1(h + y) = g2(h + y) near 0' *)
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

(* g1 = g2 near y => (g1'(y) exists => g2'(y) exists) *)
Local Lemma near_eq_derivable (g1 g2 : R -> W) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  derivable g1 y 1 -> derivable g2 y 1.
Proof.
move=> eq_near.
have eq_q := near_eq_diff_quotient eq_near.
by rewrite /derivable eq_q.
Qed.

(* g1 = g2 near y => g1'(y) = g2'(y) *)
Local Lemma near_eq_derive1 (g1 g2 : R -> W) (y : R) :
  (\forall z \near y, g1 z = g2 z) ->
  g1^`() y = g2^`() y.
Proof.
move=> eq_near.
have eq_q := near_eq_diff_quotient eq_near.
by rewrite !derive1E /derive eq_q.
Qed.

(* g1^{(j)}, g2^{(j)} differentiable on (a - r, a + r) for j < d
   => (g1 - g2)^{(d)}(y) = g1^{(d)}(y) - g2^{(d)}(y) on (a - r, a + r) *)
Local Lemma derive1nB_in (g1 g2 : R -> W) (a r : R) (d : nat) :
  (forall j : nat, (j < d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g1^`(j)) y 1}) ->
  (forall j : nat, (j < d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g2^`(j)) y 1}) ->
  {in `]a - r, a + r[%R, forall y : R,
    (g1 - g2)^`(d) y = g1^`(d) y - g2^`(d) y}.
Proof.
elim: d => [|d IH] dg1 dg2 y y_in.
- (* Base case d = 0 *)
  by rewrite !derive1n0 !fctE.
- (* Inductive step d + 1: match d-th derivatives on (a - r, a + r), hence near y *)
  have eq_prev :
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
  + have in_near := open_itv_nbhs y_in.
    move: in_near.
    apply: filterS.
    exact: eq_prev.

  (* Differentiate the local equality at y *)
  rewrite derive1nS.
  have eq_d := near_eq_derive1 eq_near.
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

(* g1^{(j)}, g2^{(j)} differentiable on (a - r, a + r) for j <= d
   => (g1 - g2)^{(d)} differentiable on (a - r, a + r) *)
Local Lemma derivable_derive1nB_in (g1 g2 : R -> W) (a r : R) (d : nat) :
  (forall j : nat, (j <= d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g1^`(j)) y 1}) ->
  (forall j : nat, (j <= d)%N ->
    {in `]a - r, a + r[%R, forall y : R, derivable (g2^`(j)) y 1}) ->
  {in `]a - r, a + r[%R, forall y : R, derivable ((g1 - g2)^`(d)) y 1}.
Proof.
move=> dg1 dg2 y y_in.

(* g1^{(d)} - g2^{(d)} = (g1 - g2)^{(d)} on (a - r, a + r), hence near y *)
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
- have in_near := open_itv_nbhs y_in.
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

(* (T_{d+n}[f])^{(d)} = T_n[f^{(d)}] *)
Local Lemma derive1n_taylor_sum (d n : nat) (f : R -> W) (a : R) :
  (taylor_sum f (d + n) a)^`(d) = taylor_sum (f^`(d)) n a.
Proof.
elim: d f => [|d IH] f.
- by rewrite add0n !derive1n0.
- rewrite addSn derive1Sn.
  rewrite (_ : (taylor_sum f (d + n).+1 a)^`() = taylor_sum (f^`()) (d + n) a).
  + apply: funext.
    move=> x.
    rewrite derive1E.
    exact: derive_taylor_sumS.
  rewrite IH.
  by rewrite derive1Sn.
Qed.

(* g'(a) exists => h^{-1} *: (g(a + h) - g(a)) -> g'(a) as h -> 0' *)
Local Lemma cvg_derive_increment (g : R -> W) (a : R) :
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

(* Change of variable h = y - a: (y - a)^{-1} *: (g(y) - g(a)) -> g'(a) as y -> a' *)
Local Lemma cvg_derive_quotient (g : R -> W) (a : R) :
  derivable g a 1 ->
  (y - a)^-1 *: (g y - g a) @[y --> a^'] --> g^`() a.
Proof.
move=> dg.
rewrite (_ : (fun y : R => (y - a)^-1 *: (g y - g a)) =
  (fun h : R => h^-1 *: (g (a + h) - g a)) \o (fun y : R => y - a)).
- apply: eq_fun.
  move=> y.
  by rewrite /comp subrKC.

(* y -> a' => y - a -> 0' *)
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
- exact: (cvg_derive_increment dg).
Qed.

(* g'(a) exists, eps > 0 => |g(y) - g(a) - (y - a) *: g'(a)| <= eps |y - a| near a *)
Local Lemma derivable_linear_approx (g : R -> W) (a eps : R) :
  derivable g a 1 ->
  0 < eps ->
  \forall y \near a, `|g y - g a - (y - a) *: g^`() a| <= eps * `|y - a|.
Proof.
move=> dg eps_pos.

(* |(y - a)^{-1} *: (g(y) - g(a)) - g'(a)| <= eps near a' *)
have diff_cvg := cvg_derive_quotient dg.
have near_quotient :
    \forall y \near a^', `|(y - a)^-1 *: (g y - g a) - g^`() a| <= eps.
- move/cvgrPdistC_le: diff_cvg.
  apply.
  exact: eps_pos.
rewrite /dnbhs near_withinE in near_quotient.

(* Multiply through by |y - a| for y <> a; y = a is trivial *)
move: near_quotient.
apply: filterS.
move=> y hy.
case: (eqVneq y a) => [-> | ya].
- by rewrite !subrr scale0r subrr !normr0 mulr0.
- have sub_neq : y - a != 0.
  + by rewrite subr_eq0.
  rewrite (_ : g y - g a - (y - a) *: g^`() a =
      (y - a) *: ((y - a)^-1 *: (g y - g a) - g^`() a)).
  + rewrite scalerBr scalerA mulfV //.
    by rewrite scale1r.
  rewrite normrZ mulrC.
  apply: ler_wpM2r.
  + exact: normr_ge0.
  + exact: (hy ya).
Qed.

End local_taylor_helpers.

Section vector_comparison.
Context (R : realType) (W : normedModType R).

(* At a positive maximum point of |u| - p, compare left difference quotients. *)
Local Lemma derivative_at_norm_max (u : R -> W) (p : R -> R) (c : R) :
  0 < c -> derivable u c 1 -> derivable p c 1 ->
  {in `[0, c]%R, forall t : R, `|u t| - p t <= `|u c| - p c} ->
  p^`() c <= `|u^`() c|.
Proof.
move=> c_pos du dp max_at_c.
have p_cvg := cvg_dnbhs_at_left (cvg_derive_quotient dp).
have u_cvg := cvg_dnbhs_at_left (cvg_derive_quotient du).
apply: (ler_cvg_to p_cvg (cvg_norm u_cvg)).
have left_near : \forall t \near c^'-, 0 <= t /\ t < c.
- exact: (filterI (nbhs_left_ge c_pos) (nbhs_left_lt c)).
move: left_near.
apply: filterS.
move=> t [t_ge0 t_lt_c].
have t_in : t \in `[0, c]%R.
- by rewrite in_itv /= t_ge0 ltW.
have max_bound := max_at_c t t_in.
have norm_bound : `|u c| - `|u t| <= `|u t - u c|.
- rewrite distrC.
  apply: le_trans.
  + exact: ler_norm.
  + exact: ler_dist_dist.

(* Since t - c < 0, multiplying by its inverse reverses the inequality. *)
have inv_neg : (t - c)^-1 < 0.
- by rewrite invr_lt0 subr_lt0.
rewrite normrZ ltr0_norm // mulNr -mulrN.
change ((t - c)^-1 * (p t - p c) <= (t - c)^-1 * - `|u t - u c|).
rewrite ler_nM2l //.
by lra.
Qed.

(* If |u'| < p' on [0,1], the maximum of |u| - p must occur at zero. *)
Local Lemma norm_derivative_comparison (u : R -> W) (p : R -> R) :
  u 0 = 0 -> p 0 = 0 ->
  {in `[0, 1]%R, forall t : R, derivable u t 1} ->
  {in `[0, 1]%R, forall t : R, derivable p t 1} ->
  {in `[0, 1]%R, forall t : R, `|u^`() t| < p^`() t} ->
  {in `[0, 1]%R, forall t : R, `|u t| <= p t}.
Proof.
move=> u0 p0 du dp strict.
pose gap (t : R) := `|u t| - p t.
have gap_cont : {within `[0, 1], continuous gap}.
- apply/continuous_in_subspaceT.
  move=> t.
  rewrite inE.
  move=> t_in.
  apply: cvgB.
  + apply: cvg_norm.
    apply: differentiable_continuous.
    apply/derivable1_diffP.
    exact: (du t t_in).
  + apply: differentiable_continuous.
    apply/derivable1_diffP.
    exact: (dp t t_in).

have [c c_in max_at_c] := EVT_max ler01 gap_cont.
move: (c_in).
rewrite in_itv /=.
move=> /andP [c_ge0 c_le1].
case: (eqVneq c 0) => [c_zero | c_neq0].
- move=> t t_in.
  have bound := max_at_c t t_in.
  by rewrite /gap c_zero u0 p0 normr0 subr0 subr_le0 in bound.
- have slope : p^`() c <= `|u^`() c|.
  + apply: derivative_at_norm_max.
    * by rewrite lt_def c_ge0 c_neq0.
    * exact: (du c c_in).
    * exact: (dp c c_in).
    * move=> t t_in.
      apply: max_at_c.
      move: t_in.
      rewrite !in_itv /=.
      move=> /andP [t_ge0 t_le_c].
      by rewrite t_ge0 (le_trans t_le_c c_le1).
  have lt_slope := strict c c_in.
  by rewrite ltNge slope in lt_slope.
Qed.

(* Integrate the power bound by comparing with M t^(i+1)/(i+1)! + eps t. *)
Local Lemma norm_power_step (u : R -> W) (M : R) (i : nat) :
  u 0 = 0 ->
  {in `[0, 1]%R, forall t : R, derivable u t 1} ->
  {in `[0, 1]%R, forall t : R, `|u^`() t| <= M / i`!%:R * t^+i} ->
  {in `[0, 1]%R, forall t : R, `|u t| <= M / i.+1`!%:R * t^+i.+1}.
Proof.
move=> u0 du du_bound y y_in.
apply/ler_addgt0Pr.
move=> eps eps_pos.
pose p := (cst (M / i.+1`!%:R) * id^+i.+1 + cst eps * id)%R.
have dp (t : R) : is_derive t 1 p (M / i`!%:R * t^+i + eps).
- rewrite /p.
  apply: DeriveDef.
  + apply: derivableD.
    * by apply: ex_derive.
    * by apply: ex_derive.
  rewrite deriveD.
  + by apply: ex_derive.
  + by apply: ex_derive.
  rewrite !derive_val !fctE !scaler0 !addr0 scalerA !scaler1.
  rewrite factS natrM.
  by field.

have bound : `|u y| <= p y.
- apply: norm_derivative_comparison.
  + exact: u0.
  + by rewrite /p !fctE expr0n !mulr0 addr0.
  + exact: du.
  + move=> t _.
    have [p_derivable p_val] := dp t.
    exact: p_derivable.
  + move=> t t_in.
    have [p_derivable p_val] := dp t.
    rewrite !derive1E p_val -derive1E.
    apply: (le_lt_trans (du_bound t t_in)).
    by rewrite ltrDl.
  + exact: y_in.

apply: (le_trans bound).
rewrite /p !fctE lerD2l.
apply: ler_piMr.
- exact: (ltW eps_pos).
- by rewrite (itvP y_in).
Qed.

Section interval_comparison.
Context (a : R) (taylor_interval : interval R).
Hypothesis a_in : a \in taylor_interval.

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

(* Parametrize the segment by t in [0,1], including the cases x <= a. *)
Local Lemma interval_line_in (x : R) : x \in taylor_interval ->
  {in `[0, 1]%R, forall t : R, a + t *: (x - a) \in taylor_interval}.
Proof.
move=> x_in t t_in.
apply: (taylor_segment_subset x_in).
move: t_in.
rewrite !in_itv /=.
move=> /andP [t_ge0 t_le1].
change (minr a x <= a + t * (x - a) <= maxr a x).
rewrite /minr /maxr.
case: ifP => ax.
- apply/andP.
  split.
  + by nra.
  + by nra.
- apply/andP.
  split.
  + by nra.
  + by nra.
Qed.

(* Transfer a derivative bound on the interval to a power bound on [0,1]. *)
Local Lemma norm_power_bound (u : R -> W) (M : R) (i : nat) (x : R) :
  {in taylor_interval, forall y : R, derivable u y 1} ->
  {in taylor_interval, forall y : R, `|u^`() y| <= M / i`!%:R * `|y - a|^+i} ->
  x \in taylor_interval ->
  `|u x - u a| <= M / i.+1`!%:R * `|x - a|^+i.+1.
Proof.
move=> du du_bound x_in.
pose h := x - a.
pose g := line a h u.
have segment_in := interval_line_in x_in.
have dg : {in `[0, 1]%R, forall t : R, derivable g t 1}.
- move=> t t_in.
  apply/derivable_line.
  apply: diff_derivable.
  apply/derivable1_diffP.
  apply: du.
  exact: (segment_in t t_in).

(* |g'(t)| = |h| |u'(a + t h)|, so the coefficient gains |h|^(i+1). *)
have bound : `|(g - cst (u a)) 1| <= M * `|h|^+i.+1 / i.+1`!%:R * 1^+i.+1.
- apply: norm_power_step.
  + by rewrite !fctE /g /line scale0r addr0 subrr.
  + move=> t t_in.
    apply: derivableB.
    * exact: (dg t t_in).
    * exact: derivable_cst.
  + move=> t t_in.
    have point_in := segment_in t t_in.
    have du_at := du (a + t *: h) point_in.
    rewrite derive1E deriveB.
    * exact: (dg t t_in).
    * exact: derivable_cst.
    rewrite derive_cst subr0 -derive1E /g derive1_line.
    rewrite deriveE.
    * by apply/derivable1_diffP.
    rewrite (deriv1E du_at) normrZ.
    apply: le_trans.
    * apply: ler_wpM2l.
      -- exact: normr_ge0.
      -- exact: (du_bound (a + t *: h) point_in).
    rewrite [a + t *: h - a]addrAC subrr add0r normrZ.
    rewrite [`|t|]ger0_norm.
    * by rewrite (itvP t_in).
    rewrite exprMn exprS.
    by nra.
  + by rewrite in_itv /= ler01 lexx.
rewrite !fctE /g /line scale1r /h subrKC expr1n mulr1 in bound.
by rewrite mulrAC in bound.
Qed.

End interval_comparison.
End vector_comparison.

Section taylor_remainders.
Context (R : realType) (W : normedModType R) (a : R) (n : nat).

Section taylor_bound.
Context (f : R -> W) (taylor_interval : interval R) (L : R).
Hypothesis a_in : a \in taylor_interval.
Hypothesis df_itv : forall d : nat, (d < n)%N ->
  {in taylor_interval, forall y : R, derivable (f^`(d)) y 1}.
Hypothesis df_n_bound :
  {in taylor_interval, forall y : R, `|f^`(n) y - f^`(n) a| <= L * `|y - a|}.

(* Remainder of f^{(d)} after its degree-i Taylor polynomial at a *)
Local Abbreviation remainder d i := (f^`(d) - taylor_sum (f^`(d)) i a).

(* remainder d i a = f^{(d)}(a) - T_i[f^{(d)}](a) = 0 *)
Local Lemma taylor_remainder_center (d i : nat) : remainder d i a = 0.
Proof. by rewrite !fctE taylor_sum_center subrr. Qed.

(* (remainder d (i+1))'(y) = remainder (d+1) i y *)
Local Lemma is_derive_taylor_remainderS (d i : nat) (y : R) :
  derivable (f^`(d)) y 1 ->
  is_derive y 1 (remainder d i.+1) (remainder d.+1 i y).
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

(* Induct on the Taylor degree i, varying the derivative order d with d + i = n.
   The base case (d, i) = (n, 0) uses df_n_bound; (0, n) gives the desired bound. *)
Local Lemma taylor_remainder_bound_induction (i d : nat) :
  (d + i = n)%N ->
  {in taylor_interval, forall y : R,
    `|remainder d i y| <= L / i.+1`!%:R * `|y - a|^+i.+1}.
Proof.
elim: i d => [|i IH] d.
- (* Base case i = 0, d = n *)
  rewrite addn0.
  move=> -> y y_in.
  rewrite !fctE taylor_sum0 expr1.
  rewrite (_ : 1`! = 1%N) // -natr1 mulr0n add0r divr1.
  exact: (df_n_bound y_in).
- (* Inductive step i + 1 with d + (i + 1) = n *)
  rewrite addnS.
  move=> dn y y_in.
  have step (z : R) : z \in taylor_interval ->
      is_derive z 1 (remainder d i.+1) (remainder d.+1 i z).
  + move=> z_in.
    apply: is_derive_taylor_remainderS.
    apply: df_itv.
    * by lia.
    * exact: z_in.

  (* The derivative of the remainder satisfies the induction hypothesis. *)
  rewrite -[remainder d i.+1 y]subr0 -(taylor_remainder_center d i.+1).
  apply: (norm_power_bound a_in).
  + move=> z /step [derivable_rem derive_rem].
    exact: derivable_rem.
  + move=> z z_in.
    have [derivable_rem derive_rem] := step z z_in.
    rewrite derive1E derive_rem.
    apply: IH.
    * by rewrite addSn.
    * exact: z_in.
  + exact: y_in.
Qed.

(* Specialize to (d, i) = (0, n): |f(x) - T_n[f](x)| <= (L / (n+1)!) |x - a|^{n+1} *)
Lemma taylor_expansion_bound (x : R) :
  x \in taylor_interval ->
  `|f x - taylor_sum f n a x| <= L / n.+1`!%:R * `|x - a|^+n.+1.
Proof.
move=> x_in.
change (`|remainder 0 n x| <= L / n.+1`!%:R * `|x - a|^+n.+1).
apply: taylor_remainder_bound_induction.
- exact: add0n.
- exact: x_in.
Qed.

End taylor_bound.

(* A uniform bound on the next derivative implies the order-n variation bound. *)
Lemma taylor_expansion_bound_derivative (f : R -> W) (I : interval R) (L x : R) :
  a \in I ->
  (forall d : nat, (d <= n)%N ->
    {in I, forall y : R, derivable (f^`(d)) y 1}) ->
  {in I, forall y : R, `|f^`(n.+1) y| <= L} ->
  x \in I ->
  `|f x - taylor_sum f n a x| <= L / n.+1`!%:R * `|x - a|^+n.+1.
Proof.
move=> a_in df bound x_in.
apply: (taylor_expansion_bound a_in).
- move=> d dn.
  apply: df.
  by lia.
- move=> y y_in.
  have variation : `|f^`(n) y - f^`(n) a| <= L / 1`!%:R * `|y - a|^+1.
  + apply: (norm_power_bound a_in).
    * apply: df.
      exact: leqnn.
    * move=> z z_in.
      rewrite fact0 divr1 expr0 mulr1 -derive1nS.
      exact: (bound z z_in).
    * exact: y_in.
  by rewrite factS fact0 muln1 divr1 expr1 in variation.
- exact: x_in.
Qed.

Section local_taylor.
Context (f : R -> W).
Hypothesis df_near : forall d : nat, (d < n)%N ->
  \forall x \near a, derivable (f^`(d)) x 1.
Hypothesis df_n : derivable (f^`(n)) a 1.

(* Peano remainder (little-o):
   forall eps > 0, |f(x) - T_{n+1}[f](x)| <= eps |x - a|^{n+1} near a. *)
Theorem taylor_theorem (eps : R) :
  0 < eps ->
  \forall x \near a, `|f x - taylor_sum f n.+1 a x| <= eps * `|x - a|^+n.+1.
Proof.
move=> eps_pos.

(* Find r > 0 so f^{(d)} is differentiable (d < n) and f^{(n)} has linear approx on I = (a - r, a + r) *)
have [r [r_pos [df_itv approx_itv]]] :
    exists r : R,
      0 < r /\
      {in `]a - r, a + r[%R, forall y : R,
        forall d : nat, (d < n)%N -> derivable (f^`(d)) y 1} /\
      {in `]a - r, a + r[%R, forall y : R,
        `|f^`(n) y - f^`(n) a - (y - a) *: f^`(n.+1) a| <= eps * `|y - a|}.
- apply: nbhs_open_itv2.
  + exact: (near_all_below df_near).
  + rewrite derive1nS.
    exact: (derivable_linear_approx df_n eps_pos).
pose I := (`]a - r, a + r[%R).
have a_in : a \in I.
- rewrite /I in_itv /=.
  by lra.

(* Define T := T_{n+1}[f] and g := f - T, and establish their derivatives on I *)
pose T := taylor_sum f n.+1 a.
pose g := f - T.
have dT_eq (d : nat) : (d <= n.+1)%N ->
    T^`(d) = taylor_sum (f^`(d)) (n.+1 - d) a.
- move=> dn.
  have nS_eq : (d + (n.+1 - d) = n.+1)%N.
  + exact: (subnKC dn).
  rewrite /T -[in LHS]nS_eq.
  exact: derive1n_taylor_sum.
have dT_derivable (d : nat) : (d <= n.+1)%N ->
    {in I, forall y : R, derivable (T^`(d)) y 1}.
- move=> dn y _.
  rewrite dT_eq.
  + exact: dn.
  exact: taylor_sum_derivable.
have dg_derivable (d : nat) : (d < n)%N ->
    {in I, forall y : R, derivable (g^`(d)) y 1}.
- move=> dn.
  apply: derivable_derive1nB_in.
  + move=> j jd y y_in.
    apply: df_itv.
    * exact: y_in.
    * by lia.
  + move=> j jd.
    apply: dT_derivable.
    by lia.
have dg_eq (d : nat) : (d <= n)%N ->
    {in I, forall y : R, g^`(d) y = f^`(d) y - T^`(d) y}.
- move=> dn.
  apply: derive1nB_in.
  + move=> j jd y y_in.
    apply: df_itv.
    * exact: y_in.
    * by lia.
  + move=> j jd.
    apply: dT_derivable.
    by lia.

(* g^{(d)}(a) = 0 for d <= n, so T_m[g] = 0 and |g^{(n)}(y) - g^{(n)}(a)| <= eps |y - a| on I *)
have dg_center (d : nat) : (d <= n)%N -> g^`(d) a = 0.
- move=> dn.
  rewrite dg_eq //.
  rewrite dT_eq.
  + by lia.
  by rewrite taylor_sum_center subrr.
have taylor_g_zero (x : R) : taylor_sum g n a x = 0.
- rewrite /taylor_sum fct_sumE.
  apply: big1.
  move=> i _.
  rewrite /taylor_term !fctE.
  rewrite dg_center.
  + by rewrite -ltnS.
  by rewrite scaler0.
have dg_n_bound :
    {in I, forall y : R, `|g^`(n) y - g^`(n) a| <= eps * `|y - a|}.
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
  rewrite factS fact0 muln1 invr1 mul1r expr1.
  rewrite opprD addrA.
  exact: (approx_itv y y_in).

(* Apply taylor_expansion_bound to g on I: |f(x) - T_{n+1}[f](x)| <= (eps / (n+1)!) |x - a|^{n+1} *)
have itv_near := open_itv_nbhs a_in.
move: itv_near.
apply: filterS.
move=> x x_in.
have rem_bound :
    `|f x - taylor_sum f n.+1 a x| <= eps / n.+1`!%:R * `|x - a|^+n.+1.
- have g_bound : `|g x - taylor_sum g n a x| <= eps / n.+1`!%:R * `|x - a|^+n.+1.
  + apply: taylor_expansion_bound.
    * exact: a_in.
    * exact: dg_derivable.
    * exact: dg_n_bound.
    * exact: x_in.
  rewrite taylor_g_zero subr0 /g /T !fctE in g_bound.
  exact: g_bound.

(* 1 <= (n+1)! => eps / (n+1)! <= eps, then combine with rem_bound *)
have fact_ge1 : (1 : R) <= n.+1`!%:R.
- by rewrite ler1n fact_gt0.
have eps_div_le : eps / n.+1`!%:R <= eps.
- rewrite ler_pdivrMr ?ltr0n ?fact_gt0 //.
  by nra.
have pow_ge0 : 0 <= `|x - a|^+n.+1.
- apply: exprn_ge0.
  exact: normr_ge0.
by nra.
Qed.

(* Local big-O remainder: exists C > 0, |f(x) - T_n[f](x)| <= C |x - a|^{n+1} near a *)
Lemma taylor_expansion_big_O :
  exists2 C : R, 0 < C &
    \forall x \near a, `|f x - taylor_sum f n a x| <= C * `|x - a|^+n.+1.
Proof.
(* Peano theorem at n + 1 with eps = 1 *)
have peano := taylor_theorem ltr01.

(* Set c = f^{(n+1)}(a) / (n+1)! and C = 1 + |c| > 0 *)
pose c := n.+1`!%:R^-1 *: f^`(n.+1) a.
exists (1 + `|c|).
- have c_ge0 : 0 <= `|c|.
  + exact: normr_ge0.
  by lra.

(* |f(x) - T_n(x)| <= |f(x) - T_{n+1}(x)| + |c| |x - a|^{n+1} <= (1 + |c|) |x - a|^{n+1} *)
move: peano.
apply: filterS.
move=> x rem_bound.
rewrite (_ : f x - taylor_sum f n a x =
    (f x - taylor_sum f n.+1 a x) + (x - a)^+n.+1 *: c).
- rewrite taylor_sumS /taylor_term !fctE /c.
  by rewrite scalerA mulrC opprD addrA subrK.
apply: le_trans.
- exact: ler_normD.
- rewrite mulrDl normrZ normrX mulrC.
  rewrite lerD2r.
  exact: rem_bound.
Qed.

End local_taylor.
End taylor_remainders.

Section taylor_bound_v.
Context (R : realType) (V W : normedModType R) (a : V) (n : nat).
Context (f : V -> W) (D : set V) (L : R).
Hypothesis D_convex : convex_set D.
Hypothesis a_in : D a.

(* Convexity keeps a + t *: h on the segment from a to a + h in D. *)
Local Lemma taylor_segment_subset_v (h : V) : D (a + h) ->
  {in `[0, 1]%R, forall t : R, D (a + t *: h)}.
Proof.
move=> endpoint_in t t_in.
move: t_in.
rewrite in_itv /=.
move=> /andP [t_ge0 t_le1].
rewrite (_ : a + t *: h = t *: (a + h) + (1 - t) *: a).
- rewrite scalerDr scalerBl scale1r.
  by rewrite addrAC [t *: a + (a - t *: a)]addrC subrK.
have segment := D_convex (Itv01 t_ge0 t_le1) (mem_set endpoint_in) (mem_set a_in).
exact: (set_mem segment).
Qed.

(* Apply the interval bound to t |-> f(a + t *: h) for a fixed direction h. *)
Lemma taylor_segment_bound (h : V) :
  (forall d : nat, (d < n)%N ->
    {in `[0, 1]%R, forall t : R, derivable ('D_h^(d) f) (a + t *: h) h}) ->
  {in `[0, 1]%R, forall t : R,
    `|'D_h^(n) f (a + t *: h) - 'D_h^(n) f a| <= L * `|h|^+n.+1 * `|t|} ->
  `|f (a + h) - taylor_sum_v f n a (a + h)| <= L / n.+1`!%:R * `|h|^+n.+1.
Proof.
move=> segment_df segment_estimate.

(* Evaluate the line and its Taylor sum at the endpoint. *)
have line1 : line a h f 1 = f (a + h).
- by rewrite /line scale1r.
have zero_in : (0 : R) \in `[0, 1]%R.
- by rewrite in_itv /= lexx ler01.
have one_in : (1 : R) \in `[0, 1]%R.
- by rewrite in_itv /= ler01 lexx.

(* Transfer directional differentiability to the line on [0, 1]. *)
have line_derivable : forall d : nat, (d < n)%N ->
    {in `[0, 1]%R, forall t : R, derivable ((line a h f)^`(d)) t 1}.
- move=> d dn t t_in.
  rewrite derive1n_line.
  apply/derivable_line.
  apply: segment_df.
  + exact: dn.
  + exact: t_in.

(* On the line the order-n variation is bounded by L |h|^{n+1} |t|. *)
have line_derivative_bound :
    {in `[0, 1]%R, forall t : R,
      `|(line a h f)^`(n) t - (line a h f)^`(n) 0| <= (L * `|h|^+n.+1) * `|t - 0|}.
- move=> t t_in.
  rewrite derive1n_line /line scale0r addr0 subr0.
  exact: segment_estimate t t_in.

(* Apply the interval bound to line a h f on [0, 1] at t = 1. *)
have line_bound :
    `|line a h f 1 - taylor_sum (line a h f) n 0 1| <=
      (L * `|h|^+n.+1) / n.+1`!%:R * `|1 - 0|^+n.+1.
- apply: taylor_expansion_bound.
  + exact: zero_in.
  + exact: line_derivable.
  + exact: line_derivative_bound.
  + exact: one_in.
rewrite line1 taylor_sum_line subr0 normr1 expr1n mulr1 in line_bound.
rewrite mulrAC in line_bound.
exact: line_bound.
Qed.

(* The same L controls all points y in D and all directions h. *)
Lemma taylor_expansion_bound_v :
  (forall d : nat, (d < n)%N ->
    forall y : V, D y -> forall h : V, derivable ('D_h^(d) f) y h) ->
  (forall y : V, D y -> forall h : V,
    `|'D_h^(n) f y - 'D_h^(n) f a| <= L * `|h|^+n * `|y - a|) ->
  forall h : V, D (a + h) ->
    `|f (a + h) - taylor_sum_v f n a (a + h)| <= L / n.+1`!%:R * `|h|^+n.+1.
Proof.
move=> df_D df_n_bound h endpoint_in.
have segment_in := taylor_segment_subset_v endpoint_in.
apply: taylor_segment_bound.
- move=> d dn t t_in.
  apply: df_D.
  + exact: dn.
  + exact: (segment_in t t_in).

(* At y = a + t *: h, |h|^n |y - a| = |h|^{n+1} |t|. *)
move=> t t_in.
have point_in := segment_in t t_in.
have step := df_n_bound (a + t *: h) point_in h.
rewrite [a + t *: h - a]addrAC subrr add0r normrZ in step.
rewrite [`|t| * `|h|]mulrC mulrA in step.
by rewrite exprSr mulrA.
Qed.

End taylor_bound_v.
