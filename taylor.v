(* Taylor remainder theorems:
   1. local_taylor_helpers -- local derivatives and difference quotients
   2. vector_comparison and interval_comparison -- Cauchy mean value inequality
   3. taylor_remainders    -- bounds at a fixed center and order
      - taylor_bound       -- interval bound for R -> W
      - local_taylor       -- Peano and local big-O remainder bounds
   4. taylor_bound_v       -- segment and convex set bounds for V -> W *)

From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive realfun convex.
From mathcomp Require Import arithmetic_tactic zify.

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

(* ========== BEGIN REVIEW - Cauchy mean value inequality for R -> W ========== *)
(* Revisit how maximizing |gap| and taking both one-sided limits gives
   cauchy_MVT_norm, then how cauchy_MVT_power supplies xi for Taylor induction. *)

Section vector_comparison.
Context (R : realType) (W : normedModType R).

(* A continuous gap vanishing at both endpoints attains its largest
   absolute value inside the interval, even when it vanishes everywhere. *)
Local Lemma interior_norm_max (F : R -> R) (a b : R) :
  a < b -> {within `[a, b], continuous F} -> F a = 0 -> F b = 0 ->
  exists2 c : R, c \in `]a, b[%R &
    {in `[a, b]%R, forall t : R, `|F t| <= `|F c|}.
Proof.
move=> ab cont Fa Fb.
have cont_norm : {within `[a, b], continuous (fun t => `|F t|)}.
- move=> t.
  apply: cvg_norm.
  exact: cont.
have [c c_in largest] := EVT_max (ltW ab) cont_norm.
case: (boolP (c \in `]a, b[%R)) => [inside | endpoint].
- exists c.
  + exact: inside.
  + exact: largest.
- have Fc : F c = 0.
  + case: (eqVneq c a) => [-> | ca].
    * exact: Fa.
    case: (eqVneq c b) => [-> | cb].
    * exact: Fb.
    have inside : c \in `]a, b[%R.
    * by rewrite in_itv /= !lt_def !(itvP c_in) ca eq_sym cb.
    by rewrite inside in endpoint.
  exists ((a + b) / 2).
  + exact: (mid_in_itvoo ab).
  + move=> t t_in.
    apply: (le_trans (largest t t_in)).
    by rewrite Fc normr0 normr_ge0.
Qed.

(* A one-sided bound on increments controls both signs of the derivative
   at an interior point. Only the difference quotients of p and f are used. *)
Local Lemma norm_slope_bound (f : R -> W) (p : R -> R) (a b c : R) :
  c \in `]a, b[%R -> derivable f c 1 -> derivable p c 1 ->
  {in `[a, b]%R, forall t : R, p t - p c <= `|f t - f c|} ->
  `|p^`() c| <= `|f^`() c|.
Proof.
rewrite in_itv /=.
move=> /andP [ac cb] df dp increment.
have p_cvg := cvg_derive_quotient dp.
have f_cvg := cvg_derive_quotient df.
rewrite ler_norml.
apply/andP.
split.
- (* For t < c the denominator is negative. *)
  rewrite lerNl.
  apply: (ler_cvg_to (cvgN (cvg_dnbhs_at_left p_cvg))
                     (cvg_norm (cvg_dnbhs_at_left f_cvg))).
  have left_near : \forall t \near c^'-, a <= t /\ t < c.
  + exact: (filterI (nbhs_left_ge ac) (nbhs_left_lt c)).
  move: left_near.
  apply: filterS.
  move=> t [at_least t_lt_c].
  have t_in : t \in `[a, b]%R.
  + by rewrite in_itv /= at_least (ltW (lt_trans t_lt_c cb)).
  have inv_neg : (t - c)^-1 < 0.
  + by rewrite invr_lt0 subr_lt0.
  rewrite !fctE normrZ ltr0_norm // mulNr lerN2.
  change ((t - c)^-1 * `|f t - f c| <= (t - c)^-1 * (p t - p c)).
  rewrite ler_nM2l //.
  exact: (increment t t_in).
- (* For t > c the denominator is positive. *)
  apply: (ler_cvg_to (cvg_dnbhs_at_right p_cvg)
                     (cvg_norm (cvg_dnbhs_at_right f_cvg))).
  have right_near : \forall t \near c^'+, c < t /\ t <= b.
  + exact: (filterI (nbhs_right_gt c) (nbhs_right_le cb)).
  move: right_near.
  apply: filterS.
  move=> t [c_lt_t at_most].
  have t_in : t \in `[a, b]%R.
  + by rewrite in_itv /= at_most (ltW (lt_trans ac c_lt_t)).
  have inv_pos : 0 < (t - c)^-1.
  + by rewrite invr_gt0 subr_gt0.
  rewrite normrZ gtr0_norm //.
  change ((t - c)^-1 * (p t - p c) <= (t - c)^-1 * `|f t - f c|).
  rewrite ler_pM2l //.
  exact: (increment t t_in).
Qed.

(* Cauchy's mean value inequality for a normed-space-valued numerator. *)
Lemma cauchy_MVT_norm (f df : R -> W) (g dg : R -> R) (a b : R) :
  a < b ->
  {within `[a, b], continuous f} ->
  {within `[a, b], continuous g} ->
  (forall t : R, t \in `]a, b[%R -> is_derive t 1 f (df t)) ->
  (forall t : R, t \in `]a, b[%R -> is_derive t 1 g (dg t)) ->
  (forall t : R, t \in `]a, b[%R -> dg t != 0) ->
  exists2 c : R, c \in `]a, b[%R &
    `|f b - f a| / `|g b - g a| <= `|df c| / `|dg c|.
Proof.
move=> ab cf cg f_df g_dg dg_neq0.
have denom_neq0 := differentiable_subr_neq0 ab cg g_dg dg_neq0.

(* The gap is zero at both endpoints. Maximize its absolute value. *)
pose k := `|f b - f a| / (g b - g a).
pose p (t : R) := k * g t.
pose gap (t : R) := `|f t - f a| - (p t - p a).
have gap_cont : {within `[a, b], continuous gap}.
- move=> t.
  apply: cvgB.
  + apply: cvg_norm.
    apply: cvgB.
    * exact: cf.
    * exact: cvg_cst.
  + apply: cvgB.
    * apply: cvgM.
      -- exact: cvg_cst.
      -- exact: cg.
    * exact: cvg_cst.
have gap_a : gap a = 0.
- by rewrite /gap !subrr normr0 subr0.
have gap_b : gap b = 0.
- by rewrite /gap /p -mulrBr /k divfK // subrr.
have [c c_in largest] := interior_norm_max ab gap_cont gap_a gap_b.
have [f_derivable f_val] := f_df c c_in.
have dp : is_derive c 1 p (k * dg c).
- apply: is_deriveZ.
  exact: (g_dg c c_in).
have [p_derivable p_val] := dp.

(* The sign of the gap selects p or -p. The reverse triangle inequality
   bounds the corresponding scalar increments by the norm of f(t) - f(c). *)
have dist (t : R) : `| `|f t - f a| - `|f c - f a| | <= `|f t - f c|.
- have triangle := ler_dist_dist (f t - f a) (f c - f a).
  by rewrite opprB addrA subrK in triangle.
have slope : `|p^`() c| <= `|f^`() c|.
- case: (leP 0 (gap c)) => sign.
  + rewrite -[p^`() c]opprK normrN.
    rewrite derive1E -deriveN // -derive1E.
    apply: norm_slope_bound.
    * exact: c_in.
    * exact: f_derivable.
    * exact: (derivableN p_derivable).
    * move=> t t_in.
      have bound := largest t t_in.
      rewrite [`|gap c|]ger0_norm // ler_norml in bound.
      have triangle := dist t.
      rewrite ler_norml in triangle.
      rewrite /gap in bound.
      rewrite !fctE.
      by lra.
  + apply: norm_slope_bound.
    * exact: c_in.
    * exact: f_derivable.
    * exact: p_derivable.
    * move=> t t_in.
      have bound := largest t t_in.
      rewrite [`|gap c|]ltr0_norm // ler_norml in bound.
      have triangle := dist t.
      rewrite ler_norml in triangle.
      rewrite /gap in bound.
      by lra.

(* Divide by |g'(c)| to recover the endpoint ratio. *)
exists c.
- exact: c_in.
- rewrite ler_pdivlMr.
  + by rewrite normr_gt0 dg_neq0.
  rewrite !derive1E f_val p_val normrM /k normf_div normr_id in slope.
  exact: slope.
Qed.

End vector_comparison.

Section interval_comparison.
Context (R : realType) (W : normedModType R).
Context (a : R) (taylor_interval : interval R).
Hypothesis a_in : a \in taylor_interval.

(* The closed segment between a and x stays in the interval. *)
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

(* Compare u with P(z) = (z - a)^(k+1). The case k = 0 is the usual
   mean value inequality, and k = i+1 lowers the Taylor degree by one. *)
Local Lemma cauchy_MVT_power (u du : R -> W) (k : nat) (x : R) :
  {in taylor_interval, forall z : R, is_derive z 1 u (du z)} ->
  x \in taylor_interval -> x != a ->
  exists xi : R, [/\ xi \in taylor_interval, xi != a &
    `|u x - u a| / `|x - a|^+k.+1 <= `|du xi| / (k.+1%:R * `|xi - a|^+k)].
Proof.
move=> u_du x_in xa.
have closed_subset := taylor_segment_subset x_in.
have open_subset : {subset `]minr a x, maxr a x[%R <= taylor_interval}.
- move=> z z_in.
  apply: closed_subset.
  exact: (subset_itv_oo_cc z_in).
have z_neq_a (z : R) : z \in `]minr a x, maxr a x[%R -> z != a.
- move=> z_in.
  apply/eqP.
  move=> za.
  move: z_in.
  by rewrite za in_itv /= gt_min lt_max !ltxx ?orbF ?orFb lt_asym.

(* The derivative of P does not vanish on the open segment. *)
pose P := (id - cst a)^+k.+1.
pose dP (z : R) := k.+1%:R * (z - a)^+k.
have P_derivable (z : R) : derivable P z 1.
- by apply: ex_derive.
have [xi xi_in ratio] :
    exists2 xi : R, xi \in `]minr a x, maxr a x[%R &
      `|u (maxr a x) - u (minr a x)| / `|P (maxr a x) - P (minr a x)| <=
      `|du xi| / `|dP xi|.
- apply: cauchy_MVT_norm.
  + rewrite lt_max !gt_min !ltxx /= orbF.
    exact: lt_total.
  + apply: derivable_within_continuous.
    move=> z z_in.
    have [u_derivable u_val] := u_du z (closed_subset z z_in).
    exact: u_derivable.
  + apply: derivable_within_continuous.
    move=> z _.
    exact: P_derivable.
  + move=> z z_in.
    exact: (u_du z (open_subset z z_in)).
  + move=> z _.
    apply: DeriveDef.
    * exact: P_derivable.
    * rewrite /P /dP.
      by rewrite derive_val !fctE subr0 scaler1.
  + move=> z z_in.
    rewrite /dP.
    apply: mulf_neq0.
    * by rewrite pnatr_eq0.
    * apply: expf_neq0.
      rewrite subr_eq0.
      exact: (z_neq_a z z_in).

(* Norms remove the orientation of the segment. *)
exists xi.
split.
- exact: (open_subset xi xi_in).
- exact: (z_neq_a xi xi_in).
- rewrite /dP normrM normr_nat normrX in ratio.
  rewrite /minr /maxr in ratio.
  case: ifP ratio => ax.
  + by rewrite /P !fctE subrr expr0n subr0 normrX.
  + rewrite [`|u a - u x|]distrC [`|P a - P x|]distrC.
    by rewrite /P !fctE subrr expr0n subr0 normrX.
Qed.

End interval_comparison.

(* =========== END REVIEW - Cauchy mean value inequality for R -> W =========== *)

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
  case: (eqVneq y a) => [-> | ya].
  + by rewrite taylor_remainder_center subrr !normr0 expr0n mulr0.

  (* Compare R_{d,i+1} with (z - a)^(i+2) at an intermediate point xi. *)
  have step : {in taylor_interval, forall z : R,
      is_derive z 1 (remainder d i.+1) (remainder d.+1 i z)}.
  + move=> z z_in.
    apply: is_derive_taylor_remainderS.
    apply: df_itv.
    * by lia.
    * exact: z_in.
  have [xi [xi_in xi_neq_a ratio]] := cauchy_MVT_power a_in i.+1 step y_in ya.
  rewrite taylor_remainder_center subr0 in ratio.

  (* Clear the two positive denominators, then cancel i+2 against (i+2)!. *)
  have y_power_pos : 0 < `|y - a|^+i.+2.
  + by rewrite exprn_gt0 // normr_gt0 subr_eq0.
  have xi_power_pos : 0 < i.+2%:R * `|xi - a|^+i.+1.
  + apply: mulr_gt0.
    * by rewrite ltr0n.
    * by rewrite exprn_gt0 // normr_gt0 subr_eq0.
  rewrite -ler_pdivrMr //.
  apply: (le_trans ratio).
  rewrite ler_pdivrMr //.
  rewrite factS natrM [i.+2%:R * i.+1`!%:R]mulrC invfM.
  rewrite !mulrA divfK ?pnatr_eq0 //.
  apply: IH.
  + by rewrite addSn.
  + exact: xi_in.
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
  case: (eqVneq y a) => [-> | ya].
  + by rewrite !subrr !normr0 mulr0.
  have step : {in I, forall z : R,
      is_derive z 1 (f^`(n)) (f^`(n.+1) z)}.
  + move=> z z_in.
    rewrite derive1nS derive1E.
    apply: derivableP.
    apply: df.
    * exact: leqnn.
    * exact: z_in.
  have [xi [xi_in xi_neq_a ratio]] := cauchy_MVT_power a_in 0%N step y_in ya.
  rewrite expr1 expr0 mulr1 divr1 in ratio.
  rewrite -ler_pdivrMr.
  + by rewrite normr_gt0 subr_eq0.
  exact: (le_trans ratio (bound xi xi_in)).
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
