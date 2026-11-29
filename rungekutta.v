From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import classical_sets functions reals filter.
From mathcomp Require Import topology normedtype derive realfun.

Require Export ode.
Require Import norm_bounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

From mathcomp Require Import ring_tactic field_tactic arithmetic_tactic.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RK2.

Context (R : realType).

Record rk2_coefficients := {
  rk2_alpha : R;
  rk2_beta : R;
  rk2_p : R;
  rk2_q : R;
  rk2_weights_sum : rk2_alpha + rk2_beta = 1;
  rk2_order_t : rk2_beta * rk2_p = 1 / 2;
  rk2_order_x : rk2_beta * rk2_q = 1 / 2
}.

Context (coeffs : rk2_coefficients).
Local Abbreviation alpha := (rk2_alpha coeffs).
Local Abbreviation beta := (rk2_beta coeffs).
Local Abbreviation p := (rk2_p coeffs).
Local Abbreviation q := (rk2_q coeffs).

Context (problem : ode R).
Local Abbreviation f := (ode_f problem).

Local Definition K_1 (t y : R) : R := f t y.

Local Definition K_2 (h t y : R) : R :=
  f (t + p * h) (y + q * h * K_1 t y).

Definition rk2_step (h t y : R) : R :=
  y + h * (alpha * K_1 t y + beta * K_2 h t y).

Local Abbreviation f_domain_t := (ode_f_domain_t problem).
Local Abbreviation f_domain_x := (ode_f_domain_x problem).

Definition K_2_in_domain (h t y : R) : Prop :=
  t + p * h \in f_domain_t /\ y + q * h * K_1 t y \in f_domain_x.

(* Distances in the time-state rectangle use the sum of coordinate distances. *)
Local Definition lipschitz_bound (g : R -> R -> R) (L : R) : Prop :=
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|g s z - g t y| <= L * (`|s - t| + `|z - y|).

Definition lipschitz_on_f_domain (g : R -> R -> R) : Prop :=
  exists2 L : R, 0 <= L & lipschitz_bound g L.

Local Abbreviation f_t := (fun t y : R => (fun s => f s y)^`() t).
Local Abbreviation f_x := (fun t y : R => (f t)^`() y).

Record rk2_regularity := {
  rk2_f_lipschitz : lipschitz_on_f_domain f;
  rk2_derivable_t : forall t y : R, t \in f_domain_t -> y \in f_domain_x ->
    derivable (fun s => f s y) t 1;
  rk2_derivable_x : forall t y : R, t \in f_domain_t -> y \in f_domain_x ->
    derivable (f t) y 1;
  rk2_ft_lipschitz : lipschitz_on_f_domain f_t;
  rk2_fx_lipschitz : lipschitz_on_f_domain f_x
}.

Context (regularity : rk2_regularity).

Local Lemma segment_in_interval (I : interval R) (a b : R) :
  a \in I -> b \in I -> {subset `[a, b]%R <= I}.
Proof.
case: I => l u.
rewrite !itv_boundlr => /andP [la _] /andP [_ bu].
apply: subitvP.
by rewrite subitvE la bu.
Qed.

(* The secant slope is a derivative between the two endpoints, in either order. *)
Local Lemma secant_from (g dg : R -> R) (I : interval R) (a b : R) :
  {in I, forall s : R, is_derive s 1 g (dg s)} -> a \in I -> b \in I ->
  exists c : R, [ /\ c \in I, `|c - a| <= `|b - a| & g b - g a = dg c * (b - a)].
Proof.
move=> deriv aI bI.
have ordered (u v : R) : u <= v -> u \in I -> v \in I ->
    exists2 c : R, c \in `[u, v]%R & g v - g u = dg c * (v - u).
- move=> uv uI vI.
  have sub : {subset `[u, v]%R <= I}.
  + exact: segment_in_interval.
  apply: MVT_segment.
  + exact: uv.
  + move=> s hs.
    apply: deriv.
    apply: sub.
    exact: subset_itv_oo_cc hs.
  + apply: derivable_within_continuous.
    move=> s /sub /deriv [ds _].
    exact: ds.
case: (lerP a b) => ab.
- have [c hc slope] : exists2 c : R, c \in `[a, b]%R & g b - g a = dg c * (b - a).
  + exact: ordered.
  exists c.
  split.
  + exact: (segment_in_interval aI bI hc).
  + move: hc.
    rewrite in_itv /= => /andP [ac cb].
    by rewrite !ger0_norm ?subr_ge0 // lerD2r.
  + exact: slope.
- have [c hc slope] : exists2 c : R, c \in `[b, a]%R & g a - g b = dg c * (a - b).
  + apply: ordered => //.
    exact: ltW.
  exists c.
  split.
  + exact: (segment_in_interval bI aI hc).
  + move: hc.
    rewrite in_itv /= => /andP [bc ca].
    rewrite (distrC c a).
    rewrite ger0_norm ?subr_ge0 //.
    by lra.
  + by rewrite -[g b - g a]opprB slope -mulrN opprB.
Qed.

Section Solution.
Context (x : R -> R) (solution : ode_solution problem x).
Context (a b : R) (ab : a <= b).
Local Abbreviation J := (`[a, b]%R).
Hypothesis window : {subset J <= ode_interval problem}.

Let velocity (t : R) : R := f t (x t).

Local Lemma solution_at (s : R) : s \in J ->
  [ /\ s \in f_domain_t, x s \in f_domain_x & is_derive s 1 x (velocity s)].
Proof.
move=> /window hs.
split.
- apply: ode_interval_in_domain_t.
  exact: hs.
- exact: (ode_solution_in_domain solution hs).
- exact: (ode_solution_derivative solution hs).
Qed.

(* A Lipschitz function is bounded along the solution on a closed time window. *)
Local Lemma along_bound (g : R -> R -> R) :
  lipschitz_on_f_domain g ->
  exists2 M : R, 0 <= M & {in J, forall s : R, `|g s (x s)| <= M}.
Proof.
move=> [k k_ge0 lip].
have aJ : a \in J.
- by rewrite in_itv /= lexx.
move: (solution_at aJ) => [ta xa _].
have cx : {within `[a, b], continuous x}.
- apply: derivable_within_continuous.
  move=> s /solution_at [_ _ [dx _]].
  exact: dx.
have [u hu xmax] : exists2 u : R, u \in J &
    forall s : R, s \in J -> `|x s| <= `|x u|.
- apply: EVT_max => //.
  move=> s.
  apply: continuous_comp.
  + exact: cx.
  + exact: norm_continuous.
pose radius := (b - a) + (`|x u| + `|x a|).
pose M := `|g a (x a)| + k * radius.
have M0 : 0 <= M.
- apply: addr_ge0 => //.
  apply: mulr_ge0 => //.
  rewrite /radius.
  apply: addr_ge0.
  + by rewrite subr_ge0.
  + exact: ge0.
exists M => //.
move=> s hs.
move: (solution_at hs) => [ts xs _].
move: (hs).
rewrite in_itv /= => /andP [as_ sb].
have dx : `|x s - x a| <= `|x u| + `|x a|.
- apply: le_trans.
  + exact: ler_normB.
  + by rewrite lerD2r xmax.
have dg : `|g s (x s) - g a (x a)| <= k * radius.
- apply: le_trans.
  + exact: (lip a (x a) s (x s) ta xa ts xs).
  + apply: ler_wpM2l => //.
    rewrite ger0_norm ?subr_ge0 //.
    apply: lerD => //.
    by rewrite lerD2r.
rewrite -[g s (x s)](subrK (g a (x a))) addrC.
apply: norm_sum_bound => //.
Qed.

Section LocalBounds.
Context (L_f L_partials : R) (L_f_ge0 : 0 <= L_f) (L_partials_ge0 : 0 <= L_partials).
Hypothesis f_lip : lipschitz_bound f L_f.
Hypothesis ft_lip : lipschitz_bound f_t L_partials.
Hypothesis fx_lip : lipschitz_bound f_x L_partials.
Context (V F : R) (V_ge0 : 0 <= V) (F_ge0 : 0 <= F).
Hypothesis speed_bound : {in J, forall s : R, `|velocity s| <= V}.
Hypothesis fx_bound : {in J, forall s : R, `|f_x s (x s)| <= F}.

(* First-order Taylor estimate by two applications of the mean value theorem. *)
Local Lemma f_linear_remainder (t y s z : R) :
  t \in f_domain_t -> y \in f_domain_x -> s \in f_domain_t -> z \in f_domain_x ->
  `|f s z - (f t y + f_t t y * (s - t) + f_x t y * (z - y))| <=
    L_partials * (`|s - t| + `|z - y|) ^+ 2.
Proof.
move=> ht hy hs hz.
have [u [hu du et]] : exists u : R, [ /\ u \in f_domain_t,
    `|u - t| <= `|s - t| & f s z - f t z = f_t u z * (s - t)].
- have deriv : {in f_domain_t, forall r : R, is_derive r 1 (fun u : R => f u z) (f_t r z)}.
  + move=> r hr.
    rewrite derive1E.
    apply: derivableP.
    exact: (rk2_derivable_t regularity).
  exact: secant_from deriv ht hs.
have [w [hw dw ex]] : exists w : R, [ /\ w \in f_domain_x,
    `|w - y| <= `|z - y| & f t z - f t y = f_x t w * (z - y)].
- have deriv : {in f_domain_x, forall r : R, is_derive r 1 (f t) (f_x t r)}.
  + move=> r hr.
    rewrite derive1E.
    apply: derivableP.
    exact: (rk2_derivable_x regularity).
  exact: secant_from deriv hy hz.
pose dist := `|s - t| + `|z - y|.
have bt : `|f_t u z - f_t t y| <= L_partials * dist.
- apply: le_trans.
  + exact: (ft_lip ht hy hu hz).
  + apply: ler_wpM2l.
    * exact: L_partials_ge0.
    * by rewrite /dist lerD2r.
have bx : `|f_x t w - f_x t y| <= L_partials * dist.
- apply: le_trans.
  + exact: (fx_lip ht hy ht hw).
  + rewrite subrr normr0 add0r.
    apply: ler_wpM2l.
    * exact: L_partials_ge0.
    * apply: le_trans.
      -- exact: dw.
      -- by rewrite /dist lerDr //.
have decomp : f s z - (f t y + f_t t y * (s - t) + f_x t y * (z - y)) =
    (f_t u z - f_t t y) * (s - t) + (f_x t w - f_x t y) * (z - y).
- rewrite !mulrBl -et -ex.
  by ring.
have dist2 : L_partials * dist ^+ 2 = L_partials * dist * `|s - t| + L_partials * dist * `|z - y|.
- rewrite /dist.
  by ring.
rewrite decomp dist2.
apply: norm_sum_bound.
- apply: norm_product_bound.
  + exact: bt.
  + exact: lexx.
- apply: norm_product_bound.
  + exact: bx.
  + exact: lexx.
Qed.

Let velocity_L : R := L_f * (1 + V).
Local Lemma velocity_L_ge0 : 0 <= velocity_L.
Proof.
apply: mulr_ge0.
- exact: L_f_ge0.
- by apply: addr_ge0.
Qed.

Let acceleration (t : R) : R := f_t t (x t) + f_x t (x t) * velocity t.
Local Definition Phi (h t : R) : R := velocity t + h / 2 * acceleration t.
Local Definition exact_constant : R := L_partials * (1 + V) ^+ 2 + F * velocity_L.
Local Definition stage_constant : R := L_partials * (`|p| + `|q| * V) ^+ 2.

Local Lemma exact_constant_ge0 : 0 <= exact_constant.
Proof.
apply: addr_ge0.
- apply: mulr_ge0.
  + exact: L_partials_ge0.
  + exact: sqr_ge0.
- apply: mulr_ge0 => //.
  exact: velocity_L_ge0.
Qed.

Local Lemma displacement_bound (t s : R) : t \in J -> s \in J ->
  `|x s - x t| <= V * `|s - t|.
Proof.
move=> ht hs.
have [u [hu _ ->]] : exists u : R, [ /\ u \in J, `|u - t| <= `|s - t| &
    x s - x t = velocity u * (s - t)].
- apply: secant_from => //.
  by move=> r /solution_at [].
apply: norm_product_bound => //.
exact: speed_bound.
Qed.

Local Lemma velocity_lipschitz (t s : R) : t \in J -> s \in J ->
  `|velocity s - velocity t| <= velocity_L * `|s - t|.
Proof.
move=> ht hs.
move: (solution_at ht) => [tt xt _].
move: (solution_at hs) => [ts xs _].
apply: le_trans.
- exact: (f_lip tt xt ts xs).
- rewrite /velocity_L -mulrA.
  apply: ler_wpM2l.
  + exact: L_f_ge0.
  rewrite mulrDl mul1r lerD2l.
  exact: displacement_bound.
Qed.

Local Lemma euler_remainder (t s : R) : t \in J -> s \in J ->
  `|x s - x t - velocity t * (s - t)| <= velocity_L * `|s - t| ^+ 2.
Proof.
move=> ht hs.
pose g := (x - cst (velocity t) * (id - cst t))%R.
have dg (r : R) : r \in J -> is_derive r 1 g (velocity r - velocity t).
- move=> /solution_at [_ _ dx].
  rewrite /g.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by ring.
have [u [hu du slope]] : exists u : R, [ /\ u \in J, `|u - t| <= `|s - t| &
    g s - g t = (velocity u - velocity t) * (s - t)].
- exact: secant_from dg ht hs.
rewrite /g !fctE subrr mulr0 subr0 in slope.
rewrite addrAC slope expr2 mulrA.
apply: norm_product_bound => //.
apply: le_trans.
- exact: velocity_lipschitz ht hu.
- apply: ler_wpM2l => //.
  exact: velocity_L_ge0.
Qed.

Local Lemma velocity_remainder (t s : R) : t \in J -> s \in J ->
  `|velocity s - (velocity t + acceleration t * (s - t))| <=
    exact_constant * `|s - t| ^+ 2.
Proof.
move=> ht hs.
move: (solution_at ht) => [tt xt _].
move: (solution_at hs) => [ts xs _].
pose dt := s - t.
pose dy := x s - x t.
pose linear := velocity t + f_t t (x t) * dt + f_x t (x t) * dy.
have first : `|velocity s - linear| <= L_partials * (1 + V) ^+ 2 * `|dt| ^+ 2.
- rewrite -mulrA -exprMn.
  apply: le_trans.
  + exact: f_linear_remainder tt xt ts xs.
  + apply: ler_wpM2l.
    * exact: L_partials_ge0.
    apply: lerXn2r.
    * exact: ge0.
    * apply: mulr_ge0 => //.
      by apply: addr_ge0.
    * rewrite mulrDl mul1r lerD2l.
      exact: displacement_bound.
have second : `|f_x t (x t) * (dy - velocity t * dt)| <= F * (velocity_L * `|dt| ^+ 2).
- apply: norm_product_bound.
  + exact: fx_bound.
  + exact: euler_remainder.
have decomp : velocity s - (velocity t + acceleration t * dt) =
    (velocity s - linear) + f_x t (x t) * (dy - velocity t * dt).
- rewrite /linear /acceleration.
  by ring.
rewrite -/dt decomp /exact_constant mulrDl -[F * _ * _]mulrA.
exact: norm_sum_bound first second.
Qed.

Local Lemma exact_remainder (t h : R) : t \in J -> t + h \in J -> 0 <= h ->
  `|x (t + h) - (x t + h * Phi h t)| <= exact_constant * h ^+ 3.
Proof.
move=> ht he h0.
pose dt := (id - cst t : R -> R)%R.
pose g := (x - (cst (velocity t) * dt + cst (acceleration t / 2) * dt ^+ 2))%R.
have dg (r : R) : r \in J ->
    is_derive r 1 g (velocity r - (velocity t + acceleration t * (r - t))).
- move=> /solution_at [_ _ dx].
  rewrite /g /dt.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by field.
have [u [hu du slope]] : exists u : R, [ /\ u \in J,
    `|u - t| <= `|t + h - t| & g (t + h) - g t =
    (velocity u - (velocity t + acceleration t * (u - t))) * (t + h - t)].
- exact: secant_from dg ht he.
have step_size : t + h - t = h.
- by ring.
rewrite step_size in du slope.
rewrite (ger0_norm h0) in du.
have rem : x (t + h) - (x t + h * Phi h t) = g (t + h) - g t.
- rewrite /g /dt /Phi !fctE.
  by field.
rewrite rem slope (exprSr h 2) mulrA.
apply: norm_product_bound.
- apply: le_trans.
  + exact: velocity_remainder ht hu.
  + apply: ler_wpM2l.
    * exact: exact_constant_ge0.
    apply: lerXn2r => //.
    exact: normr_ge0.
- by rewrite ger0_norm.
Qed.

Local Lemma numerical_remainder (t h : R) : t \in J -> 0 <= h ->
  K_2_in_domain h t (x t) ->
  `|rk2_step h t (x t) - (x t + h * Phi h t)| <= `|beta| * stage_constant * h ^+ 3.
Proof.
move=> ht h0 [hs hz].
move: (solution_at ht) => [tt xt _].
pose dt := p * h.
pose dy := q * h * velocity t.
pose linear := velocity t + f_t t (x t) * dt + f_x t (x t) * dy.
have stage : `|K_2 h t (x t) - linear| <= stage_constant * h ^+ 2.
- move: (f_linear_remainder tt xt hs hz).
  rewrite [t + _ - t]addrAC subrr add0r [x t + _ - x t]addrAC subrr add0r => bound.
  apply: le_trans.
  + exact: bound.
  + rewrite /stage_constant -(mulrA L_partials) -exprMn.
    apply: ler_wpM2l.
    * exact: L_partials_ge0.
    apply: lerXn2r.
    * exact: ge0.
    * apply: mulr_ge0 => //.
      apply: addr_ge0 => //.
      by apply: mulr_ge0.
    * rewrite !normrM (ger0_norm h0) mulrDl lerD2l mulrAC.
      apply: ler_wpM2r => //.
      apply: ler_wpM2l => //.
      exact: speed_bound.
have match_Phi : alpha * velocity t + beta * linear = Phi h t.
- rewrite /linear /dt /dy /Phi /acceleration.
  rewrite (_ : alpha * velocity t + beta * (velocity t + f_t t (x t) * (p * h) +
      f_x t (x t) * (q * h * velocity t)) =
      (alpha + beta) * velocity t + h * ((beta * p) * f_t t (x t) +
      (beta * q) * (f_x t (x t) * velocity t))).
  + by ring.
  rewrite rk2_weights_sum rk2_order_t rk2_order_x.
  by field.
have difference : rk2_step h t (x t) - (x t + h * Phi h t) =
    (h * beta) * (K_2 h t (x t) - linear).
- rewrite /rk2_step -match_Phi /velocity /K_1.
  by ring.
have factor : `|beta| * stage_constant * h ^+ 3 =
    (h * `|beta|) * (stage_constant * h ^+ 2).
- by ring.
rewrite difference normrM normrM (ger0_norm h0) factor.
apply: ler_wpM2l.
- by apply: mulr_ge0.
- exact: stage.
Qed.

End LocalBounds.

Local Lemma lipschitz_boundW (g : R -> R -> R) (k K : R) :
  lipschitz_bound g k -> k <= K -> lipschitz_bound g K.
Proof.
move=> lip leK t y s z ht hy hs hz.
apply: le_trans.
- exact: (lip t y s z ht hy hs hz).
- by apply: ler_wpM2r.
Qed.

(* The same constant works for every admissible step in the time window. *)
Lemma rk2_local_error :
  exists2 C : R, 0 <= C & forall t h : R, t \in J -> t + h \in J -> 0 <= h ->
    K_2_in_domain h t (x t) -> `|x (t + h) - rk2_step h t (x t)| <= C * h ^+ 3.
Proof.
have [V V_ge0 speed] : exists2 V : R, 0 <= V & {in J, forall t : R, `|velocity t| <= V}.
- exact: along_bound (rk2_f_lipschitz regularity).
have [F F_ge0 fx] : exists2 F : R, 0 <= F & {in J, forall t : R, `|f_x t (x t)| <= F}.
- exact: along_bound (rk2_fx_lipschitz regularity).
move: (rk2_f_lipschitz regularity) => [L_f L_f_ge0 f_lip].
move: (rk2_ft_lipschitz regularity) => [L_t L_t_ge0 ft_lip].
move: (rk2_fx_lipschitz regularity) => [L_x L_x_ge0 fx_lip].
pose L_partials := Num.max L_t L_x.
have L_partials_ge0 : 0 <= L_partials.
- by rewrite /L_partials le_max L_t_ge0.
have ft_common : lipschitz_bound f_t L_partials.
- apply: lipschitz_boundW.
  + exact: ft_lip.
  + by rewrite /L_partials le_max lexx.
have fx_common : lipschitz_bound f_x L_partials.
- apply: lipschitz_boundW.
  + exact: fx_lip.
  + by rewrite /L_partials le_max lexx orbT.
exists (exact_constant L_f L_partials V F + `|beta| * stage_constant L_partials V).
- apply: addr_ge0.
  + by apply: exact_constant_ge0.
  + apply: mulr_ge0 => //.
    apply: mulr_ge0.
    * exact: L_partials_ge0.
    * exact: sqr_ge0.
move=> t h ht he h0 stage.
pose center := x t + h * Phi h t.
have triangle : `|x (t + h) - rk2_step h t (x t)| <=
    `|x (t + h) - center| + `|center - rk2_step h t (x t)|.
- exact: ler_distD.
apply: le_trans.
- exact: triangle.
- rewrite mulrDl.
  apply: lerD.
  + apply: exact_remainder => //.
  + rewrite distrC.
    by apply: numerical_remainder.
Qed.

End Solution.
End RK2.
