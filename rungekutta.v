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

(* One explicit two-stage step from (t, y) to time t + h. *)
Record rk2_coefficients (R : realType) := {
  rk2_alpha : R;
  rk2_beta : R;
  rk2_p : R;
  rk2_q : R
}.

Section RK2.

Context (R : realType) (coeffs : rk2_coefficients R) (problem : ode R).

Local Definition K_1 (t y : R) : R := ode_f problem t y.

Local Definition K_2 (h t y : R) : R :=
  ode_f problem (t + rk2_p coeffs * h) (y + rk2_q coeffs * h * K_1 t y).

Definition rk2_step (h t y : R) : R :=
  y + h * (rk2_alpha coeffs * K_1 t y + rk2_beta coeffs * K_2 h t y).

End RK2.

Section OneStepError.

Context (R : realType) (coeffs : rk2_coefficients R) (problem : ode R).

Local Abbreviation alpha := (rk2_alpha coeffs).
Local Abbreviation beta := (rk2_beta coeffs).
Local Abbreviation p := (rk2_p coeffs).
Local Abbreviation q := (rk2_q coeffs).

Local Abbreviation f := (ode_f problem).
Local Abbreviation f_domain_t := (ode_f_domain_t problem).
Local Abbreviation f_domain_x := (ode_f_domain_x problem).
Local Abbreviation f_t := (fun t y : R => (fun s => f s y)^`() t).
Local Abbreviation f_x := (fun t y : R => (f t)^`() y).

(* Admissibility of the shifted point where the second stage evaluates f. *)
Definition K_2_in_domain (h t y : R) : Prop :=
  t + p * h \in f_domain_t /\ y + q * h * K_1 problem t y \in f_domain_x.

(* Distances in the time-state rectangle use the sum of coordinate distances. *)
Definition lipschitz_on_f_domain (g : R -> R -> R) : Prop :=
  exists2 L : R, 0 <= L & forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|g s z - g t y| <= L * (`|s - t| + `|z - y|).

Record rk2_local_error_conditions : Prop := {
  (* The weights match the velocity term and both contributions to acceleration. *)
  rk2_weights_sum : alpha + beta = 1;
  rk2_order_t : beta * p = 1 / 2;
  rk2_order_x : beta * q = 1 / 2;

  (* Regularity of the ODE field on the time-state rectangle. *)
  rk2_f_lipschitz : lipschitz_on_f_domain f;
  rk2_derivable_t : forall t y : R, t \in f_domain_t -> y \in f_domain_x ->
    derivable (fun s => f s y) t 1;
  rk2_derivable_x : forall t y : R, t \in f_domain_t -> y \in f_domain_x ->
    derivable (f t) y 1;
  rk2_ft_lipschitz : lipschitz_on_f_domain f_t;
  rk2_fx_lipschitz : lipschitz_on_f_domain f_x
}.

Context (rk2_conditions : rk2_local_error_conditions).

Section OneStepEstimates.

Context (start step : R).
Context (start_in : start \in ode_interval problem).
Context (end_in : start + step \in ode_interval problem).
Context (L_f L_partials : R) (L_f_ge0 : 0 <= L_f) (L_partials_ge0 : 0 <= L_partials).
Context (f_lip :
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f s z - f t y| <= L_f * (`|s - t| + `|z - y|)).
Context (partials_lip :
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f_t s z - f_t t y| <= L_partials * (`|s - t| + `|z - y|) /\
    `|f_x s z - f_x t y| <= L_partials * (`|s - t| + `|z - y|)).

Context (V M_x : R) (V_ge0 : 0 <= V) (M_x_ge0 : 0 <= M_x).

Section ExactSolution.

Context (x : R -> R) (solution : ode_solution problem x).

Context (speed_bound : forall s : R, s \in ode_interval problem -> `|f s (x s)| <= V).
Context (fx_bound : forall s : R, s \in ode_interval problem -> `|f_x s (x s)| <= M_x).

(* A single Lipschitz constant controls both partial derivatives on the rectangle. *)
Local Lemma partials_lipschitz :
  exists2 L : R, 0 <= L & forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f_t s z - f_t t y| <= L * (`|s - t| + `|z - y|) /\
    `|f_x s z - f_x t y| <= L * (`|s - t| + `|z - y|).
Proof.
move/rk2_ft_lipschitz: (rk2_conditions) => [L_t L_t_ge0 ft_lip].
move/rk2_fx_lipschitz: (rk2_conditions) => [L_x L_x_ge0 fx_lip].
exists (Num.max L_t L_x).
- by rewrite le_max L_t_ge0.
move=> t y s z ht hy hs hz.
split.
- apply: le_trans.
  + apply: ft_lip.
    * exact: ht.
    * exact: hy.
    * exact: hs.
    * exact: hz.
  + apply: ler_wpM2r => //.
    by rewrite le_max lexx.
- apply: le_trans.
  + apply: fx_lip.
    * exact: ht.
    * exact: hy.
    * exact: hs.
    * exact: hz.
  + apply: ler_wpM2r => //.
    by rewrite le_max lexx orbT.
Qed.

(* Both coordinate increments in the Taylor estimate can have either sign. *)
Local Lemma between_in_interval (I : interval R) (a b c : R) :
  a \in I -> b \in I -> a <= c <= b -> c \in I.
Proof.
case: I => l u.
rewrite !itv_boundlr => /andP [la _] /andP [_ bu] /andP [ac cb].
apply/andP.
split.
- apply: le_trans.
  + exact: la.
  + by rewrite bnd_simp.
- have cb_bound : (BRight c <= BRight b)%O.
  + by rewrite bnd_simp.
  apply: le_trans.
  + exact: cb_bound.
  + exact: bu.
Qed.

(* The secant slope is a derivative between the two endpoints, in either order. *)
Local Lemma secant_from (g dg : R -> R) (I : interval R) (a b : R) :
  {in I, forall s : R, is_derive s 1 g (dg s)} -> a \in I -> b \in I ->
  exists c : R, [ /\ c \in I, `|c - a| <= `|b - a| & g b - g a = dg c * (b - a)].
Proof.
move=> deriv aI bI.
have ordered (u v : R) : u <= v -> u \in I -> v \in I ->
    exists2 c : R, u <= c <= v & g v - g u = dg c * (v - u).
- move=> uv uI vI.
  have inside (c : R) : u <= c <= v -> c \in I.
  + move=> between.
    apply: between_in_interval.
    * exact: uI.
    * exact: vI.
    * exact: between.
  apply: MVT_segment.
  + exact: uv.
  + move=> c hc.
    apply: deriv.
    apply: inside.
    apply: subset_itv_oo_cc.
    exact: hc.
  + apply: derivable_within_continuous.
    move=> c /inside /deriv [dc _].
    exact: dc.
case: (lerP a b) => ab.
- have [c hc slope] : exists2 c : R, a <= c <= b & g b - g a = dg c * (b - a).
  + apply: ordered.
    * exact: ab.
    * exact: aI.
    * exact: bI.
  exists c.
  split.
  + apply: between_in_interval.
    * exact: aI.
    * exact: bI.
    * exact: hc.
  + move/andP: hc => [ac cb].
    by rewrite !ger0_norm ?subr_ge0 // lerD2r.
  + exact: slope.
- have [c hc slope] : exists2 c : R, b <= c <= a & g a - g b = dg c * (a - b).
  + apply: ordered => //.
    apply: ltW.
    exact: ab.
  exists c.
  split.
  + apply: between_in_interval.
    * exact: bI.
    * exact: aI.
    * exact: hc.
  + move/andP: hc => [bc ca].
    rewrite [`|c - a|]distrC.
    rewrite ger0_norm ?subr_ge0 //.
    by lra.
  + by rewrite -[g b - g a]opprB slope -mulrN opprB.
Qed.

Let velocity (t : R) : R := f t (x t).

Local Lemma solution_at (s : R) : s \in ode_interval problem ->
  [ /\ s \in f_domain_t, x s \in f_domain_x & is_derive s 1 x (velocity s)].
Proof.
move=> hs.
split.
- apply: ode_interval_in_domain_t.
  exact: hs.
- apply: ode_solution_in_domain.
  + exact: solution.
  + exact: hs.
- apply: ode_solution_derivative.
  + exact: solution.
  + exact: hs.
Qed.

(* Both one-step expansions use x t + h * Phi h t, the quadratic Taylor
   polynomial with acceleration f_t + f_x * x' at the starting time. *)
Let acceleration (t : R) : R := f_t t (x t) + f_x t (x t) * velocity t.
Local Definition Phi (h t : R) : R := velocity t + h / 2 * acceleration t.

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
    apply: rk2_derivable_t.
    * exact: rk2_conditions.
    * exact: hr.
    * exact: hz.
  move/secant_from: deriv => secant.
  apply: secant.
  + exact: ht.
  + exact: hs.
have [w [hw dw ex]] : exists w : R, [ /\ w \in f_domain_x,
    `|w - y| <= `|z - y| & f t z - f t y = f_x t w * (z - y)].
- have deriv : {in f_domain_x, forall r : R, is_derive r 1 (f t) (f_x t r)}.
  + move=> r hr.
    rewrite derive1E.
    apply: derivableP.
    apply: rk2_derivable_x.
    * exact: rk2_conditions.
    * exact: ht.
    * exact: hr.
  move/secant_from: deriv => secant.
  apply: secant.
  + exact: hy.
  + exact: hz.
pose dist := `|s - t| + `|z - y|.
have bt : `|f_t u z - f_t t y| <= L_partials * dist.
- apply: le_trans.
  + apply: proj1.
    apply: partials_lip.
    * exact: ht.
    * exact: hy.
    * exact: hu.
    * exact: hz.
  + apply: ler_wpM2l.
    * exact: L_partials_ge0.
    * by rewrite /dist lerD2r.
have bx : `|f_x t w - f_x t y| <= L_partials * dist.
- apply: le_trans.
  + apply: proj2.
    apply: partials_lip.
    * exact: ht.
    * exact: hy.
    * exact: ht.
    * exact: hw.
  + rewrite subrr normr0 add0r.
    apply: ler_wpM2l.
    * exact: L_partials_ge0.
    * apply: le_trans.
      -- exact: dw.
      -- by rewrite /dist lerDr //.
have decomp : f s z - (f t y + f_t t y * (s - t) + f_x t y * (z - y)) =
    (f_t u z - f_t t y) * (s - t) + (f_x t w - f_x t y) * (z - y).
- rewrite !mulrBl.
  rewrite -et -ex.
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

(* A speed bound controls displacement. Applying the Lipschitz bound for f
   to that displacement then controls the variation of the velocity. *)
Local Lemma velocity_L_ge0 : 0 <= velocity_L.
Proof.
apply: mulr_ge0.
- exact: L_f_ge0.
- by apply: addr_ge0.
Qed.

Local Lemma displacement_bound (s : R) : s \in ode_interval problem ->
  `|x s - x start| <= V * `|s - start|.
Proof.
move=> hs.
have dx : {in ode_interval problem, forall r : R, is_derive r 1 x (velocity r)}.
- apply: ode_solution_derivative.
  exact: solution.
have [c [hc _ slope]] : exists c : R,
    [ /\ c \in ode_interval problem, `|c - start| <= `|s - start| &
      x s - x start = velocity c * (s - start)].
- apply: secant_from.
  + exact: dx.
  + exact: start_in.
  + exact: hs.
rewrite slope.
apply: norm_product_bound.
- apply: speed_bound.
  exact: hc.
- exact: lexx.
Qed.

Local Lemma velocity_lipschitz (s : R) : s \in ode_interval problem ->
  `|velocity s - velocity start| <= velocity_L * `|s - start|.
Proof.
move=> hs.
move/solution_at: (start_in) => [tt xt _].
move/solution_at: (hs) => [ts xs _].
apply: le_trans.
- apply: f_lip.
  + exact: tt.
  + exact: xt.
  + exact: ts.
  + exact: xs.
- rewrite /velocity_L -mulrA.
  apply: ler_wpM2l.
  + exact: L_f_ge0.
  rewrite mulrDl mul1r lerD2l.
  apply: displacement_bound.
  exact: hs.
Qed.

(* Along the exact solution the Euler and velocity remainders are quadratic.
   The mean value theorem turns the latter into a cubic one-step remainder. *)
Local Lemma euler_remainder (s : R) : s \in ode_interval problem ->
  `|x s - x start - velocity start * (s - start)| <= velocity_L * `|s - start| ^+ 2.
Proof.
move=> hs.
pose g := (x - cst (velocity start) * (id - cst start))%R.
have dg (r : R) : r \in ode_interval problem -> is_derive r 1 g (velocity r - velocity start).
- move=> /solution_at [_ _ dx].
  rewrite /g.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by ring.
have [u [hu du slope]] : exists u : R,
    [ /\ u \in ode_interval problem, `|u - start| <= `|s - start| &
      g s - g start = (velocity u - velocity start) * (s - start)].
- move/secant_from: dg => secant.
  apply: secant.
  + exact: start_in.
  + exact: hs.
rewrite /g !fctE in slope.
rewrite subrr mulr0 subr0 in slope.
rewrite addrAC slope.
rewrite expr2 mulrA.
apply: norm_product_bound => //.
apply: le_trans.
- apply: velocity_lipschitz.
  exact: hu.
- apply: ler_wpM2l.
  + exact: velocity_L_ge0.
  + exact: du.
Qed.

Local Definition exact_constant : R :=
  L_partials * (1 + V) ^+ 2 + M_x * velocity_L.

Local Lemma exact_constant_ge0 : 0 <= exact_constant.
Proof.
apply: addr_ge0.
- apply: mulr_ge0.
  + exact: L_partials_ge0.
  + exact: sqr_ge0.
- apply: mulr_ge0.
  + exact: M_x_ge0.
  + exact: velocity_L_ge0.
Qed.

Local Lemma velocity_remainder (s : R) : s \in ode_interval problem ->
  `|velocity s - (velocity start + acceleration start * (s - start))| <=
    exact_constant * `|s - start| ^+ 2.
Proof.
move=> hs.
move/solution_at: (start_in) => [tt xt _].
move/solution_at: (hs) => [ts xs _].
pose dt := s - start.
pose dy := x s - x start.
pose linear := velocity start + f_t start (x start) * dt + f_x start (x start) * dy.
have field_bound : `|velocity s - linear| <= L_partials * (`|dt| + `|dy|) ^+ 2.
- by apply: f_linear_remainder.
have first : `|velocity s - linear| <= L_partials * (1 + V) ^+ 2 * `|dt| ^+ 2.
- rewrite -mulrA -exprMn.
  apply: le_trans.
  + exact: field_bound.
  + apply: ler_wpM2l.
    * exact: L_partials_ge0.
    apply: lerXn2r.
    * exact: ge0.
    * apply: mulr_ge0 => //.
      by apply: addr_ge0.
    * rewrite mulrDl mul1r lerD2l.
      apply: displacement_bound.
      exact: hs.
have second : `|f_x start (x start) * (dy - velocity start * dt)| <=
    M_x * (velocity_L * `|dt| ^+ 2).
- apply: norm_product_bound.
  + apply: fx_bound.
    exact: start_in.
  + apply: euler_remainder.
    exact: hs.
have decomp : velocity s - (velocity start + acceleration start * dt) =
    (velocity s - linear) + f_x start (x start) * (dy - velocity start * dt).
- rewrite /linear /acceleration.
  by ring.
rewrite -/dt decomp.
rewrite /exact_constant mulrDl -[M_x * _ * _]mulrA.
apply: norm_sum_bound.
- exact: first.
- exact: second.
Qed.

Local Lemma exact_remainder : 0 <= step ->
  `|x (start + step) - (x start + step * Phi step start)| <= exact_constant * step ^+ 3.
Proof.
move=> h0.
pose dt := (id - cst start : R -> R)%R.
pose g := (x - (cst (velocity start) * dt + cst (acceleration start / 2) * dt ^+ 2))%R.
have dg (r : R) : r \in ode_interval problem ->
    is_derive r 1 g (velocity r - (velocity start + acceleration start * (r - start))).
- move=> /solution_at [_ _ dx].
  rewrite /g /dt.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by field.
have [u [hu du slope]] : exists u : R, [ /\ u \in ode_interval problem,
    `|u - start| <= `|start + step - start| & g (start + step) - g start =
    (velocity u - (velocity start + acceleration start * (u - start))) * (start + step - start)].
- move/secant_from: dg => secant.
  apply: secant.
  + exact: start_in.
  + exact: end_in.
have step_size : start + step - start = step.
- by ring.
rewrite step_size in du slope.
rewrite [`|step|]ger0_norm // in du.
have rem : x (start + step) - (x start + step * Phi step start) = g (start + step) - g start.
- rewrite /g /dt /Phi !fctE.
  by field.
rewrite rem slope.
rewrite [step ^+ 3]exprSr mulrA.
apply: norm_product_bound.
- apply: le_trans.
  + by apply: velocity_remainder.
  + apply: ler_wpM2l.
    * exact: exact_constant_ge0.
    apply: lerXn2r => //.
    exact: normr_ge0.
- by rewrite ger0_norm.
Qed.

(* At stage two the linear Taylor remainder is quadratic in h. Weighting the
   stage by h * beta then gives a cubic remainder for the numerical step. *)
Local Definition stage_constant : R := L_partials * (`|p| + `|q| * V) ^+ 2.

Let stage_linear (h t : R) : R :=
  velocity t + f_t t (x t) * (p * h) + f_x t (x t) * (q * h * velocity t).

Local Lemma stage_remainder (t h : R) : t \in ode_interval problem -> `|velocity t| <= V -> 0 <= h ->
  K_2_in_domain h t (x t) ->
  `|K_2 coeffs problem h t (x t) - stage_linear h t| <= stage_constant * h ^+ 2.
Proof.
move=> ht speed h0 [hs hz].
move/solution_at: (ht) => [tt xt _].
pose s := t + p * h.
pose z := x t + q * h * velocity t.
have bound : `|f s z - (velocity t + f_t t (x t) * (s - t) + f_x t (x t) * (z - x t))| <=
    L_partials * (`|s - t| + `|z - x t|) ^+ 2.
- by apply: f_linear_remainder.
rewrite /s [t + _ - t]addrAC subrr add0r in bound.
rewrite /z [x t + _ - x t]addrAC subrr add0r in bound.
apply: le_trans.
- exact: bound.
- rewrite /stage_constant -[(L_partials * _) * _]mulrA -exprMn.
  apply: ler_wpM2l.
  + exact: L_partials_ge0.
  apply: lerXn2r.
  + exact: ge0.
  + apply: mulr_ge0 => //.
    apply: addr_ge0 => //.
    by apply: mulr_ge0.
  + rewrite !normrM [`|h|]ger0_norm //.
    rewrite mulrDl lerD2l mulrAC.
    apply: ler_wpM2r => //.
    by apply: ler_wpM2l.
Qed.

(* The order conditions identify the weighted linearized stages with Phi. *)
Local Lemma weighted_stage_linear (t h : R) :
  alpha * velocity t + beta * stage_linear h t = Phi h t.
Proof.
rewrite /stage_linear /Phi /acceleration.
rewrite (_ : alpha * velocity t + beta * (velocity t + f_t t (x t) * (p * h) +
    f_x t (x t) * (q * h * velocity t)) =
    (alpha + beta) * velocity t + h * ((beta * p) * f_t t (x t) +
    (beta * q) * (f_x t (x t) * velocity t))).
- by ring.
move/rk2_weights_sum: (rk2_conditions) => weights_sum.
move/rk2_order_t: (rk2_conditions) => order_t.
move/rk2_order_x: (rk2_conditions) => order_x.
rewrite weights_sum order_t order_x.
by field.
Qed.

Local Lemma numerical_remainder (t h : R) : t \in ode_interval problem -> `|velocity t| <= V -> 0 <= h ->
  K_2_in_domain h t (x t) ->
  `|rk2_step coeffs problem h t (x t) - (x t + h * Phi h t)| <= `|beta| * stage_constant * h ^+ 3.
Proof.
move=> ht speed h0 stage.
have difference : rk2_step coeffs problem h t (x t) - (x t + h * Phi h t) =
    (h * beta) * (K_2 coeffs problem h t (x t) - stage_linear h t).
- rewrite /rk2_step.
  rewrite -weighted_stage_linear.
  rewrite /velocity /K_1.
  by ring.
have factor : `|beta| * stage_constant * h ^+ 3 =
    (h * `|beta|) * (stage_constant * h ^+ 2).
- by ring.
rewrite difference.
rewrite !normrM [`|h|]ger0_norm //.
rewrite factor.
apply: ler_wpM2l.
- by apply: mulr_ge0.
- by apply: stage_remainder.
Qed.

Local Lemma rk2_local_error_for_solution : 0 < step -> K_2_in_domain step start (x start) ->
  `|x (start + step) - rk2_step coeffs problem step start (x start)| <=
    (exact_constant + `|beta| * stage_constant) * step ^+ 3.
Proof.
move=> step_pos stage.
have step_ge0 : 0 <= step.
- apply: ltW.
  exact: step_pos.
pose center := x start + step * Phi step start.
have triangle : `|x (start + step) - rk2_step coeffs problem step start (x start)| <=
    `|x (start + step) - center| + `|center - rk2_step coeffs problem step start (x start)|.
- exact: ler_distD.
apply: le_trans.
- exact: triangle.
- rewrite mulrDl.
  apply: lerD.
  + by apply: exact_remainder.
  + rewrite distrC.
    apply: numerical_remainder.
    * exact: start_in.
    * apply: speed_bound.
      exact: start_in.
    * exact: step_ge0.
    * exact: stage.
Qed.

End ExactSolution.

End OneStepEstimates.

(* The same constant bounds every admissible forward step on the ODE interval. *)
Lemma rk2_local_error :
  exists2 x : R -> R, ode_solution problem x &
    forall V M_x : R, 0 <= V -> 0 <= M_x ->
      (forall s : R, s \in ode_interval problem -> `|f s (x s)| <= V) ->
      (forall s : R, s \in ode_interval problem -> `|f_x s (x s)| <= M_x) ->
      exists2 C : R, 0 < C & forall t h : R,
        t \in ode_interval problem -> t + h \in ode_interval problem ->
        0 < h -> K_2_in_domain h t (x t) ->
        `|x (t + h) - rk2_step coeffs problem h t (x t)| <= C * h ^+ 3.
Proof.
have [x solution] : exists x : R -> R, ode_solution problem x.
- apply: ode_solution_exists.
exists x.
- exact: solution.
move=> V M_x V_ge0 M_x_ge0 speed_bound fx_bound.
move/rk2_f_lipschitz: (rk2_conditions) => [L_f L_f_ge0 f_lip].
case: partials_lipschitz => [L_partials L_partials_ge0 partials_lip].
pose C := exact_constant L_f L_partials V M_x + `|beta| * stage_constant L_partials V.
exists (Num.max 1 C).
- by rewrite lt_max ltr01.
move=> t h ht he h_pos stage.
have bound : `|x (t + h) - rk2_step coeffs problem h t (x t)| <= C * h ^+ 3.
- by apply: rk2_local_error_for_solution.
apply: le_trans.
- exact: bound.
- apply: ler_wpM2r.
  + by rewrite exprn_ge0 // ltW.
  + by rewrite -/C le_max lexx orbT.
Qed.

End OneStepError.
