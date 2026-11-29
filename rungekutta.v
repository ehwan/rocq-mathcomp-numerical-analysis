From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import classical_sets functions reals filter.
From mathcomp Require Import topology normedtype derive realfun sequences exp.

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

(* The n-th approximation at time n * h, starting with the ODE initial value. *)
Fixpoint rk2_iterate (h : R) (n : nat) : R :=
  match n with
  | 0%N => ode_x_0 problem
  | k.+1 => rk2_step h (k%:R * h) (rk2_iterate h k)
  end.

End RK2.

Section RK2Error.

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

Record rk2_local_error_conditions : Type := {
  (* The weights match the velocity term and both contributions to acceleration. *)
  rk2_weights_sum : alpha + beta = 1;
  rk2_order_t : beta * p = 1 / 2;
  rk2_order_x : beta * q = 1 / 2;

  (* The forward error bound is uniform on [0, T]. The ODE interval contains
     this segment because it contains both 0 and the final time T. *)
  rk2_final_time : R;
  rk2_final_time_ge0 : 0 <= rk2_final_time;
  rk2_final_time_in_interval : rk2_final_time \in ode_interval problem;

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

Local Abbreviation T := (rk2_final_time rk2_conditions).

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

Local Abbreviation approximation_interval := (`[0, T]%R : interval R).

Local Lemma approximation_interval_subset :
  {subset approximation_interval <= ode_interval problem}.
Proof.
move=> t ht.
apply: between_in_interval.
- exact: ode_zero_in_interval.
- exact: (rk2_final_time_in_interval rk2_conditions).
- by move: ht; rewrite in_itv.
Qed.

(* The solution is bounded on the compact approximation interval. Applying
   the Lipschitz estimates from the initial point gives bounds for the field. *)
Local Lemma solution_bounds (x : R -> R) : ode_solution problem x ->
  exists V M_x : R, [ /\ 0 <= V, 0 <= M_x,
    (forall s : R, s \in approximation_interval -> `|f s (x s)| <= V) &
    (forall s : R, s \in approximation_interval -> `|f_x s (x s)| <= M_x)].
Proof.
move=> solution.
have [B B_gt0 x_bound] : exists2 B : R, 0 < B &
    forall s : R, [set` approximation_interval] s -> `|x s| <= B.
- apply: bounded_ex_gt0.
  apply: continuous_compact_bounded.
  + exact: segment_compact.
  + apply: derivable_within_continuous.
    move=> s /approximation_interval_subset hs.
    have [dx _] : is_derive s 1 x (f s (x s)).
    * by apply: ode_solution_derivative.
    exact: dx.
have B_ge0 : 0 <= B.
- exact: ltW.
have T_ge0 : 0 <= T.
- exact: (rk2_final_time_ge0 rk2_conditions).
have initial_in : 0 \in ode_interval problem.
- exact: ode_zero_in_interval.
have field_bound (g : R -> R -> R) : lipschitz_on_f_domain g ->
    exists2 M : R, 0 <= M & forall s : R, s \in approximation_interval -> `|g s (x s)| <= M.
- move=> [L L_ge0 lip].
  exists (L * (T + (B + `|x 0|)) + `|g 0 (x 0)|).
  + by rewrite addr_ge0 // mulr_ge0 // !addr_ge0.
  move=> s hs.
  have s_in : s \in ode_interval problem.
  + by apply: approximation_interval_subset.
  have /andP [s_ge0 s_leT] : 0 <= s <= T.
  + by move: hs; rewrite in_itv.
  have distance : `|s - 0| + `|x s - x 0| <= T + (B + `|x 0|).
  + apply: lerD.
    * by rewrite subr0 ger0_norm.
    apply: le_trans.
    * exact: ler_normB.
    rewrite lerD2r.
    apply: x_bound.
    exact: hs.
  rewrite -[X in `|X| <= _](subrK (g 0 (x 0))).
  apply: norm_sum_bound.
  + apply: le_trans.
    * apply: lip.
      -- by apply: ode_interval_in_domain_t.
      -- by apply: ode_solution_in_domain.
      -- by apply: ode_interval_in_domain_t.
      -- by apply: ode_solution_in_domain.
    by apply: ler_wpM2l.
  + exact: lexx.
move/rk2_f_lipschitz/field_bound: (rk2_conditions) => [V V_ge0 speed_bound].
move/rk2_fx_lipschitz/field_bound: (rk2_conditions) => [M_x M_x_ge0 fx_bound].
by exists V, M_x.
Qed.

Local Notation "'t_' '(' h ',' n ')'" := (n%:R * h).
Local Notation "'y_' '(' h ',' n ')'" := (rk2_iterate coeffs problem h n).
Local Notation "'stages_in_domain' '(' x ',' h ',' n ')'" :=
  (forall k : nat, (k < n)%N ->
    [ /\ y_(h, k) \in f_domain_x,
      K_2_in_domain h t_(h, k) (x t_(h, k)) &
      K_2_in_domain h t_(h, k) y_(h, k)]).

Section SolutionError.

Context (x : R -> R) (solution : ode_solution problem x).
Context (V M_x : R) (V_ge0 : 0 <= V) (M_x_ge0 : 0 <= M_x).
Context (speed_bound : forall s : R, s \in approximation_interval -> `|f s (x s)| <= V).
Context (fx_bound : forall s : R, s \in approximation_interval -> `|f_x s (x s)| <= M_x).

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

Let velocity_L : R := L_f * (1 + V).
Let exact_constant : R := L_partials * (1 + V) ^+ 2 + M_x * velocity_L.
Let stage_constant : R := L_partials * (`|p| + `|q| * V) ^+ 2.
Let D : R := Num.max 1 (exact_constant + `|beta| * stage_constant).

Local Lemma local_error_constant_gt0 : 0 < D.
Proof. by rewrite /D lt_max ltr01. Qed.

Local Lemma local_error_constant_ge0 : 0 <= D.
Proof.
apply: ltW.
exact: local_error_constant_gt0.
Qed.

Section OneStepEstimates.

Context (start step : R).
Context (start_in : start \in approximation_interval).
Context (end_in : start + step \in approximation_interval).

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

Local Lemma solution_at (s : R) : s \in approximation_interval ->
  [ /\ s \in f_domain_t, x s \in f_domain_x & is_derive s 1 x (velocity s)].
Proof.
move=> /approximation_interval_subset hs.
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

(* A speed bound controls displacement. Applying the Lipschitz bound for f
   to that displacement then controls the variation of the velocity. *)
Local Lemma velocity_L_ge0 : 0 <= velocity_L.
Proof.
apply: mulr_ge0.
- exact: L_f_ge0.
- by apply: addr_ge0.
Qed.

Local Lemma displacement_bound (s : R) : s \in approximation_interval ->
  `|x s - x start| <= V * `|s - start|.
Proof.
move=> hs.
have dx : {in approximation_interval, forall r : R, is_derive r 1 x (velocity r)}.
- by move=> r /solution_at [_ _].
have [c [hc _ slope]] : exists c : R,
    [ /\ c \in approximation_interval, `|c - start| <= `|s - start| &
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

Local Lemma velocity_lipschitz (s : R) : s \in approximation_interval ->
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
Local Lemma euler_remainder (s : R) : s \in approximation_interval ->
  `|x s - x start - velocity start * (s - start)| <= velocity_L * `|s - start| ^+ 2.
Proof.
move=> hs.
pose g := (x - cst (velocity start) * (id - cst start))%R.
have dg (r : R) : r \in approximation_interval -> is_derive r 1 g (velocity r - velocity start).
- move=> /solution_at [_ _ dx].
  rewrite /g.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by ring.
have [u [hu du slope]] : exists u : R,
    [ /\ u \in approximation_interval, `|u - start| <= `|s - start| &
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

Local Lemma velocity_remainder (s : R) : s \in approximation_interval ->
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
have dg (r : R) : r \in approximation_interval ->
    is_derive r 1 g (velocity r - (velocity start + acceleration start * (r - start))).
- move=> /solution_at [_ _ dx].
  rewrite /g /dt.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by field.
have [u [hu du slope]] : exists u : R, [ /\ u \in approximation_interval,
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
    apply: lerXn2r.
    * exact: normr_ge0.
    * exact: h0.
    * exact: du.
- by rewrite ger0_norm.
Qed.

(* At stage two the linear Taylor remainder is quadratic in h. Weighting the
   stage by h * beta then gives a cubic remainder for the numerical step. *)
Let stage_linear (h t : R) : R :=
  velocity t + f_t t (x t) * (p * h) + f_x t (x t) * (q * h * velocity t).

Local Lemma stage_remainder (t h : R) :
  t \in approximation_interval -> `|velocity t| <= V -> 0 <= h ->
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

Local Lemma numerical_remainder (t h : R) :
  t \in approximation_interval -> `|velocity t| <= V -> 0 <= h ->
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

(* D is uniform in the start time and step size. *)
Local Lemma rk2_local_error : 0 < step -> K_2_in_domain step start (x start) ->
  `|x (start + step) - rk2_step coeffs problem step start (x start)| <= D * step ^+ 3.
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
have bound : `|x (start + step) - center| + `|center - rk2_step coeffs problem step start (x start)| <=
    (exact_constant + `|beta| * stage_constant) * step ^+ 3.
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
apply: le_trans.
- exact: bound.
apply: ler_wpM2r.
- by rewrite exprn_ge0.
- by rewrite /D le_max lexx orbT.
Qed.

End OneStepEstimates.

Section GlobalError.

Let stage_amplification : R := 1 + `|q| * T * L_f.
Local Definition stability_constant : R :=
  `|alpha| * L_f + `|beta| * (L_f * stage_amplification).

Local Lemma stability_constant_ge0 : 0 <= stability_constant.
Proof.
rewrite /stability_constant /stage_amplification.
apply: addr_ge0.
- by apply: mulr_ge0.
- apply: mulr_ge0 => //.
  apply: mulr_ge0 => //.
  apply: addr_ge0 => //.
  apply: mulr_ge0 => //.
  apply: mulr_ge0.
  + exact: normr_ge0.
  + exact: (rk2_final_time_ge0 rk2_conditions).
Qed.

(* Both starting states and both second-stage points must lie in the rectangle. *)
Local Lemma rk2_step_stable (h t y z : R) :
  0 <= h -> h <= T -> t \in f_domain_t ->
  y \in f_domain_x -> z \in f_domain_x ->
  K_2_in_domain h t y -> K_2_in_domain h t z ->
  `|rk2_step coeffs problem h t y - rk2_step coeffs problem h t z| <=
    (1 + h * stability_constant) * `|y - z|.
Proof.
move=> h0 hT ht hy hz [hs hy2] [_ hz2].
have same_time (s u v : R) : s \in f_domain_t -> u \in f_domain_x -> v \in f_domain_x ->
    `|f s u - f s v| <= L_f * `|u - v|.
- move=> hs' hu hv.
  have bound : `|f s u - f s v| <= L_f * (`|s - s| + `|u - v|).
  + by apply: f_lip.
  by rewrite subrr normr0 add0r in bound.
have first_stage : `|K_1 problem t y - K_1 problem t z| <= L_f * `|y - z|.
- by apply: same_time.
pose shift (u : R) := u + q * h * K_1 problem t u.
have shift_difference : shift y - shift z =
    (y - z) + (q * h) * (K_1 problem t y - K_1 problem t z).
- rewrite /shift.
  by ring.
have shift_bound : `|shift y - shift z| <= stage_amplification * `|y - z|.
- rewrite shift_difference /stage_amplification mulrDl mul1r.
  rewrite -[X in _ <= _ + X]mulrA.
  apply: norm_sum_bound.
  + exact: lexx.
  + apply: norm_product_bound.
    * rewrite normrM [`|h|]ger0_norm //.
      by apply: ler_wpM2l.
    * exact: first_stage.
have second_stage : `|K_2 coeffs problem h t y - K_2 coeffs problem h t z| <=
    L_f * stage_amplification * `|y - z|.
- change (`|f (t + p * h) (shift y) - f (t + p * h) (shift z)| <=
    L_f * stage_amplification * `|y - z|).
  rewrite -[X in _ <= X]mulrA.
  apply: le_trans.
  + apply: same_time.
    * exact: hs.
    * exact: hy2.
    * exact: hz2.
  + by apply: ler_wpM2l.
have difference : rk2_step coeffs problem h t y - rk2_step coeffs problem h t z =
    (y - z) + h * (alpha * (K_1 problem t y - K_1 problem t z) +
    beta * (K_2 coeffs problem h t y - K_2 coeffs problem h t z)).
- rewrite /rk2_step.
  by ring.
have step_factor : (1 + h * stability_constant) * `|y - z| =
    `|y - z| + h * (`|alpha| * (L_f * `|y - z|) +
    `|beta| * (L_f * stage_amplification * `|y - z|)).
- rewrite /stability_constant.
  by ring.
rewrite difference step_factor.
apply: norm_sum_bound.
- exact: lexx.
- apply: norm_product_bound.
  + by rewrite ger0_norm.
  apply: norm_sum_bound.
  + apply: norm_product_bound.
    * exact: lexx.
    * exact: first_stage.
  + apply: norm_product_bound.
    * exact: lexx.
    * exact: second_stage.
Qed.

Local Notation L := stability_constant.

(* The extra unit in the exponent absorbs the new cubic defect at each step. *)
Local Definition global_error_bound (h t : R) : R := D * h ^+ 2 * expR ((L + 1) * t).

Local Lemma rk2_global_error_step (h t y : R) :
  0 < h -> t \in approximation_interval -> t + h \in approximation_interval ->
  y \in f_domain_x -> K_2_in_domain h t (x t) -> K_2_in_domain h t y ->
  `|y - x t| <= global_error_bound h t ->
  `|rk2_step coeffs problem h t y - x (t + h)| <= global_error_bound h (t + h).
Proof.
move=> h_pos ht he hy exact_stage numerical_stage ih.
have /andP [t0 _] : 0 <= t <= T.
- by move: ht; rewrite in_itv.
have /andP [_ endT] : 0 <= t + h <= T.
- by move: he; rewrite in_itv.
have h0 : 0 <= h.
- exact: ltW.
have hT : h <= T.
- by lra.
have L0 : 0 <= L.
- exact: stability_constant_ge0.
have amplification_ge0 : 0 <= 1 + h * L.
- by nra.
have stable : `|rk2_step coeffs problem h t y - rk2_step coeffs problem h t (x t)| <=
    (1 + h * L) * `|y - x t|.
- apply: rk2_step_stable => //.
  + apply: ode_interval_in_domain_t.
    by apply: approximation_interval_subset.
  + apply: ode_solution_in_domain => //.
    by apply: approximation_interval_subset.
have defect : `|rk2_step coeffs problem h t (x t) - x (t + h)| <= D * h ^+ 3.
- rewrite distrC.
  by apply: rk2_local_error.
have triangle : `|rk2_step coeffs problem h t y - x (t + h)| <=
    `|rk2_step coeffs problem h t y - rk2_step coeffs problem h t (x t)| +
    `|rk2_step coeffs problem h t (x t) - x (t + h)|.
- exact: ler_distD.
have propagated : `|rk2_step coeffs problem h t y - x (t + h)| <=
    (1 + h * L) * global_error_bound h t + D * h ^+ 3.
- apply: le_trans.
  + exact: triangle.
  apply: lerD.
  + apply: le_trans.
    * exact: stable.
    * by apply: ler_wpM2l.
  + exact: defect.
have exp_ge1 : 1 <= expR ((L + 1) * t).
- rewrite -[X in X <= _]expR0 ler_expR.
  apply: mulr_ge0 => //.
  by apply: addr_ge0.
have scaled_ge0 : 0 <= D * h ^+ 2.
- by rewrite mulr_ge0 ?local_error_constant_ge0 ?sqr_ge0.
have scaled_exp : D * h ^+ 2 <= global_error_bound h t.
- rewrite /global_error_bound -[X in X <= _]mulr1.
  by apply: ler_wpM2l.
have defect_bound : D * h ^+ 3 <= h * global_error_bound h t.
- rewrite (_ : D * h ^+ 3 = h * (D * h ^+ 2)).
  + by ring.
  by apply: ler_wpM2l.
apply: le_trans.
- exact: propagated.
have added_defect : (1 + h * L) * global_error_bound h t + D * h ^+ 3 <=
    (1 + h * L) * global_error_bound h t + h * global_error_bound h t.
- by rewrite lerD2l.
apply: le_trans.
- exact: added_defect.
rewrite -mulrDl (_ : 1 + h * L + h = 1 + (L + 1) * h).
- by ring.
rewrite /global_error_bound mulrDr expRD.
rewrite [X in X <= _]mulrC -mulrA.
apply: ler_wpM2l.
- exact: scaled_ge0.
apply: ler_wpM2l.
- exact: expR_ge0.
exact: expR_ge1Dx.
Qed.

Local Lemma rk2_global_error_bound :
  exists2 C : R, 0 < C & forall (h : R) (n : nat),
    0 < h -> t_(h, n) <= T ->
    stages_in_domain(x, h, n) ->
    `|y_(h, n) - x t_(h, n)| <= C * h ^+ 2.
Proof.
pose rate := L + 1.
have rate0 : 0 <= rate.
- rewrite /rate.
  apply: addr_ge0.
  + by apply: stability_constant_ge0.
  + exact: ler01.
exists (D * expR (rate * T)).
- by rewrite mulr_gt0 ?local_error_constant_gt0 ?expR_gt0.
move=> h n h_pos lastT stages.
have h0 : 0 <= h.
- exact: ltW.
have grid_in_approximation_interval (k : nat) :
    t_(h, k) <= T -> t_(h, k) \in approximation_interval.
- move=> kT.
  by rewrite in_itv /= kT andbT mulr_ge0.
have accumulated : `|y_(h, n) - x t_(h, n)| <= D * h ^+ 2 * expR (rate * t_(h, n)).
- elim: n lastT stages => [|n IH] endT admissible.
  + rewrite /= mul0r.
    rewrite (ode_solution_initial solution) subrr normr0.
    by rewrite !mulr_ge0 ?local_error_constant_ge0 ?expR_ge0 ?sqr_ge0.
  + have gridS : t_(h, n.+1) = t_(h, n) + h.
    * by rewrite -natr1 mulrDl mul1r.
    have previous_le : t_(h, n) <= t_(h, n.+1).
    * by rewrite gridS lerDl.
    have previousT : t_(h, n) <= T.
    * apply: le_trans.
      -- exact: previous_le.
      -- exact: endT.
    have previous_stages : stages_in_domain(x, h, n).
    * move=> k kn.
      apply: admissible.
      by rewrite ltnS ltnW.
    have [hy exact_stage numerical_stage] :
        [ /\ y_(h, n) \in f_domain_x,
          K_2_in_domain h t_(h, n) (x t_(h, n)) &
          K_2_in_domain h t_(h, n) y_(h, n)].
    * apply: admissible.
      exact: ltnSn.
    change (`|rk2_step coeffs problem h t_(h, n) y_(h, n) - x t_(h, n.+1)| <=
      D * h ^+ 2 * expR (rate * t_(h, n.+1))).
    rewrite gridS.
    apply: rk2_global_error_step => //.
    * by apply: grid_in_approximation_interval.
    * rewrite -gridS.
      by apply: grid_in_approximation_interval.
    * by apply: IH.
apply: le_trans.
- exact: accumulated.
rewrite [D * _ * _ in X in _ <= X]mulrAC.
apply: ler_wpM2l.
- by rewrite mulr_ge0 ?local_error_constant_ge0 ?sqr_ge0.
rewrite ler_expR.
by apply: ler_wpM2l.
Qed.

End GlobalError.

End SolutionError.

(* One constant works for every admissible grid ending by the prescribed final time. *)
Lemma rk2_global_error :
  exists2 x : R -> R, ode_solution problem x &
    exists2 C : R, 0 < C & forall (h : R) (n : nat),
      0 < h -> t_(h, n) <= T ->
      stages_in_domain(x, h, n) ->
      `|y_(h, n) - x t_(h, n)| <= C * h ^+ 2.
Proof.
have [x solution] : exists x : R -> R, ode_solution problem x.
- apply: ode_solution_exists.
exists x => //.
move/solution_bounds: (solution) => [V [M_x [V_ge0 M_x_ge0 speed_bound fx_bound]]].
move/rk2_f_lipschitz: (rk2_conditions) => [L_f L_f_ge0 f_lip].
case: partials_lipschitz => [L_partials L_partials_ge0 partials_lip].
apply: rk2_global_error_bound.
- exact: solution.
- exact: V_ge0.
- exact: M_x_ge0.
- exact: speed_bound.
- exact: fx_bound.
- exact: L_f_ge0.
- exact: L_partials_ge0.
- exact: f_lip.
- exact: partials_lip.
Qed.

End RK2Error.
