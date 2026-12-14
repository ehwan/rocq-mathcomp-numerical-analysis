(* Two-stage Runge-Kutta method:
   1. RK2              -- one step and its iteration
   2. OneStepEstimates -- Taylor bounds for the field, solution and stages
   3. GlobalError      -- stability and accumulation of local errors *)

From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import classical_sets functions reals filter.
From mathcomp Require Import topology normedtype derive realfun sequences exp.

Require Export ode.
Require Import norm_bounds taylor_poly taylor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

From mathcomp Require Import ring_tactic field_tactic arithmetic_tactic.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(* One explicit two-stage step from (t, x) to time t + h. *)
Record rk2_coefficients (R : realType) := {
  rk2_alpha : R;
  rk2_beta : R;
  rk2_p : R;
  rk2_q : R;

  (* The weights match the first derivative and both terms in the second derivative. *)
  rk2_weights_sum : rk2_alpha + rk2_beta = 1;
  rk2_order_t : rk2_beta * rk2_p = 1 / 2;
  rk2_order_x : rk2_beta * rk2_q = 1 / 2
}.

Section RK2.

Context (R : realType) (coeffs : rk2_coefficients R) (problem : ode R).

Local Definition K_1 (t x : R) : R := ode_f problem t x.

Local Definition K_2 (h t x : R) : R :=
  ode_f problem (t + rk2_p coeffs * h) (x + rk2_q coeffs * h * K_1 t x).

Definition rk2_step (h t x : R) : R :=
  x + h * (rk2_alpha coeffs * K_1 t x + rk2_beta coeffs * K_2 h t x).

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
Local Abbreviation f_t := (fun t x : R => (fun s => f s x)^`() t).
Local Abbreviation f_x := (fun t x : R => (f t)^`() x).

(* Admissibility of the shifted point where the second stage evaluates f. *)
Definition K_2_in_domain (h t x : R) : Prop :=
  t + p * h \in f_domain_t /\ x + q * h * K_1 problem t x \in f_domain_x.

(* Distances in the time-state rectangle use the sum of coordinate distances. *)
Definition lipschitz_on_f_domain (g : R -> R -> R) : Prop :=
  exists2 L : R, 0 <= L & forall t x1 s x2 : R,
    t \in f_domain_t -> x1 \in f_domain_x -> s \in f_domain_t -> x2 \in f_domain_x ->
    `|g s x2 - g t x1| <= L * (`|s - t| + `|x2 - x1|).

Record rk2_error_condition : Type := {
  (* The forward error bound is uniform on [0, T]. The ODE interval contains
     this segment because it contains both 0 and T. *)
  rk2_max_time : R;
  rk2_max_time_ge0 : 0 <= rk2_max_time;
  rk2_max_time_in_interval : rk2_max_time \in ode_interval problem;

  (* Regularity of the ODE field on the time-state rectangle. *)
  rk2_f_lipschitz : lipschitz_on_f_domain f;
  rk2_derivable_t : forall t x : R, t \in f_domain_t -> x \in f_domain_x ->
    derivable (fun s => f s x) t 1;
  rk2_derivable_x : forall t x : R, t \in f_domain_t -> x \in f_domain_x ->
    derivable (f t) x 1;
  rk2_ft_lipschitz : lipschitz_on_f_domain f_t;
  rk2_fx_lipschitz : lipschitz_on_f_domain f_x
}.

Context (rk2_conditions : rk2_error_condition).

Local Abbreviation T := (rk2_max_time rk2_conditions).

(* For d = |s - t| + |x2 - x1|, both partial derivatives have the same
   Lipschitz constant on the rectangle.
   f_t(s, x2) = f_t(t, x1) + O(d) and f_x(s, x2) = f_x(t, x1) + O(d). *)
Local Lemma partials_lipschitz :
  exists2 L : R, 0 <= L & forall t x1 s x2 : R,
    t \in f_domain_t -> x1 \in f_domain_x -> s \in f_domain_t -> x2 \in f_domain_x ->
    `|f_t s x2 - f_t t x1| <= L * (`|s - t| + `|x2 - x1|) /\
    `|f_x s x2 - f_x t x1| <= L * (`|s - t| + `|x2 - x1|).
Proof.
move/rk2_ft_lipschitz: (rk2_conditions) => [L_t L_t_ge0 ft_lip].
move/rk2_fx_lipschitz: (rk2_conditions) => [L_x L_x_ge0 fx_lip].
exists (Num.max L_t L_x).
- by rewrite le_max L_t_ge0.
move=> t x1 s x2 ht hx1 hs hx2.
split.
- apply: le_trans.
  + apply: ft_lip.
    * exact: ht.
    * exact: hx1.
    * exact: hs.
    * exact: hx2.
  + apply: ler_wpM2r => //.
    by rewrite le_max lexx.
- apply: le_trans.
  + apply: fx_lip.
    * exact: ht.
    * exact: hx1.
    * exact: hs.
    * exact: hx2.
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
- exact: (rk2_max_time_in_interval rk2_conditions).
- by move: ht; rewrite in_itv.
Qed.

(* The Lipschitz estimates from the initial point give
   x'(s) = O(1) and f_x(s, x(s)) = O(1) uniformly on [0, T]. *)
Local Lemma solution_bounds (x : R -> R) : ode_solution problem x ->
  exists M_x' M_fx : R, [ /\ 0 <= M_x', 0 <= M_fx,
    (forall s : R, s \in approximation_interval -> `|f s (x s)| <= M_x') &
    (forall s : R, s \in approximation_interval -> `|f_x s (x s)| <= M_fx)].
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
- exact: (rk2_max_time_ge0 rk2_conditions).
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
move/rk2_f_lipschitz/field_bound: (rk2_conditions) => [M_x' M_x'_ge0 speed_bound].
move/rk2_fx_lipschitz/field_bound: (rk2_conditions) => [M_fx M_fx_ge0 fx_bound].
by exists M_x', M_fx.
Qed.

Definition stages_in_domain (x : R -> R) (h : R) (n : nat) : Prop :=
  forall k : nat, (k < n)%N ->
    [ /\ rk2_iterate coeffs problem h k \in f_domain_x,
      K_2_in_domain h (k%:R * h) (x (k%:R * h)) &
      K_2_in_domain h (k%:R * h) (rk2_iterate coeffs problem h k)].

Section SolutionError.

Context (x : R -> R) (solution : ode_solution problem x).
Context (M_x' M_fx : R) (M_x'_ge0 : 0 <= M_x') (M_fx_ge0 : 0 <= M_fx).
Context (speed_bound : forall s : R, s \in approximation_interval -> `|f s (x s)| <= M_x').
Context (fx_bound : forall s : R, s \in approximation_interval -> `|f_x s (x s)| <= M_fx).

Context (L_f L_partials : R) (L_f_ge0 : 0 <= L_f) (L_partials_ge0 : 0 <= L_partials).
Context (f_lip :
  forall t x1 s x2 : R,
    t \in f_domain_t -> x1 \in f_domain_x -> s \in f_domain_t -> x2 \in f_domain_x ->
    `|f s x2 - f t x1| <= L_f * (`|s - t| + `|x2 - x1|)).
Context (partials_lip :
  forall t x1 s x2 : R,
    t \in f_domain_t -> x1 \in f_domain_x -> s \in f_domain_t -> x2 \in f_domain_x ->
    `|f_t s x2 - f_t t x1| <= L_partials * (`|s - t| + `|x2 - x1|) /\
    `|f_x s x2 - f_x t x1| <= L_partials * (`|s - t| + `|x2 - x1|)).

Let L_x' : R := L_f * (1 + M_x').
Let C_exact : R := L_partials * (1 + M_x') ^+ 2 + M_fx * L_x'.
Let C_K2 : R := L_partials * (`|p| + `|q| * M_x') ^+ 2.
Let D : R := Num.max 1 (C_exact + `|beta| * C_K2).

(* D >= 1 gives a positive coefficient for the global O(h^2) error bound. *)
Local Lemma D_gt0 : 0 < D.
Proof. by rewrite /D lt_max ltr01. Qed.

(* The coefficient D is nonnegative, so D * h^2 is nonnegative. *)
Local Lemma D_ge0 : 0 <= D.
Proof.
apply: ltW.
exact: D_gt0.
Qed.

Section OneStepEstimates.

(* Use L / 2 <= L to keep the same coefficient in all first-order bounds. *)
Local Lemma linear_remainder (g dg : R -> R) (I : interval R) (L a b : R) :
  a \in I -> b \in I -> 0 <= L ->
  {in I, forall y : R, is_derive y 1 g (dg y)} ->
  {in I, forall y : R, `|dg y - dg a| <= L * `|y - a|} ->
  `|g b - (g a + dg a * (b - a))| <= L * `|b - a| ^+ 2.
Proof.
move=> a_in b_in L_ge0 dg_in dg_bound.
have dg_eq (y : R) : y \in I -> g^`(1) y = dg y.
- move=> /dg_in [dy val].
  by rewrite derive1nS derive1E.

(* Apply the interval theorem at n = 1. *)
have bound : `|g b - taylor_sum g 1 a b| <= L / 2`!%:R * `|b - a| ^+ 2.
- apply: (taylor_expansion_bound a_in).
  + move=> d.
    case: d => // d_lt y /dg_in [dy val].
    exact: dy.
  + move=> y y_in.
    rewrite !dg_eq //.
    exact: (dg_bound y y_in).
  + exact: b_in.

have linear : taylor_sum g 1 a b = g a + dg a * (b - a).
- have shift : b = a + (b - a).
  + by ring.
  by rewrite [in LHS]shift taylor_linear dg_eq.
rewrite linear (_ : 2`! = 2%N) // in bound.
apply: (le_trans bound).
apply: ler_wpM2r.
- exact: sqr_ge0.
rewrite ler_pdivrMr //.
by lra.
Qed.

Arguments linear_remainder g dg I [L a b].

Let x' (t : R) : R := f t (x t).

Local Lemma solution_at (s : R) : s \in approximation_interval ->
  [ /\ s \in f_domain_t, x s \in f_domain_x & is_derive s 1 x (x' s)].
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
   polynomial for x at the starting time. *)
Let x'' (t : R) : R := f_t t (x t) + f_x t (x t) * x' t.
Let Phi (h t : R) : R := x' t + h / 2 * x'' t.

(* f(s, x2) = f(t, x1) + f_t(t, x1) * (s - t) + f_x(t, x1) * (x2 - x1)
              + O((|s - t| + |x2 - x1|)^2). *)
Local Lemma f_taylor_1 (t x1 s x2 : R) :
  t \in f_domain_t -> x1 \in f_domain_x -> s \in f_domain_t -> x2 \in f_domain_x ->
  `|f s x2 - (f t x1 + f_t t x1 * (s - t) + f_x t x1 * (x2 - x1))| <=
    L_partials * (`|s - t| + `|x2 - x1|) ^+ 2.
Proof.
move=> ht hx1 hs hx2.
(* Expand first in time at x2, then in state at t. *)
have time_rem : `|f s x2 - (f t x2 + f_t t x2 * (s - t))| <= L_partials * `|s - t| ^+ 2.
- apply: (linear_remainder (fun u => f u x2) (fun u => f_t u x2) f_domain_t).
  + exact: ht.
  + exact: hs.
  + exact: L_partials_ge0.
  + move=> u u_in.
    rewrite derive1E.
    apply: derivableP.
    by apply: rk2_derivable_t.
  + move=> u u_in.
    have [bound rest] := partials_lip ht hx2 u_in hx2.
    by rewrite subrr normr0 addr0 in bound.
have state_rem : `|f t x2 - (f t x1 + f_x t x1 * (x2 - x1))| <= L_partials * `|x2 - x1| ^+ 2.
- apply: (linear_remainder (f t) (f_x t) f_domain_x).
  + exact: hx1.
  + exact: hx2.
  + exact: L_partials_ge0.
  + move=> u u_in.
    rewrite derive1E.
    apply: derivableP.
    by apply: rk2_derivable_x.
  + move=> u u_in.
    have [rest bound] := partials_lip ht hx1 ht u_in.
    by rewrite subrr normr0 add0r in bound.

(* Moving the time derivative back to x1 costs at most L |dx| |dt|. *)
have cross : `|(f_t t x2 - f_t t x1) * (s - t)| <= L_partials * `|x2 - x1| * `|s - t|.
- rewrite normrM.
  apply: ler_wpM2r.
  + exact: normr_ge0.
  have [bound rest] := partials_lip ht hx1 ht hx2.
  by rewrite subrr normr0 add0r in bound.

rewrite (_ : f s x2 - (f t x1 + f_t t x1 * (s - t) + f_x t x1 * (x2 - x1)) =
    (f s x2 - (f t x2 + f_t t x2 * (s - t))) +
    (f t x2 - (f t x1 + f_x t x1 * (x2 - x1))) +
    (f_t t x2 - f_t t x1) * (s - t)).
- by ring.
apply: le_trans.
- apply: norm_sum_bound.
  + exact: (norm_sum_bound time_rem state_rem).
  + exact: cross.
have cross_ge0 : 0 <= L_partials * `|x2 - x1| * `|s - t|.
- by rewrite !mulr_ge0.
by nra.
Qed.

(* The Lipschitz coefficient for x', L_f * (1 + M_x'), is nonnegative. *)
Local Lemma L_x'_ge0 : 0 <= L_x'.
Proof.
apply: mulr_ge0.
- exact: L_f_ge0.
- by apply: addr_ge0.
Qed.

Context (t h : R).
Context (t_in : t \in approximation_interval).
Context (end_in : t + h \in approximation_interval).

(* Compare g with the line of slope M using monotonicity of M * id - g. *)
Local Lemma growth_bound (g dg : R -> R) (M a b : R) :
  {in approximation_interval, forall y : R, is_derive y 1 g (dg y)} ->
  {in approximation_interval, forall y : R, dg y <= M} ->
  a \in approximation_interval -> b \in approximation_interval -> a <= b ->
  g b - g a <= M * (b - a).
Proof.
move=> deriv upper a_in b_in ab.
pose G := (cst M * id - g)%R.
have dG (y : R) : y \in approximation_interval -> is_derive y 1 G (M - dg y).
- move=> /deriv dy.
  rewrite /G.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by ring.
have mono : {in approximation_interval &, {homo G : u v / u <= v}}.
- apply: ger0_derive1_le_cc.
  + move=> y /subset_itv_oo_cc /dG [dy val].
    exact: dy.
  + move=> y /subset_itv_oo_cc y_in.
    have [dy val] := dG y y_in.
    rewrite derive1E val subr_ge0.
    exact: (upper y y_in).
  + apply: derivable_within_continuous.
    by move=> y /dG [dy val].
have cmp := mono a b a_in b_in ab.
rewrite /G !fctE in cmp.
by nra.
Qed.

Arguments growth_bound g dg [M a b].

(* Apply the speed bound to both x and -x in increasing time order. *)
Local Lemma x_lipschitz (s : R) : s \in approximation_interval ->
  `|x s - x t| <= M_x' * `|s - t|.
Proof.
move=> hs.
have ordered (a b : R) : a \in approximation_interval -> b \in approximation_interval ->
    a <= b -> `|x b - x a| <= M_x' * (b - a).
- move=> a_in b_in ab.
  rewrite ler_norml.
  apply/andP.
  split.
  + rewrite -lerN2 opprK opprB.
    rewrite (_ : x a - x b = (- x)%R b - (- x)%R a).
    * rewrite !fctE.
      by ring.
    apply: (growth_bound (- x)%R (- x')%R) => //.
    * move=> y /solution_at [ty xy dy].
      by apply: is_deriveN.
    * move=> y y_in.
      move: (speed_bound y_in).
      rewrite ler_norml opprfctE lerNl.
      by move=> /andP [].
  + apply: (growth_bound x x') => //.
    * by move=> y /solution_at [ty xy].
    * move=> y y_in.
      move: (speed_bound y_in).
      rewrite ler_norml.
      by move=> /andP [].
case: (lerP t s) => ts.
- by apply: ordered.
rewrite distrC.
apply: ordered => //.
exact: ltW.
Qed.

(* x'(s) = x'(t) + O(|s - t|) by applying the Lipschitz bound for f
   to the change in both time and solution. *)
Local Lemma x'_lipschitz (s : R) : s \in approximation_interval ->
  `|x' s - x' t| <= L_x' * `|s - t|.
Proof.
move=> hs.
move/solution_at: (t_in) => [tt xt _].
move/solution_at: (hs) => [ts xs _].
apply: le_trans.
- apply: f_lip.
  + exact: tt.
  + exact: xt.
  + exact: ts.
  + exact: xs.
- rewrite /L_x' -mulrA.
  apply: ler_wpM2l.
  + exact: L_f_ge0.
  rewrite mulrDl mul1r lerD2l.
  apply: x_lipschitz.
  exact: hs.
Qed.

(* x(s) = x(t) + x'(t) * (s - t) + O(|s - t|^2). *)
Local Lemma x_taylor_1 (s : R) : s \in approximation_interval ->
  `|x s - x t - x' t * (s - t)| <= L_x' * `|s - t| ^+ 2.
Proof.
move=> hs.
rewrite -addrA -opprD.
apply: (linear_remainder x x' approximation_interval).
- exact: t_in.
- exact: hs.
- exact: L_x'_ge0.
- by move=> y /solution_at [ty xy].
- exact: x'_lipschitz.
Qed.

(* C_exact is a nonnegative error coefficient for both x' and x. *)
Local Lemma C_exact_ge0 : 0 <= C_exact.
Proof.
apply: addr_ge0.
- apply: mulr_ge0.
  + exact: L_partials_ge0.
  + exact: sqr_ge0.
- apply: mulr_ge0.
  + exact: M_fx_ge0.
  + exact: L_x'_ge0.
Qed.

(* x'(s) = x'(t) + x''(t) * (s - t) + O(|s - t|^2). *)
Local Lemma x'_taylor_1 (s : R) : s \in approximation_interval ->
  `|x' s - (x' t + x'' t * (s - t))| <= C_exact * `|s - t| ^+ 2.
Proof.
move=> hs.
move/solution_at: (t_in) => [tt xt _].
move/solution_at: (hs) => [ts xs _].
pose dt := s - t.
pose dx := x s - x t.
pose linear := x' t + f_t t (x t) * dt + f_x t (x t) * dx.
have field_bound : `|x' s - linear| <= L_partials * (`|dt| + `|dx|) ^+ 2.
- by apply: f_taylor_1.
have first : `|x' s - linear| <= L_partials * (1 + M_x') ^+ 2 * `|dt| ^+ 2.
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
      apply: x_lipschitz.
      exact: hs.
have second : `|f_x t (x t) * (dx - x' t * dt)| <=
    M_fx * (L_x' * `|dt| ^+ 2).
- apply: norm_product_bound.
  + apply: fx_bound.
    exact: t_in.
  + apply: x_taylor_1.
    exact: hs.
have decomp : x' s - (x' t + x'' t * dt) =
    (x' s - linear) + f_x t (x t) * (dx - x' t * dt).
- rewrite /linear /x''.
  by ring.
rewrite -/dt decomp.
rewrite /C_exact mulrDl -[M_fx * _ * _]mulrA.
apply: norm_sum_bound.
- exact: first.
- exact: second.
Qed.

(* x(t + h) = x(t) + h * Phi(h, t) + O(h^3), where
   x(t) + h * Phi(h, t) = x(t) + h * x'(t) + (h^2 / 2) * x''(t). *)
Local Lemma x_taylor_2 : 0 <= h ->
  `|x (t + h) - (x t + h * Phi h t)| <= C_exact * h ^+ 3.
Proof.
move=> h0.

(* Subtract the quadratic term so the derivative varies by at most C h |r - t|. *)
pose dt := (id - cst t : R -> R)%R.
pose g := (x - cst (x'' t / 2) * dt ^+ 2)%R.
pose dg := fun r => x' r - x'' t * (r - t).
have inside : {subset `[t, t + h]%R <= approximation_interval}.
- move=> r r_in.
  apply: between_in_interval.
  + exact: t_in.
  + exact: end_in.
  + move: r_in.
    by rewrite in_itv.
have rem : `|g (t + h) - (g t + dg t * (t + h - t))| <=
    C_exact * h * `|t + h - t| ^+ 2.
- apply: (linear_remainder g dg `[t, t + h]%R).
  + by rewrite in_itv /= lexx lerDl.
  + by rewrite in_itv /= lexx lerDl andbT.
  + by rewrite mulr_ge0 // C_exact_ge0.
  + move=> r /inside /solution_at [tr xr dx].
    rewrite /g /dt /dg.
    apply: is_derive_eq.
    rewrite !fctE /GRing.scale /=.
    by field.
  + move=> r r_in.
    have dist : `|r - t| <= h.
    * move: (r_in).
      rewrite in_itv /=.
      move=> /andP [tr rh].
      rewrite ger0_norm ?subr_ge0 //.
      by lra.
    rewrite /dg subrr mulr0 subr0.
    rewrite -addrA -opprD [x'' t * (r - t) + x' t]addrC.
    apply: le_trans.
    * exact: (x'_taylor_1 (inside r r_in)).
    rewrite expr2 mulrA.
    apply: ler_wpM2r.
    * exact: normr_ge0.
    by rewrite ler_wpM2l // C_exact_ge0.

(* Restore the quadratic term and use h >= 0. *)
rewrite (_ : x (t + h) - (x t + h * Phi h t) = g (t + h) - (g t + dg t * (t + h - t))).
- rewrite /g /dt /dg /Phi !fctE.
  by field.
apply: (le_trans rem).
by rewrite addrAC subrr add0r ger0_norm // -mulrA -exprS.
Qed.

Let K_2_taylor_1_approx : R :=
  x' t + f_t t (x t) * (p * h) + f_x t (x t) * (q * h * x' t).

(* K_2(h, t, x(t)) = x'(t) + p * h * f_t(t, x(t))
                     + q * h * x'(t) * f_x(t, x(t)) + O(h^2). *)
Local Lemma K_2_taylor_1 : 0 <= h -> K_2_in_domain h t (x t) ->
  `|K_2 coeffs problem h t (x t) - K_2_taylor_1_approx| <= C_K2 * h ^+ 2.
Proof.
move=> h0 [hs hx_stage].
move/solution_at: (t_in) => [tt xt _].
have speed : `|x' t| <= M_x'.
- apply: speed_bound.
  exact: t_in.
pose s := t + p * h.
pose x_stage := x t + q * h * x' t.
have bound :
    `|f s x_stage - (x' t + f_t t (x t) * (s - t) + f_x t (x t) * (x_stage - x t))| <=
    L_partials * (`|s - t| + `|x_stage - x t|) ^+ 2.
- by apply: f_taylor_1.
rewrite /s [t + _ - t]addrAC subrr add0r in bound.
rewrite /x_stage [x t + _ - x t]addrAC subrr add0r in bound.
apply: le_trans.
- exact: bound.
- rewrite /C_K2 -[(L_partials * _) * _]mulrA -exprMn.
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

(* alpha * K_1 + beta * K_2 = Phi(h, t) + O(h^2),
   with both stages starting from (t, x(t)). *)
Local Lemma rk2_weighted_stages_taylor_1 : 0 <= h -> K_2_in_domain h t (x t) ->
  `|Phi h t - (alpha * K_1 problem t (x t) + beta * K_2 coeffs problem h t (x t))| <=
    `|beta| * C_K2 * h ^+ 2.
Proof.
move=> h0 stage.
have linearized_stages : alpha * x' t + beta * K_2_taylor_1_approx = Phi h t.
- rewrite /K_2_taylor_1_approx /Phi /x''.
  rewrite (_ : alpha * x' t + beta * (x' t + f_t t (x t) * (p * h) +
      f_x t (x t) * (q * h * x' t)) =
      (alpha + beta) * x' t + h * ((beta * p) * f_t t (x t) +
      (beta * q) * (f_x t (x t) * x' t))).
  + by ring.
  rewrite rk2_weights_sum rk2_order_t rk2_order_x.
  by field.
have difference : Phi h t - (alpha * K_1 problem t (x t) + beta * K_2 coeffs problem h t (x t)) =
    beta * (K_2_taylor_1_approx - K_2 coeffs problem h t (x t)).
- rewrite -linearized_stages.
  rewrite /x' /K_1.
  by ring.
rewrite difference.
rewrite normrM distrC -mulrA.
apply: ler_wpM2l.
- exact: normr_ge0.
- apply: K_2_taylor_1.
  + exact: h0.
  + exact: stage.
Qed.

(* rk2_step(h, t, x(t)) = x(t) + h * Phi(h, t) + O(h^3). *)
Local Lemma rk2_step_taylor_2 : 0 <= h -> K_2_in_domain h t (x t) ->
  `|rk2_step coeffs problem h t (x t) - (x t + h * Phi h t)| <= `|beta| * C_K2 * h ^+ 3.
Proof.
move=> h0 stage.
have difference : rk2_step coeffs problem h t (x t) - (x t + h * Phi h t) =
    h * (alpha * K_1 problem t (x t) + beta * K_2 coeffs problem h t (x t) - Phi h t).
- rewrite /rk2_step.
  by ring.
have factor : `|beta| * C_K2 * h ^+ 3 =
    h * (`|beta| * C_K2 * h ^+ 2).
- by ring.
rewrite difference.
rewrite normrM [`|h|]ger0_norm //.
rewrite distrC.
rewrite factor.
apply: ler_wpM2l.
- exact: h0.
- apply: rk2_weighted_stages_taylor_1.
  + exact: h0.
  + exact: stage.
Qed.

(* rk2_step(h, t, x(t)) = x(t + h) + O(h^3),
   with coefficient D uniform in the start time and step size. *)
Local Lemma rk2_local_error : 0 < h -> K_2_in_domain h t (x t) ->
  `|x (t + h) - rk2_step coeffs problem h t (x t)| <= D * h ^+ 3.
Proof.
move=> h_pos stage.
have h_ge0 : 0 <= h.
- apply: ltW.
  exact: h_pos.
pose center := x t + h * Phi h t.
have triangle : `|x (t + h) - rk2_step coeffs problem h t (x t)| <=
    `|x (t + h) - center| + `|center - rk2_step coeffs problem h t (x t)|.
- exact: ler_distD.
apply: le_trans.
- exact: triangle.
have bound : `|x (t + h) - center| + `|center - rk2_step coeffs problem h t (x t)| <=
    (C_exact + `|beta| * C_K2) * h ^+ 3.
- rewrite mulrDl.
  apply: lerD.
  + by apply: x_taylor_2.
  + rewrite distrC.
    apply: rk2_step_taylor_2.
    * exact: h_ge0.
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
Let L : R :=
  `|alpha| * L_f + `|beta| * (L_f * stage_amplification).

(* The stability factor 1 + h * L is at least 1 for h >= 0. *)
Local Lemma L_ge0 : 0 <= L.
Proof.
rewrite /L /stage_amplification.
apply: addr_ge0.
- by apply: mulr_ge0.
- apply: mulr_ge0 => //.
  apply: mulr_ge0 => //.
  apply: addr_ge0 => //.
  apply: mulr_ge0 => //.
  apply: mulr_ge0.
  + exact: normr_ge0.
  + exact: (rk2_max_time_ge0 rk2_conditions).
Qed.

(* A starting error |x1 - x2| can grow by at most h * L * |x1 - x2| in one step.
   Both starting states and both second-stage points must lie in the rectangle. *)
Local Lemma rk2_step_stable (h t x1 x2 : R) :
  0 <= h -> h <= T -> t \in f_domain_t ->
  x1 \in f_domain_x -> x2 \in f_domain_x ->
  K_2_in_domain h t x1 -> K_2_in_domain h t x2 ->
  `|rk2_step coeffs problem h t x1 - rk2_step coeffs problem h t x2| <=
    (1 + h * L) * `|x1 - x2|.
Proof.
move=> h0 hT ht hx1 hx2 [hs hx1_stage] [_ hx2_stage].
have same_time (s u v : R) : s \in f_domain_t -> u \in f_domain_x -> v \in f_domain_x ->
    `|f s u - f s v| <= L_f * `|u - v|.
- move=> hs' hu hv.
  have bound : `|f s u - f s v| <= L_f * (`|s - s| + `|u - v|).
  + by apply: f_lip.
  by rewrite subrr normr0 add0r in bound.
have first_stage : `|K_1 problem t x1 - K_1 problem t x2| <= L_f * `|x1 - x2|.
- by apply: same_time.
pose shift (u : R) := u + q * h * K_1 problem t u.
have shift_difference : shift x1 - shift x2 =
    (x1 - x2) + (q * h) * (K_1 problem t x1 - K_1 problem t x2).
- rewrite /shift.
  by ring.
have shift_bound : `|shift x1 - shift x2| <= stage_amplification * `|x1 - x2|.
- rewrite shift_difference /stage_amplification mulrDl mul1r.
  rewrite -[X in _ <= _ + X]mulrA.
  apply: norm_sum_bound.
  + exact: lexx.
  + apply: norm_product_bound.
    * rewrite normrM [`|h|]ger0_norm //.
      by apply: ler_wpM2l.
    * exact: first_stage.
have second_stage : `|K_2 coeffs problem h t x1 - K_2 coeffs problem h t x2| <=
    L_f * stage_amplification * `|x1 - x2|.
- change (`|f (t + p * h) (shift x1) - f (t + p * h) (shift x2)| <=
    L_f * stage_amplification * `|x1 - x2|).
  rewrite -[X in _ <= X]mulrA.
  apply: le_trans.
  + apply: same_time.
    * exact: hs.
    * exact: hx1_stage.
    * exact: hx2_stage.
  + by apply: ler_wpM2l.
have difference : rk2_step coeffs problem h t x1 - rk2_step coeffs problem h t x2 =
    (x1 - x2) + h * (alpha * (K_1 problem t x1 - K_1 problem t x2) +
    beta * (K_2 coeffs problem h t x1 - K_2 coeffs problem h t x2)).
- rewrite /rk2_step.
  by ring.
have step_factor : (1 + h * L) * `|x1 - x2| =
    `|x1 - x2| + h * (`|alpha| * (L_f * `|x1 - x2|) +
    `|beta| * (L_f * stage_amplification * `|x1 - x2|)).
- rewrite /L.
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

(* One step propagates the starting error and adds a cubic defect. *)
Local Lemma rk2_one_step_error (h t x_num : R) :
  0 < h -> t \in approximation_interval -> t + h \in approximation_interval ->
  x_num \in f_domain_x -> K_2_in_domain h t (x t) -> K_2_in_domain h t x_num ->
  `|rk2_step coeffs problem h t x_num - x (t + h)| <=
    (1 + h * L) * `|x_num - x t| + D * h ^+ 3.
Proof.
move=> h_pos ht he hx_num exact_stage numerical_stage.
have /andP [t0 _] : 0 <= t <= T.
- by move: ht; rewrite in_itv.
have /andP [_ endT] : 0 <= t + h <= T.
- by move: he; rewrite in_itv.
have h0 : 0 <= h.
- exact: ltW.
have hT : h <= T.
- by lra.
have stable : `|rk2_step coeffs problem h t x_num - rk2_step coeffs problem h t (x t)| <=
    (1 + h * L) * `|x_num - x t|.
- apply: rk2_step_stable => //.
  + apply: ode_interval_in_domain_t.
    by apply: approximation_interval_subset.
  + apply: ode_solution_in_domain => //.
    by apply: approximation_interval_subset.
have defect : `|rk2_step coeffs problem h t (x t) - x (t + h)| <= D * h ^+ 3.
- rewrite distrC.
  by apply: rk2_local_error.
have triangle : `|rk2_step coeffs problem h t x_num - x (t + h)| <=
    `|rk2_step coeffs problem h t x_num - rk2_step coeffs problem h t (x t)| +
    `|rk2_step coeffs problem h t (x t) - x (t + h)|.
- exact: ler_distD.
apply: le_trans.
- exact: triangle.
by apply: lerD.
Qed.

(* The extra unit in the exponent absorbs the new cubic defect at each step. *)
Let global_error_bound (h t : R) : R := D * h ^+ 2 * expR ((L + 1) * t).

Local Lemma global_error_bound_step (h t : R) :
  0 <= h -> 0 <= t ->
  (1 + h * L) * global_error_bound h t + D * h ^+ 3 <= global_error_bound h (t + h).
Proof.
move=> h0 t0.
have exp_ge1 : 1 <= expR ((L + 1) * t).
- rewrite -[X in X <= _]expR0 ler_expR.
  apply: mulr_ge0 => //.
  apply: addr_ge0.
  + exact: L_ge0.
  + exact: ler01.
have scaled_ge0 : 0 <= D * h ^+ 2.
- by rewrite mulr_ge0 ?D_ge0 ?sqr_ge0.
have scaled_exp : D * h ^+ 2 <= global_error_bound h t.
- rewrite /global_error_bound -[X in X <= _]mulr1.
  by apply: ler_wpM2l.
have defect_bound : D * h ^+ 3 <= h * global_error_bound h t.
- rewrite (_ : D * h ^+ 3 = h * (D * h ^+ 2)).
  + by ring.
  by apply: ler_wpM2l.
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

(* rk2_iterate(h, n) = x(n * h) + O(h^2) uniformly over admissible grids
   with n * h <= T. *)
Local Lemma rk2_global_error_bound :
  exists2 C : R, 0 < C & forall (h : R) (n : nat),
    0 < h -> n%:R * h <= T ->
    stages_in_domain x h n ->
    `|rk2_iterate coeffs problem h n - x (n%:R * h)| <= C * h ^+ 2.
Proof.
pose rate := L + 1.
have rate0 : 0 <= rate.
- rewrite /rate.
  apply: addr_ge0.
  + by apply: L_ge0.
  + exact: ler01.
exists (D * expR (rate * T)).
- by rewrite mulr_gt0 ?D_gt0 ?expR_gt0.
move=> h n h_pos lastT stages.
have h0 : 0 <= h.
- exact: ltW.
have grid_in_approximation_interval (k : nat) :
    k%:R * h <= T -> k%:R * h \in approximation_interval.
- move=> kT.
  by rewrite in_itv /= kT andbT mulr_ge0.
have accumulated :
    `|rk2_iterate coeffs problem h n - x (n%:R * h)| <= global_error_bound h (n%:R * h).
- elim: n lastT stages => [|n IH] endT admissible.
  + rewrite /= mul0r.
    rewrite (ode_solution_initial solution) subrr normr0.
    by rewrite /global_error_bound !mulr_ge0 ?D_ge0 ?expR_ge0 ?sqr_ge0.
  + have gridS : n.+1%:R * h = n%:R * h + h.
    * by rewrite -natr1 mulrDl mul1r.
    have previous_le : n%:R * h <= n.+1%:R * h.
    * by rewrite gridS lerDl.
    have previousT : n%:R * h <= T.
    * apply: le_trans.
      -- exact: previous_le.
      -- exact: endT.
    have previous_stages : stages_in_domain x h n.
    * move=> k kn.
      apply: admissible.
      by rewrite ltnS ltnW.
    have [hx_num exact_stage numerical_stage] :
        [ /\ rk2_iterate coeffs problem h n \in f_domain_x,
          K_2_in_domain h (n%:R * h) (x (n%:R * h)) &
          K_2_in_domain h (n%:R * h) (rk2_iterate coeffs problem h n)].
    * apply: admissible.
      exact: ltnSn.
    change (`|rk2_step coeffs problem h (n%:R * h) (rk2_iterate coeffs problem h n) -
        x (n.+1%:R * h)| <= global_error_bound h (n.+1%:R * h)).
    rewrite gridS.
    apply: le_trans.
    * apply: rk2_one_step_error => //.
      -- by apply: grid_in_approximation_interval.
      -- rewrite -gridS.
         by apply: grid_in_approximation_interval.
    have propagated :
        (1 + h * L) * `|rk2_iterate coeffs problem h n - x (n%:R * h)| + D * h ^+ 3 <=
        (1 + h * L) * global_error_bound h (n%:R * h) + D * h ^+ 3.
    * rewrite lerD2r.
      apply: ler_wpM2l.
      -- apply: addr_ge0.
         ++ exact: ler01.
         ++ by rewrite mulr_ge0 ?L_ge0.
      -- by apply: IH.
    apply: le_trans.
    * exact: propagated.
    apply: global_error_bound_step => //.
    by rewrite mulr_ge0.
apply: le_trans.
- exact: accumulated.
rewrite /global_error_bound.
rewrite [D * _ * _ in X in _ <= X]mulrAC.
apply: ler_wpM2l.
- by rewrite mulr_ge0 ?D_ge0 ?sqr_ge0.
rewrite ler_expR.
by apply: ler_wpM2l.
Qed.

End GlobalError.

End SolutionError.

(* For an exact solution x, rk2_iterate(h, n) = x(n * h) + O(h^2)
   with one constant for every admissible grid ending by T. *)
Lemma rk2_global_error :
  exists2 x : R -> R, ode_solution problem x &
    exists2 C : R, 0 < C & forall (h : R) (n : nat),
      0 < h -> n%:R * h <= T ->
      stages_in_domain x h n ->
      `|rk2_iterate coeffs problem h n - x (n%:R * h)| <= C * h ^+ 2.
Proof.
have [x solution] : exists x : R -> R, ode_solution problem x.
- apply: ode_solution_exists.
exists x => //.
move/solution_bounds: (solution) => [M_x' [M_fx [M_x'_ge0 M_fx_ge0 speed_bound fx_bound]]].
move/rk2_f_lipschitz: (rk2_conditions) => [L_f L_f_ge0 f_lip].
case: partials_lipschitz => [L_partials L_partials_ge0 partials_lip].
apply: rk2_global_error_bound.
- exact: solution.
- exact: M_x'_ge0.
- exact: M_fx_ge0.
- exact: speed_bound.
- exact: fx_bound.
- exact: L_f_ge0.
- exact: L_partials_ge0.
- exact: f_lip.
- exact: partials_lip.
Qed.

End RK2Error.
