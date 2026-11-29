From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import classical_sets functions reals filter.
From mathcomp Require Import topology normedtype derive realfun landau.

Require Export ode.
Require Import norm_bounds taylor_poly taylor_expansion.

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

(* One explicit two-stage step from (t, y) to time t + h. *)
Record rk2_coefficients := {
  rk2_alpha : R;
  rk2_beta : R;
  rk2_p : R;
  rk2_q : R
}.

Context (coeffs : rk2_coefficients).
Local Abbreviation alpha := (rk2_alpha coeffs).
Local Abbreviation beta := (rk2_beta coeffs).
Local Abbreviation p := (rk2_p coeffs).
Local Abbreviation q := (rk2_q coeffs).

Context (problem : ode R).
Local Abbreviation f := (ode_f problem).

Section OneStep.

Local Definition K_1 (t y : R) : R := f t y.

Local Definition K_2 (h t y : R) : R :=
  f (t + p * h) (y + q * h * K_1 t y).

Definition rk2_step (h t y : R) : R :=
  y + h * (alpha * K_1 t y + beta * K_2 h t y).

End OneStep.

Section LocalError.

Local Abbreviation f_domain_t := (ode_f_domain_t problem).
Local Abbreviation f_domain_x := (ode_f_domain_x problem).

(* Admissibility of the shifted point where the second stage evaluates f. *)
Definition K_2_in_domain (h t y : R) : Prop :=
  t + p * h \in f_domain_t /\ y + q * h * K_1 t y \in f_domain_x.

(* Distances in the time-state rectangle use the sum of coordinate distances. *)
Definition lipschitz_on_f_domain (g : R -> R -> R) : Prop :=
  exists2 L : R, 0 <= L & forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|g s z - g t y| <= L * (`|s - t| + `|z - y|).

Local Abbreviation f_t := (fun t y : R => (fun s => f s y)^`() t).
Local Abbreviation f_x := (fun t y : R => (f t)^`() y).

Record rk2_local_error_assumptions : Prop := {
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

Context (assumptions : rk2_local_error_assumptions).

(* A single Lipschitz constant controls both partial derivatives on the rectangle. *)
Section PartialLipschitz.

Local Lemma partials_lipschitz :
  exists2 L : R, 0 <= L & forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f_t s z - f_t t y| <= L * (`|s - t| + `|z - y|) /\
    `|f_x s z - f_x t y| <= L * (`|s - t| + `|z - y|).
Proof.
move: (rk2_ft_lipschitz assumptions) => [L_t L_t_ge0 ft_lip].
move: (rk2_fx_lipschitz assumptions) => [L_x L_x_ge0 fx_lip].
exists (Num.max L_t L_x).
- by rewrite le_max L_t_ge0.
move=> t y s z ht hy hs hz.
split.
- apply: le_trans.
  + exact: (ft_lip t y s z ht hy hs hz).
  + apply: ler_wpM2r => //.
    by rewrite le_max lexx.
- apply: le_trans.
  + exact: (fx_lip t y s z ht hy hs hz).
  + apply: ler_wpM2r => //.
    by rewrite le_max lexx orbT.
Qed.

End PartialLipschitz.

(* Both coordinate increments in the Taylor estimate can have either sign. *)
Section MeanValue.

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

End MeanValue.

(* The linear Taylor expansion of f on its rectangle is used twice below,
   once along the exact solution and once at the second stage. *)
Section FieldTaylor.
Context (L_partials : R) (L_partials_ge0 : 0 <= L_partials).
Hypothesis partials_lip :
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f_t s z - f_t t y| <= L_partials * (`|s - t| + `|z - y|) /\
    `|f_x s z - f_x t y| <= L_partials * (`|s - t| + `|z - y|).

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
    exact: (rk2_derivable_t assumptions).
  exact: secant_from deriv ht hs.
have [w [hw dw ex]] : exists w : R, [ /\ w \in f_domain_x,
    `|w - y| <= `|z - y| & f t z - f t y = f_x t w * (z - y)].
- have deriv : {in f_domain_x, forall r : R, is_derive r 1 (f t) (f_x t r)}.
  + move=> r hr.
    rewrite derive1E.
    apply: derivableP.
    exact: (rk2_derivable_x assumptions).
  exact: secant_from deriv hy hz.
pose dist := `|s - t| + `|z - y|.
have bt : `|f_t u z - f_t t y| <= L_partials * dist.
- apply: le_trans.
  + exact: (partials_lip ht hy hu hz).1.
  + apply: ler_wpM2l.
    * exact: L_partials_ge0.
    * by rewrite /dist lerD2r.
have bx : `|f_x t w - f_x t y| <= L_partials * dist.
- apply: le_trans.
  + exact: (partials_lip ht hy ht hw).2.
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

End FieldTaylor.

Section Solution.
Context (x : R -> R) (solution : ode_solution problem x).

Let velocity (t : R) : R := f t (x t).

Local Lemma solution_at (s : R) : s \in ode_interval problem ->
  [ /\ s \in f_domain_t, x s \in f_domain_x & is_derive s 1 x (velocity s)].
Proof.
move=> hs.
split.
- apply: ode_interval_in_domain_t.
  exact: hs.
- exact: (ode_solution_in_domain solution hs).
- exact: (ode_solution_derivative solution hs).
Qed.

(* Continuity at the starting time bounds the state displacement by one
   nearby. The field's Lipschitz estimate then bounds the speed there. *)
Local Lemma speed_bound_near (t : R) : t \in ode_interval problem ->
  exists2 delta : R, 0 < delta & exists2 V : R, 0 <= V &
    forall s : R, s \in ode_interval problem -> `|s - t| <= delta -> `|velocity s| <= V.
Proof.
move=> /solution_at [ht hx [dx _]].
have cx : {for t, continuous x}.
- exact/differentiable_continuous/derivable1_diffP.
move/cvgrPdistC_le: cx => /(_ 1 ltr01) /nbhs_normP [r r_pos close].
move: (rk2_f_lipschitz assumptions) => [L L_ge0 lip].
exists (r / 2).
- by apply: divr_gt0.
exists (`|velocity t| + L * (r + 1)).
- apply: addr_ge0 => //.
  apply: mulr_ge0 => //.
  apply: addr_ge0 => //.
  exact: ltW.
move=> s /solution_at [hs xs _] dist.
have sr : `|s - t| < r.
- apply: le_lt_trans.
  + exact: dist.
  + by rewrite gtr_pMr // invf_lt1 // ltr1n.
have state : `|x s - x t| <= 1.
- apply: close.
  change (`|t - s| < r).
  by rewrite distrC.
rewrite -[velocity s](subrK (velocity t)) addrC.
apply: norm_sum_bound => //.
apply: le_trans.
- exact: (lip t (x t) s (x s) ht hx hs xs).
- apply: ler_wpM2l => //.
  apply: lerD => //.
  exact: ltW.
Qed.

(* Both one-step expansions use x t + h * Phi h t, the quadratic Taylor
   polynomial with acceleration f_t + f_x * x' at the starting time. *)
Let acceleration (t : R) : R := f_t t (x t) + f_x t (x t) * velocity t.
Local Definition Phi (h t : R) : R := velocity t + h / 2 * acceleration t.

Section LocalBounds.

Context (start step : R).
Hypothesis start_in : start \in ode_interval problem.
Hypothesis end_in : start + step \in ode_interval problem.
Local Abbreviation segment := (`[start, start + step]%R).
Let in_domain : {subset segment <= ode_interval problem} :=
  segment_in_interval start_in end_in.

Context (L_f L_partials : R) (L_f_ge0 : 0 <= L_f) (L_partials_ge0 : 0 <= L_partials).
Hypothesis f_lip :
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f s z - f t y| <= L_f * (`|s - t| + `|z - y|).
Hypothesis partials_lip :
  forall t y s z : R, t \in f_domain_t -> y \in f_domain_x ->
    s \in f_domain_t -> z \in f_domain_x ->
    `|f_t s z - f_t t y| <= L_partials * (`|s - t| + `|z - y|) /\
    `|f_x s z - f_x t y| <= L_partials * (`|s - t| + `|z - y|).
Context (V : R) (V_ge0 : 0 <= V).
Hypothesis speed_bound : {in segment, forall s : R, `|velocity s| <= V}.

Let velocity_L : R := L_f * (1 + V).

(* A speed bound controls displacement. Applying the Lipschitz bound for f
   to that displacement then controls the variation of the velocity. *)
Section SolutionLipschitz.

Local Lemma velocity_L_ge0 : 0 <= velocity_L.
Proof.
apply: mulr_ge0.
- exact: L_f_ge0.
- by apply: addr_ge0.
Qed.

Local Lemma displacement_bound (t s : R) : t \in segment -> s \in segment ->
  `|x s - x t| <= V * `|s - t|.
Proof.
move=> ht hs.
have rem : `|x s - taylor_sum x 0 t s| <= V / 1 * `|s - t| ^+ 1.
- apply: taylor_expansion_bound.
  + exact: ht.
  + move=> k.
    rewrite leqn0 => /eqP -> r /in_domain /solution_at [_ _ [dx _]].
    exact: dx.
  + exact: hs.
  + move=> r hr.
    move: (in_domain hr) => /solution_at [_ _ [_ dx]].
    change (`|x^`() r| <= V).
    rewrite derive1E dx.
    exact: speed_bound.
by rewrite taylor_sum0 divr1 expr1 in rem.
Qed.

Local Lemma velocity_lipschitz (t s : R) : t \in segment -> s \in segment ->
  `|velocity s - velocity t| <= velocity_L * `|s - t|.
Proof.
move=> ht hs.
move: (solution_at (in_domain ht)) => [tt xt _].
move: (solution_at (in_domain hs)) => [ts xs _].
apply: le_trans.
- exact: (f_lip tt xt ts xs).
- rewrite /velocity_L -mulrA.
  apply: ler_wpM2l.
  + exact: L_f_ge0.
  rewrite mulrDl mul1r lerD2l.
  exact: displacement_bound.
Qed.

End SolutionLipschitz.

(* Along the exact solution the Euler and velocity remainders are quadratic.
   The mean value theorem turns the latter into a cubic one-step remainder. *)
Section ExactTaylor.

Local Lemma euler_remainder (t s : R) : t \in segment -> s \in segment ->
  `|x s - x t - velocity t * (s - t)| <= velocity_L * `|s - t| ^+ 2.
Proof.
move=> ht hs.
pose g := (x - cst (velocity t) * (id - cst t))%R.
have dg (r : R) : r \in segment -> is_derive r 1 g (velocity r - velocity t).
- move=> /in_domain /solution_at [_ _ dx].
  rewrite /g.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by ring.
have [u [hu du slope]] : exists u : R, [ /\ u \in segment, `|u - t| <= `|s - t| &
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

Local Definition exact_constant (t : R) : R :=
  L_partials * (1 + V) ^+ 2 + `|f_x t (x t)| * velocity_L.

Local Lemma exact_constant_ge0 (t : R) : 0 <= exact_constant t.
Proof.
apply: addr_ge0.
- apply: mulr_ge0.
  + exact: L_partials_ge0.
  + exact: sqr_ge0.
- apply: mulr_ge0 => //.
  exact: velocity_L_ge0.
Qed.

Local Lemma velocity_remainder (t s : R) : t \in segment -> s \in segment ->
  `|velocity s - (velocity t + acceleration t * (s - t))| <=
    exact_constant t * `|s - t| ^+ 2.
Proof.
move=> ht hs.
move: (solution_at (in_domain ht)) => [tt xt _].
move: (solution_at (in_domain hs)) => [ts xs _].
pose dt := s - t.
pose dy := x s - x t.
pose linear := velocity t + f_t t (x t) * dt + f_x t (x t) * dy.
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
      exact: displacement_bound.
have second : `|f_x t (x t) * (dy - velocity t * dt)| <= `|f_x t (x t)| * (velocity_L * `|dt| ^+ 2).
- apply: norm_product_bound.
  + exact: lexx.
  + exact: euler_remainder.
have decomp : velocity s - (velocity t + acceleration t * dt) =
    (velocity s - linear) + f_x t (x t) * (dy - velocity t * dt).
- rewrite /linear /acceleration.
  by ring.
rewrite -/dt decomp /exact_constant mulrDl -[`|f_x t (x t)| * _ * _]mulrA.
exact: norm_sum_bound first second.
Qed.

Local Lemma exact_remainder (t h : R) : t \in segment -> t + h \in segment -> 0 <= h ->
  `|x (t + h) - (x t + h * Phi h t)| <= exact_constant t * h ^+ 3.
Proof.
move=> ht he h0.
pose dt := (id - cst t : R -> R)%R.
pose g := (x - (cst (velocity t) * dt + cst (acceleration t / 2) * dt ^+ 2))%R.
have dg (r : R) : r \in segment ->
    is_derive r 1 g (velocity r - (velocity t + acceleration t * (r - t))).
- move=> /in_domain /solution_at [_ _ dx].
  rewrite /g /dt.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by field.
have [u [hu du slope]] : exists u : R, [ /\ u \in segment,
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

End ExactTaylor.

(* At stage two the linear Taylor remainder is quadratic in h. Weighting the
   stage by h * beta then gives a cubic remainder for the numerical step. *)
Section NumericalTaylor.

Local Definition stage_constant : R := L_partials * (`|p| + `|q| * V) ^+ 2.

Let stage_linear (h t : R) : R :=
  velocity t + f_t t (x t) * (p * h) + f_x t (x t) * (q * h * velocity t).

Local Lemma stage_remainder (t h : R) : t \in segment -> 0 <= h ->
  K_2_in_domain h t (x t) ->
  `|K_2 h t (x t) - stage_linear h t| <= stage_constant * h ^+ 2.
Proof.
move=> ht h0 [hs hz].
move: (solution_at (in_domain ht)) => [tt xt _].
pose s := t + p * h.
pose z := x t + q * h * velocity t.
have bound : `|f s z - (velocity t + f_t t (x t) * (s - t) + f_x t (x t) * (z - x t))| <=
    L_partials * (`|s - t| + `|z - x t|) ^+ 2.
- by apply: f_linear_remainder.
rewrite /s /z [t + _ - t]addrAC subrr add0r [x t + _ - x t]addrAC subrr add0r in bound.
apply: le_trans.
- exact: bound.
- rewrite /stage_constant -(mulrA L_partials) -exprMn.
  apply: ler_wpM2l.
  + exact: L_partials_ge0.
  apply: lerXn2r.
  + exact: ge0.
  + apply: mulr_ge0 => //.
    apply: addr_ge0 => //.
    by apply: mulr_ge0.
  + rewrite !normrM (ger0_norm h0) mulrDl lerD2l mulrAC.
    apply: ler_wpM2r => //.
    apply: ler_wpM2l => //.
    exact: speed_bound.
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
rewrite (rk2_weights_sum assumptions) (rk2_order_t assumptions) (rk2_order_x assumptions).
by field.
Qed.

Local Lemma numerical_remainder (t h : R) : t \in segment -> 0 <= h ->
  K_2_in_domain h t (x t) ->
  `|rk2_step h t (x t) - (x t + h * Phi h t)| <= `|beta| * stage_constant * h ^+ 3.
Proof.
move=> ht h0 stage.
have difference : rk2_step h t (x t) - (x t + h * Phi h t) =
    (h * beta) * (K_2 h t (x t) - stage_linear h t).
- rewrite /rk2_step -weighted_stage_linear /velocity /K_1.
  by ring.
have factor : `|beta| * stage_constant * h ^+ 3 =
    (h * `|beta|) * (stage_constant * h ^+ 2).
- by ring.
rewrite difference normrM normrM (ger0_norm h0) factor.
apply: ler_wpM2l.
- by apply: mulr_ge0.
- by apply: stage_remainder.
Qed.

End NumericalTaylor.

(* A speed bound on the whole step gives an explicit cubic error bound. *)
Lemma rk2_local_error : 0 < step -> K_2_in_domain step start (x start) ->
  `|x (start + step) - rk2_step step start (x start)| <=
    (L_partials * (1 + V) ^+ 2 + `|f_x start (x start)| * (L_f * (1 + V)) +
     `|beta| * (L_partials * (`|p| + `|q| * V) ^+ 2)) * step ^+ 3.
Proof.
move=> step_pos stage.
have step_ge0 : 0 <= step.
- exact: ltW.
have ends : start <= start + step.
- by rewrite lerDl.
have ht : start \in segment.
- by rewrite in_itv /= lexx.
have he : start + step \in segment.
- by rewrite in_itv /= lexx andbT.
pose center := x start + step * Phi step start.
have triangle : `|x (start + step) - rk2_step step start (x start)| <=
    `|x (start + step) - center| + `|center - rk2_step step start (x start)|.
- exact: ler_distD.
apply: le_trans.
- exact: triangle.
- rewrite mulrDl.
  apply: lerD.
  + apply: exact_remainder => //.
  + rewrite distrC.
    by apply: numerical_remainder.
Qed.

End LocalBounds.

Context (t : R) (ht : t \in ode_interval problem).

(* The same constant bounds every sufficiently small admissible step. *)
Lemma rk2_local_error_bound :
  exists2 C : R, 0 < C & exists2 delta : R, 0 < delta & forall h : R,
    0 < h -> h <= delta -> t + h \in ode_interval problem -> K_2_in_domain h t (x t) ->
    `|x (t + h) - rk2_step h t (x t)| <= C * h ^+ 3.
Proof.
move: (speed_bound_near ht) => [delta delta_pos [V V_ge0 speed]].
move: (rk2_f_lipschitz assumptions) => [L_f L_f_ge0 f_lip].
move: partials_lipschitz => [L_partials L_partials_ge0 partials_lip].
pose C := exact_constant L_f L_partials V t + `|beta| * stage_constant L_partials V.
exists (Num.max 1 C).
- by rewrite lt_max ltr01.
exists delta => // h h_pos h_small he stage.
have bound : `|x (t + h) - rk2_step h t (x t)| <= C * h ^+ 3.
- apply: rk2_local_error => //.
  move=> s hs.
  apply: speed.
  + exact: (segment_in_interval ht he hs).
  + move: hs.
    rewrite in_itv /= => /andP [ts se].
    rewrite ger0_norm ?subr_ge0 //.
    have dist_h : s - t <= h.
    * by rewrite lerBlDr addrC.
    exact: le_trans dist_h h_small.
apply: le_trans.
- exact: bound.
- apply: ler_wpM2r.
  + by rewrite exprn_ge0 // ltW.
  + by rewrite -/C le_max lexx orbT.
Qed.

Context (h_max : R) (h_max_pos : 0 < h_max).
Hypothesis steps_in_domain : forall h : R, 0 < h <= h_max ->
  t + h \in ode_interval problem /\ K_2_in_domain h t (x t).

(* The one-step error is cubic as the step size tends to zero from the right. *)
Lemma rk2_local_error_bigO :
  (fun h => x (t + h) - rk2_step h t (x t)) =O_ (0^'+) (fun h => h ^+ 3).
Proof.
move: rk2_local_error_bound => [C C_pos [delta delta_pos bound]].
apply/eqO_exP.
exists C => //.
have small : \forall h \near (0 : R)^'+, h <= Num.min delta h_max.
- apply: nbhs_right_ltW.
  by rewrite lt_min delta_pos h_max_pos.
move: (nbhs_right_gt (0 : R)) small.
apply: filterS2 => h h_pos.
rewrite le_min => /andP [h_delta h_max_bound].
have [he stage] : t + h \in ode_interval problem /\ K_2_in_domain h t (x t).
- apply: steps_in_domain.
  by rewrite h_pos h_max_bound.
rewrite /= normrX (ger0_norm (ltW h_pos)).
by apply: bound.
Qed.

End Solution.
End LocalError.
End RK2.
