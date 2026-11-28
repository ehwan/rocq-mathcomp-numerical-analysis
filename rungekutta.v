From mathcomp Require Import boot order ssralg ssrnum interval.
From mathcomp Require Import classical_sets functions reals filter.
From mathcomp Require Import topology normedtype derive realfun sequences exp.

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
Local Abbreviation x_0 := (ode_x_0 problem).
Local Abbreviation f := (ode_f problem).

Section Method.

Local Definition K_1 (t_n X_n : R) : R := f t_n X_n.

Local Definition K_2 (h t_n X_n : R) : R :=
  f (t_n + p * h) (X_n + q * h * K_1 t_n X_n).

Local Definition t_n (h : R) (n : nat) : R := n%:R * h.

Local Lemma t_nS (h : R) (n : nat) : t_n h n.+1 = t_n h n + h.
Proof.
rewrite /t_n -nat1r.
by ring.
Qed.

Local Definition rk2_step (h t_n X_n : R) : R :=
  X_n + h * (alpha * K_1 t_n X_n + beta * K_2 h t_n X_n).

Fixpoint X_n (h : R) (n : nat) : R :=
  match n with
  | O => x_0
  | S m => rk2_step h (t_n h m) (X_n h m)
  end.

End Method.

Context (T : R) (T_pos : 0 < T).
Local Abbreviation f_domain_t := (ode_f_domain_t problem).
Local Abbreviation f_domain_x := (ode_f_domain_x problem).
Context (T_in_interval : T \in ode_interval problem).

Local Definition partial_t (g : R -> R -> R) (t y : R) : R :=
  (fun s => g s y)^`(1) t.
Local Definition partial_x (g : R -> R -> R) (t y : R) : R :=
  (g t)^`(1) y.

Local Abbreviation f_t := (partial_t f).
Local Abbreviation f_x := (partial_x f).
Local Abbreviation f_tt := (partial_t f_t).
Local Abbreviation f_tx := (partial_x f_t).
Local Abbreviation f_xx := (partial_x f_x).

Definition has_differential_on_f_domain (g g_t g_x : R -> R -> R) : Prop :=
  {in f_domain_t, forall t : R, {in f_domain_x, forall y : R,
    is_diff (t, y) (fun z : R * R => g z.1 z.2)
      (fun dz : R * R => g_t t y * dz.1 + g_x t y * dz.2)}}.

Definition norm_bounded_on_rectangle (I_t I_x : interval R)
    (g : R -> R -> R) (M : R) : Prop :=
  {in I_t, forall t : R, {in I_x, forall y : R, `|g t y| <= M}}.

Record rk2_regularity := {
  rk2_f_diff : has_differential_on_f_domain f f_t f_x;
  (* The two mixed partials agree on the rectangle. *)
  rk2_f_t_diff : has_differential_on_f_domain f_t f_tt f_tx;
  rk2_f_x_diff : has_differential_on_f_domain f_x f_tx f_xx;

  rk2_M_f : R;
  rk2_M_ft : R;
  rk2_M_fx : R;
  rk2_M_ftt : R;
  rk2_M_ftx : R;
  rk2_M_fxx : R;
  rk2_f_bound : norm_bounded_on_rectangle f_domain_t f_domain_x f rk2_M_f;
  rk2_f_t_bound : norm_bounded_on_rectangle (ode_interval problem) f_domain_x f_t rk2_M_ft;
  rk2_f_x_bound : norm_bounded_on_rectangle f_domain_t f_domain_x f_x rk2_M_fx;
  rk2_f_tt_bound : norm_bounded_on_rectangle f_domain_t f_domain_x f_tt rk2_M_ftt;
  rk2_f_tx_bound : norm_bounded_on_rectangle f_domain_t f_domain_x f_tx rk2_M_ftx;
  rk2_f_xx_bound : norm_bounded_on_rectangle f_domain_t f_domain_x f_xx rk2_M_fxx
}.

Context (regularity : rk2_regularity).
Local Abbreviation M_f := (rk2_M_f regularity).
Local Abbreviation M_ft := (rk2_M_ft regularity).
Local Abbreviation M_fx := (rk2_M_fx regularity).
Local Abbreviation M_ftt := (rk2_M_ftt regularity).
Local Abbreviation M_ftx := (rk2_M_ftx regularity).
Local Abbreviation M_fxx := (rk2_M_fxx regularity).

(* For a composition, is_diff_comp supplies du by the chain rule. *)
Local Lemma is_derive_of_diff (s : R) (u du : R -> R) (v : R) :
  is_diff s u du -> du 1 = v -> is_derive s 1 u v.
Proof.
move=> [du_exists duE] <-.
apply: DeriveDef.
- apply: diff_derivable.
  exact: du_exists.
- by rewrite deriveE // duE.
Qed.

Section CoordinateLines.

Context (t y : R).
Context (g : R -> R -> R) (g_t g_x : R).
Let dg (dz : R * R) : R := g_t * dz.1 + g_x * dz.2.
Hypothesis g_diff : is_diff (t, y) (fun z : R * R => g z.1 z.2) dg.

Local Lemma is_derive_in_t_of_diff : is_derive t 1 (fun s => g s y) g_t.
Proof.
change (is_derive t 1 ((fun z : R * R => g z.1 z.2) \o (fun s => (s, y))) g_t).
apply: is_derive_of_diff.
change (dg (1, 0) = g_t).
by rewrite /dg /= mulr1 mulr0 addr0.
Qed.

Local Lemma is_derive_in_x_of_diff : is_derive y 1 (g t) g_x.
Proof.
change (is_derive y 1 ((fun z : R * R => g z.1 z.2) \o (fun s => (t, s))) g_x).
apply: is_derive_of_diff.
change (dg (0, 1) = g_x).
by rewrite /dg /= mulr0 mulr1 add0r.
Qed.

End CoordinateLines.

Section PartialDerivatives.

Context (t y : R) (ht : t \in f_domain_t) (hy : y \in f_domain_x).

Local Lemma f_is_derive_in_t : is_derive t 1 (fun s => f s y) (f_t t y).
Proof.
apply: is_derive_in_t_of_diff.
apply: (rk2_f_diff regularity).
- exact: ht.
- exact: hy.
Qed.

Local Lemma f_is_derive_in_x : is_derive y 1 (f t) (f_x t y).
Proof.
apply: is_derive_in_x_of_diff.
apply: (rk2_f_diff regularity).
- exact: ht.
- exact: hy.
Qed.

Local Lemma f_t_is_derive_in_t : is_derive t 1 (fun s => f_t s y) (f_tt t y).
Proof.
apply: is_derive_in_t_of_diff.
apply: (rk2_f_t_diff regularity).
- exact: ht.
- exact: hy.
Qed.

Local Lemma f_t_is_derive_in_x : is_derive y 1 (f_t t) (f_tx t y).
Proof.
apply: is_derive_in_x_of_diff.
apply: (rk2_f_t_diff regularity).
- exact: ht.
- exact: hy.
Qed.

Local Lemma f_x_is_derive_in_t : is_derive t 1 (fun s => f_x s y) (f_tx t y).
Proof.
apply: is_derive_in_t_of_diff.
apply: (rk2_f_x_diff regularity).
- exact: ht.
- exact: hy.
Qed.

Local Lemma f_x_is_derive_in_x : is_derive y 1 (f_x t) (f_xx t y).
Proof.
apply: is_derive_in_x_of_diff.
apply: (rk2_f_x_diff regularity).
- exact: ht.
- exact: hy.
Qed.

End PartialDerivatives.

Local Definition K_2_in_domain (h t_n X_n : R) : Prop :=
  t_n + p * h \in f_domain_t /\ X_n + q * h * K_1 t_n X_n \in f_domain_x.

Local Definition Phi (h t x1 : R) : R :=
  f t x1 + h / 2 * (f_t t x1 + f t x1 * f_x t x1).

(* The equality recurrence has general term (r ^+ n - 1) * B,
   where r = 1 + h * L and B = (K / L) * h ^+ 2. *)
Local Lemma E_n_geometric_bound (E : nat -> R) (h L K : R) (n : nat) :
  0 < h -> 0 < L -> E 0%N = 0 ->
  (forall i : nat, (i < n)%N -> E i.+1 <= (1 + h * L) * E i + K * h ^+ 3) ->
  E n <= ((1 + h * L) ^+ n - 1) * ((K / L) * h ^+ 2).
Proof.
move=> hpos Lpos initial.
pose r := 1 + h * L.
pose B := (K / L) * h ^+ 2.
have r0 : 0 <= r.
- rewrite /r.
  by nra.
have shift : (r - 1) * B = K * h ^+ 3.
- rewrite /r /B.
  have Lnz : L != 0.
  + by lra.
  by field.
rewrite -/r -/B.
elim: n => [|n IH] recurrence.
- rewrite initial.
  by rewrite expr0 subrr mul0r.
- have prev : E n <= (r ^+ n - 1) * B.
  + apply: IH.
    move=> i hin.
    apply: recurrence.
    apply: leqW.
    exact: hin.
  have step : E n.+1 <= r * E n + K * h ^+ 3.
  + apply: recurrence.
    exact: ltnSn.
  rewrite -shift in step.
  rewrite exprS.
  by nra.
Qed.

Local Lemma geometric_exp_bound (u B : R) (n : nat) :
  0 <= u -> 0 <= B ->
  ((1 + u) ^+ n - 1) * B <= (expR (n%:R * u) - 1) * B.
Proof.
move=> u0 B0.
apply: ler_wpM2r.
- exact: B0.
- rewrite lerD2r.
  rewrite expRM_natl.
  apply: lerXn2r.
  + change (0 <= 1 + u).
    by lra.
  + exact: expR_ge0.
  + exact: expR_ge1Dx.
Qed.

(* Accumulation over [0,T], including the case L = 0. *)
Local Definition rk2_growth_factor (L : R) : R :=
  if L == 0 then T else (expR (L * T) - 1) / L.

Local Lemma E_n_exp_bound (E : nat -> R) (h L K : R) (n : nat) :
  0 < h -> 0 <= L -> 0 <= K -> n%:R * h <= T ->
  E 0%N = 0 ->
  (forall i : nat, (i < n)%N -> E i.+1 <= (1 + h * L) * E i + K * h ^+ 3) ->
  E n <= rk2_growth_factor L * K * h ^+ 2.
Proof.
move=> hpos L0 K0 endT initial recurrence.
rewrite /rk2_growth_factor.
case: eqP => [Lzero | Lnz].
- have linear : E n <= n%:R * h * K * h ^+ 2.
  + elim: n recurrence {endT} => [|i IH] recurrence.
    * by rewrite initial mul0r !mul0r.
    * have prev : E i <= i%:R * h * K * h ^+ 2.
      -- apply: IH.
         move=> j hj.
         apply: recurrence.
         apply: leqW.
         exact: hj.
      have step : E i.+1 <= (1 + h * L) * E i + K * h ^+ 3.
      -- apply: recurrence.
         exact: ltnSn.
      rewrite Lzero mulr0 addr0 mul1r in step.
      rewrite -nat1r.
      by nra.
  apply: le_trans.
  + exact: linear.
  + apply: ler_wpM2r.
    * exact: sqr_ge0.
    * apply: ler_wpM2r.
      -- exact: K0.
      -- exact: endT.
have Lpos : 0 < L.
- by lra.
rewrite (_ : (expR (L * T) - 1) / L * K = (expR (L * T) - 1) * (K / L)).
- by ring.
pose B := (K / L) * h ^+ 2.
have B0 : 0 <= B.
- apply: mulr_ge0.
  + apply: divr_ge0.
    * exact: K0.
    * by lra.
  + exact: sqr_ge0.
have geom : E n <= ((1 + h * L) ^+ n - 1) * B.
- apply: E_n_geometric_bound.
  + exact: hpos.
  + exact: Lpos.
  + exact: initial.
  + exact: recurrence.
have at_n : ((1 + h * L) ^+ n - 1) * B <= (expR (n%:R * (h * L)) - 1) * B.
- apply: geometric_exp_bound.
  + by nra.
  + exact: B0.
rewrite -mulrA -/B.
apply: le_trans.
- exact: geom.
- apply: le_trans.
  + exact: at_n.
  + apply: ler_wpM2r.
    * exact: B0.
    * rewrite lerD2r ler_expR.
      rewrite mulrA [L * T]mulrC.
      by rewrite ler_pM2r //.
Qed.

Local Lemma rk2_taylor_bound (g : R -> R) (n : nat) (a y M : R)
    (I : interval R) :
  a \in I -> y \in I ->
  (forall k : nat, (k <= n)%N -> {in I, forall s : R, derivable (g^`(k)) s 1}) ->
  {in I, forall s : R, `|g^`(n.+1) s| <= M} ->
  `|g y - taylor_sum g n a y| <= M / n.+1`!%:R * `|y - a| ^+ n.+1.
Proof.
move=> a_in y_in dg bound.
apply: taylor_expansion_bound.
- exact: a_in.
- exact: dg.
- exact: y_in.
- exact: bound.
Qed.

(* Stability of Phi in the state variable. *)
Let Phi_constant : R := M_fx + T / 2 * (M_ftx + M_fx ^+ 2 + M_f * M_fxx).

Let L : R := `|Phi_constant|.

(* Derivatives of the exact solution and its Taylor remainder. *)
Let M_dft : R := M_ftt + M_ftx * M_f.
Let M_x2 : R := M_ft + M_f * M_fx.
Let M_3 : R := M_dft + (M_f * (M_ftx + M_fxx * M_f) + M_fx * M_x2).

Let M_K2 : R :=
  M_ftt / 2 * p ^+ 2 + M_fxx / 2 * M_f ^+ 2 * q ^+ 2 + M_ftx * M_f * (`|q| * `|p|).

Let K : R := `|M_3 / 6 + `|beta| * M_K2|.

Definition rk2_error_radius : R :=
  rk2_growth_factor L * K.

Local Abbreviation error_bound x C :=
  (forall (h : R) (n : nat),
    0 < h -> n%:R * h <= T ->
    (forall i : nat, (0 < i < n)%N -> X_n h i \in f_domain_x) ->
    (forall i : nat, (i < n)%N ->
      i%:R * h + p * h \in f_domain_t /\
      X_n h i + q * h * f (i%:R * h) (X_n h i) \in f_domain_x) ->
    `|x (n%:R * h) - X_n h n| <= C * h ^+ 2).

(* Prove the estimate for any witness before applying the existence lemma. *)
Section ErrorForSolution.
Variable x : R -> R.
Hypothesis solution : ode_solution problem x.
Local Definition E_n (h : R) (n : nat) : R := `|x (t_n h n) - X_n h n|.

Local Lemma E_n_initial (h : R) : E_n h 0%N = 0.
Proof.
rewrite /E_n /t_n mul0r /=.
by rewrite (ode_solution_initial solution) subrr normr0.
Qed.

Local Notation "'along' g" := (fun s : R => g s (x s)) (at level 10).

Local Lemma derivative_along_solution (t : R) (g : R -> R -> R) (g_t g_x : R) :
  t \in ode_interval problem ->
  is_diff (t, x t) (fun z : R * R => g z.1 z.2)
    (fun dz : R * R => g_t * dz.1 + g_x * dz.2) ->
  is_derive t 1 (along g)
    (g_t + g_x * f t (x t)).
Proof.
move=> ht g_diff.
have [dx dxE] : is_derive t 1 x (f t (x t)).
- apply: (ode_solution_derivative solution).
  exact: ht.
have dx' : is_diff t x (fun h => h * f t (x t)).
- apply: DiffDef.
  + apply/derivable1_diffP.
    exact: dx.
  + by rewrite deriv1E // derive1E dxE.
change (is_derive t 1 ((fun z : R * R => g z.1 z.2) \o (fun s => (s, x s)))
  (g_t + g_x * f t (x t))).
apply: is_derive_of_diff.
by rewrite /= mulr1 mul1r.
Qed.

Local Lemma f_solution_derivative (t : R) : t \in ode_interval problem ->
  is_derive t 1 (along f)
    (f_t t (x t) + f_x t (x t) * f t (x t)).
Proof.
move=> ht.
apply: derivative_along_solution.
- exact: ht.
- apply: (rk2_f_diff regularity).
  + apply: ode_interval_in_domain_t.
    exact: ht.
  + apply: (ode_solution_in_domain solution).
    exact: ht.
Qed.

Local Lemma f_t_solution_derivative (t : R) : t \in ode_interval problem ->
  is_derive t 1 (along f_t)
    (f_tt t (x t) + f_tx t (x t) * f t (x t)).
Proof.
move=> ht.
apply: derivative_along_solution.
- exact: ht.
- apply: (rk2_f_t_diff regularity).
  + apply: ode_interval_in_domain_t.
    exact: ht.
  + apply: (ode_solution_in_domain solution).
    exact: ht.
Qed.

Local Lemma f_x_solution_derivative (t : R) : t \in ode_interval problem ->
  is_derive t 1 (along f_x)
    (f_tx t (x t) + f_xx t (x t) * f t (x t)).
Proof.
move=> ht.
apply: derivative_along_solution.
- exact: ht.
- apply: (rk2_f_x_diff regularity).
  + apply: ode_interval_in_domain_t.
    exact: ht.
  + apply: (ode_solution_in_domain solution).
    exact: ht.
Qed.

Let acceleration (t : R) : R := f_t t (x t) + f t (x t) * f_x t (x t).

Let jerk (t : R) : R :=
  (f_tt t (x t) + f_tx t (x t) * f t (x t)) +
  (f t (x t) * (f_tx t (x t) + f_xx t (x t) * f t (x t)) +
   f_x t (x t) * acceleration t).

Local Lemma acceleration_derivative (t : R) : t \in ode_interval problem ->
  is_derive t 1 acceleration (jerk t).
Proof.
move=> ht.
apply: is_derive_eq.
- change acceleration with
    ((along f_t) + (along f) * (along f_x))%R.
  apply: is_deriveD.
  + apply: f_t_solution_derivative.
    exact: ht.
  + apply: is_deriveM.
    * apply: f_solution_derivative.
      exact: ht.
    * apply: f_x_solution_derivative.
      exact: ht.
- by rewrite /jerk /acceleration /= [f_x t (x t) * f t (x t)]mulrC.
Qed.

Local Lemma dft_along_bound : {in ode_interval problem, forall t : R,
  `|f_tt t (x t) + f_tx t (x t) * f t (x t)| <= M_dft}.
Proof.
move=> t ht.
have htf : t \in f_domain_t.
- apply: ode_interval_in_domain_t.
  exact: ht.
have hx : x t \in f_domain_x.
- apply: (ode_solution_in_domain solution).
  exact: ht.
apply: norm_sum_bound.
- apply: rk2_f_tt_bound.
  + exact: htf.
  + exact: hx.
- apply: norm_product_bound.
  + apply: rk2_f_tx_bound.
    * exact: htf.
    * exact: hx.
  + apply: rk2_f_bound.
    * exact: htf.
    * exact: hx.
Qed.

Local Lemma acceleration_bound : {in ode_interval problem, forall t : R, `|acceleration t| <= M_x2}.
Proof.
move=> t ht.
have htf : t \in f_domain_t.
- apply: ode_interval_in_domain_t.
  exact: ht.
have hx : x t \in f_domain_x.
- apply: (ode_solution_in_domain solution).
  exact: ht.
rewrite /acceleration.
apply: norm_sum_bound.
- apply: rk2_f_t_bound.
  + exact: ht.
  + exact: hx.
- apply: norm_product_bound.
  + apply: rk2_f_bound.
    * exact: htf.
    * exact: hx.
  + apply: rk2_f_x_bound.
    * exact: htf.
    * exact: hx.
Qed.

Local Lemma jerk_bound : {in ode_interval problem, forall t : R, `|jerk t| <= M_3}.
Proof.
move=> t ht.
have htf : t \in f_domain_t.
- apply: ode_interval_in_domain_t.
  exact: ht.
have hx : x t \in f_domain_x.
- apply: (ode_solution_in_domain solution).
  exact: ht.
have bf : `|f t (x t)| <= M_f.
- apply: rk2_f_bound.
  + exact: htf.
  + exact: hx.
have bx : `|f_x t (x t)| <= M_fx.
- apply: rk2_f_x_bound.
  + exact: htf.
  + exact: hx.
have bdfx : `|f_tx t (x t) + f_xx t (x t) * f t (x t)| <= M_ftx + M_fxx * M_f.
- apply: norm_sum_bound.
  + apply: rk2_f_tx_bound.
    * exact: htf.
    * exact: hx.
  + apply: norm_product_bound.
    * apply: rk2_f_xx_bound.
      -- exact: htf.
      -- exact: hx.
    * exact: bf.
rewrite /jerk.
apply: norm_sum_bound.
- apply: dft_along_bound.
  exact: ht.
- apply: norm_sum_bound.
  + apply: norm_product_bound.
    * exact: bf.
    * exact: bdfx.
  + apply: norm_product_bound.
    * exact: bx.
    * apply: acceleration_bound.
      exact: ht.
Qed.

Section Lipschitz.

Local Lemma lipschitz_of_derivative_bound_on_interval (g : R -> R) (M : R)
    (I : interval R) :
  {in I, forall s : R, derivable g s 1} ->
  {in I, forall s : R, `|g^`(1) s| <= M} ->
  {in I &, forall x1 x2 : R, `|g x1 - g x2| <= M * `|x1 - x2|}.
Proof.
move=> dg bg x1 x2 h1 h2.
have rem : `|g x1 - taylor_sum g 0 x2 x1| <= M / 1 * `|x1 - x2| ^+ 1.
- apply: rk2_taylor_bound.
  + exact: h2.
  + exact: h1.
  + move=> k.
    rewrite leqn0 => /eqP ->.
    exact: dg.
  + exact: bg.
by rewrite taylor_sum0 divr1 expr1 in rem.
Qed.

Local Lemma f_lipschitz (t x1 x2 : R) :
  t \in f_domain_t -> x1 \in f_domain_x -> x2 \in f_domain_x ->
  `|f t x1 - f t x2| <= M_fx * `|x1 - x2|.
Proof.
move=> ht hx hx2.
apply: lipschitz_of_derivative_bound_on_interval.
- move=> y hy.
  apply/ex_derive/f_is_derive_in_x.
  + exact: ht.
  + exact: hy.
- apply: rk2_f_x_bound.
  exact: ht.
- exact: hx.
- exact: hx2.
Qed.

Local Lemma f_t_lipschitz (t x1 x2 : R) :
  t \in f_domain_t -> x1 \in f_domain_x -> x2 \in f_domain_x ->
  `|f_t t x1 - f_t t x2| <= M_ftx * `|x1 - x2|.
Proof.
move=> ht hx hx2.
apply: lipschitz_of_derivative_bound_on_interval.
- move=> y hy.
  apply/ex_derive/f_t_is_derive_in_x.
  + exact: ht.
  + exact: hy.
- apply: rk2_f_tx_bound.
  exact: ht.
- exact: hx.
- exact: hx2.
Qed.

Local Lemma f_x_lipschitz (t x1 x2 : R) :
  t \in f_domain_t -> x1 \in f_domain_x -> x2 \in f_domain_x ->
  `|f_x t x1 - f_x t x2| <= M_fxx * `|x1 - x2|.
Proof.
move=> ht hx hx2.
apply: lipschitz_of_derivative_bound_on_interval.
- move=> y hy.
  apply/ex_derive/f_x_is_derive_in_x.
  + exact: ht.
  + exact: hy.
- apply: rk2_f_xx_bound.
  exact: ht.
- exact: hx.
- exact: hx2.
Qed.

Local Lemma Phi_lipschitz (h t x1 x2 : R) :
  0 <= h -> h <= T -> t \in f_domain_t ->
  x1 \in f_domain_x -> x2 \in f_domain_x ->
  `|Phi h t x1 - Phi h t x2| <= L * `|x1 - x2|.
Proof.
move=> h0 hT ht h1 h2.
pose dist := `|x1 - x2|.
pose accel := fun y : R => f_t t y + f t y * f_x t y.
have bf : `|f t x1 - f t x2| <= M_fx * dist.
- apply: f_lipschitz.
  + exact: ht.
  + exact: h1.
  + exact: h2.
have bt : `|f_t t x1 - f_t t x2| <= M_ftx * dist.
- apply: f_t_lipschitz.
  + exact: ht.
  + exact: h1.
  + exact: h2.
have bx : `|f_x t x1 - f_x t x2| <= M_fxx * dist.
- apply: f_x_lipschitz.
  + exact: ht.
  + exact: h1.
  + exact: h2.
have bprod1 : `|f_x t x1 * (f t x1 - f t x2)| <= M_fx * (M_fx * dist).
- apply: norm_product_bound.
  + apply: rk2_f_x_bound.
    * exact: ht.
    * exact: h1.
  + exact: bf.
have bprod2 : `|f t x2 * (f_x t x1 - f_x t x2)| <= M_f * (M_fxx * dist).
- apply: norm_product_bound.
  + apply: rk2_f_bound.
    * exact: ht.
    * exact: h2.
  + exact: bx.
have bd : `|accel x1 - accel x2| <=
    (M_ftx + M_fx ^+ 2 + M_f * M_fxx) * dist.
- pose delta_ft := f_t t x1 - f_t t x2.
  pose f_x_delta_f := f_x t x1 * (f t x1 - f t x2).
  pose f_delta_fx := f t x2 * (f_x t x1 - f_x t x2).
  have decompose : accel x1 - accel x2 =
      delta_ft + f_x_delta_f + f_delta_fx.
  + rewrite /accel /delta_ft /f_x_delta_f /f_delta_fx.
    by ring.
  rewrite decompose.
  rewrite (_ : (M_ftx + M_fx ^+ 2 + M_f * M_fxx) * dist =
      M_ftx * dist + M_fx * (M_fx * dist) + M_f * (M_fxx * dist)).
  + by ring.
  apply: norm_sum_bound.
  + apply: norm_sum_bound.
    * exact: bt.
    * exact: bprod1.
  + exact: bprod2.
have half0 : 0 <= h / 2.
- by lra.
have halfT : h / 2 <= T / 2.
- by lra.
have scale : h / 2 * `|accel x1 - accel x2| <=
    T / 2 * ((M_ftx + M_fx ^+ 2 + M_f * M_fxx) * dist).
- apply: ler_pM.
  + exact: half0.
  + exact: normr_ge0.
  + exact: halfT.
  + exact: bd.
rewrite /Phi.
rewrite opprD addrACA -mulrBr.
apply: le_trans.
- exact: ler_normD.
- rewrite normrM [`|h / 2|]ger0_norm //.
  rewrite /accel /dist in scale.
  rewrite /dist in bf.
  have enlarge : Phi_constant * `|x1 - x2| <= L * `|x1 - x2|.
  + apply: ler_wpM2r.
    * exact: normr_ge0.
    * exact: ler_norm.
  rewrite /Phi_constant in enlarge.
  by lra.
Qed.

End Lipschitz.

Section AtStage.

Context (h : R) (n : nat).
Let t : R := t_n h n.
Context (hpos : 0 < h) (endT : t + h <= T).

Local Lemma step_time_ge0 : 0 <= t.
Proof.
apply: mulr_ge0.
- exact: ler0n.
- apply: ltW.
  exact: hpos.
Qed.

Local Lemma step_in_ode_interval : {subset `[t, t + h]%R <= ode_interval problem}.
Proof.
apply: subitvP.
have step_in_segment : (`[t, t + h] <= `[0, T])%O.
- by rewrite subitvE !bnd_simp step_time_ge0 endT.
apply: le_trans.
- exact: step_in_segment.
- move: (ode_zero_in_interval problem) T_in_interval.
  case: (ode_interval problem) => l u.
  rewrite !itv_boundlr => /andP [l0 _] /andP [_ Tu].
  by rewrite subitvE l0 Tu.
Qed.

Local Lemma step_start_in_interval : t \in ode_interval problem.
Proof.
apply: step_in_ode_interval.
rewrite in_itv /= lexx /=.
move: hpos.
by lra.
Qed.

Local Lemma step_start_in_f_domain_t : t \in f_domain_t.
Proof.
apply: ode_interval_in_domain_t.
exact: step_start_in_interval.
Qed.

(* Differentiate the quadratic in its center, holding the endpoint b fixed. *)
Local Lemma quadratic_center_derivative (u v a : R -> R) (s b j : R) :
  is_derive s 1 u (v s) -> is_derive s 1 v (a s) -> is_derive s 1 a j ->
  is_derive s 1 (u + (cst b - id) * v + (cst b - id)^+2 * cst (2^-1 : R) * a)
    ((b - s)^+2 / 2 * j).
Proof.
move=> du dv da.
apply: is_derive_eq.
rewrite !fctE /GRing.scale /=.
by field.
Qed.

(* Taylor's quadratic evaluated at the step endpoint as its center s varies. *)
Local Lemma exact_Phi_remainder :
  `|x (t + h) - (x t + h * Phi h t (x t))| <= M_3 / 6 * h ^+ 3.
Proof.
pose b := t + h.
pose velocity := along f.
pose poly := (x + (cst b - id) * velocity +
    (cst b - id)^+2 * cst (2^-1 : R) * acceleration)%R.
have dpoly (s : R) : s \in ode_interval problem ->
    is_derive s 1 poly ((b - s)^+2 / 2 * jerk s).
- move=> hs.
  rewrite /poly.
  apply: quadratic_center_derivative.
  + apply: (ode_solution_derivative solution).
    exact: hs.
  + rewrite /acceleration [f s (x s) * f_x s (x s)]mulrC.
    apply: f_solution_derivative.
    exact: hs.
  + apply: acceleration_derivative.
    exact: hs.
(* Its derivative is the weight multiplying jerk in dpoly. *)
pose weight_primitive := - ((cst b - id)^+3 * cst (6^-1 : R)).
pose weight := fun s : R => (b - s)^+2 / 2.
pose weighted_jerk := fun s : R => weight s * jerk s.
have dweight (s : R) : is_derive s 1 weight_primitive (weight s).
- rewrite /weight_primitive /weight.
  apply: is_derive_eq.
  rewrite !fctE /GRing.scale /=.
  by field.
have weight_nz (s : R) : s \in `]t, b[%R -> weight s != 0.
- rewrite in_itv /= => /andP [_ sb].
  rewrite /weight mulf_eq0 invr_eq0 pnatr_eq0 orbF expf_eq0 /=.
  by rewrite subr_eq0 gt_eqF.
have [xi hxi ratio] : exists2 xi : R, xi \in `]t, b[%R &
    weighted_jerk xi / weight xi =
      (poly b - poly t) / (weight_primitive b - weight_primitive t).
- apply cauchy_MVT.
  + by rewrite /b ltrDl.
  + apply: derivable_within_continuous.
    move=> s /step_in_ode_interval /dpoly [ds _].
    exact: ds.
  + apply: derivable_within_continuous.
    move=> s _.
    have [ds _] : is_derive s 1 weight_primitive (weight s).
    * exact: dweight.
    exact: ds.
  + move=> s hs.
    apply: dpoly.
    apply: step_in_ode_interval.
    apply: subset_itv_oo_cc.
    exact: hs.
  + move=> s _.
    exact: dweight.
  + exact: weight_nz.
have weight_step : weight_primitive b - weight_primitive t = h ^+ 3 / 6.
- rewrite /weight_primitive !fctE /b /=.
  by field.
have step_nz : h ^+ 3 / 6 != 0.
- by rewrite mulf_eq0 invr_eq0 pnatr_eq0 orbF expf_eq0 /= gt_eqF.
rewrite /weighted_jerk mulrAC divff ?weight_nz // mul1r weight_step in ratio.
have rem : poly b - poly t = jerk xi * (h ^+ 3 / 6).
- by rewrite ratio divfK.
have at_end : poly b = x b.
- rewrite /poly !fctE /= subrr.
  by ring.
have at_start : poly t = x t + h * Phi h t (x t).
- rewrite /poly !fctE /velocity /acceleration /Phi /b /=.
  by field.
rewrite at_end at_start in rem.
have bj : `|jerk xi| <= M_3.
- apply: jerk_bound.
  apply: step_in_ode_interval.
  apply: subset_itv_oo_cc.
  exact: hxi.
have h3_ge0 : 0 <= h ^+ 3.
- apply: exprn_ge0.
  apply: ltW.
  exact: hpos.
rewrite rem normrM [`|h ^+ 3 / 6|]ger0_norm.
- by lra.
by nra.
Qed.

Let X : R := X_n h n.
Context (hX : X \in f_domain_x).
Context (hK2 : K_2_in_domain h t X).

Local Lemma f_derivable_in_t (s y : R) (k : nat) :
  s \in f_domain_t -> y \in f_domain_x -> (k <= 1)%N ->
  derivable (fun r => f r y)^`(k) s 1.
Proof.
move=> hs hy.
case: k => [|[|k]] // _.
- apply/ex_derive/f_is_derive_in_t.
  + exact: hs.
  + exact: hy.
- apply/ex_derive/f_t_is_derive_in_t.
  + exact: hs.
  + exact: hy.
Qed.

Local Lemma f_derivable_in_x (s y : R) (k : nat) :
  s \in f_domain_t -> y \in f_domain_x -> (k <= 1)%N ->
  derivable (f s)^`(k) y 1.
Proof.
move=> hs hy.
case: k => [|[|k]] // _.
- apply/ex_derive/f_is_derive_in_x.
  + exact: hs.
  + exact: hy.
- apply/ex_derive/f_x_is_derive_in_x.
  + exact: hs.
  + exact: hy.
Qed.

(* Taylor-expand K_2 in time, then in the state, with K_1 fixed. *)
Local Lemma K_2_taylor_remainder :
  `|K_2 h t X - (K_1 t X + f_t t X * (p * h) +
    K_1 t X * f_x t X * (q * h))| <= M_K2 * h ^+ 2.
Proof.
move: hK2 => [hend hw].
pose dt := p * h.
pose dq := q * h.
pose dx := dq * K_1 t X.
pose w := X + dx.
rewrite -/dq -/dx -/w in hw.
pose time_slice := fun s : R => f s w.
have et : `|time_slice (t + dt) - taylor_sum time_slice 1 t (t + dt)| <=
    M_ftt / 2 * `|t + dt - t| ^+ 2.
- apply: rk2_taylor_bound.
  + exact: step_start_in_f_domain_t.
  + exact: hend.
  + move=> k hk s hs.
    apply: f_derivable_in_t.
    * exact: hs.
    * exact: hw.
    * exact: hk.
  + move=> s hs.
    apply: rk2_f_tt_bound.
    * exact: hs.
    * exact: hw.
rewrite taylor_linear in et.
rewrite /time_slice in et.
rewrite addrAC subrr add0r in et.
have dw : w - X = dx.
- by rewrite /w addrAC subrr add0r.
have ex : `|f t w - taylor_sum (f t) 1 X w| <= M_fxx / 2 * `|w - X| ^+ 2.
- apply: rk2_taylor_bound.
  + exact: hX.
  + exact: hw.
  + move=> k hk y hy.
    apply: f_derivable_in_x.
    * exact: step_start_in_f_domain_t.
    * exact: hy.
    * exact: hk.
  + apply: rk2_f_xx_bound.
    exact: step_start_in_f_domain_t.
rewrite taylor_linear in ex.
rewrite dw in ex.
have em : `|f_t t w - f_t t X| <= M_ftx * `|w - X|.
- apply: f_t_lipschitz.
  + exact: step_start_in_f_domain_t.
  + exact: hw.
  + exact: hX.
rewrite dw in em.
have K_1_bound : `|K_1 t X| <= M_f.
- apply: rk2_f_bound.
  + exact: step_start_in_f_domain_t.
  + exact: hX.
have dx_bound : `|dx| <= `|dq| * M_f.
- apply: norm_product_bound.
  + exact: lexx.
  + exact: K_1_bound.
have hxx : 0 <= M_fxx.
- apply: norm_bound_ge0.
  apply: rk2_f_xx_bound.
  + exact: step_start_in_f_domain_t.
  + exact: hX.
have htx : 0 <= M_ftx.
- apply: norm_bound_ge0.
  apply: rk2_f_tx_bound.
  + exact: step_start_in_f_domain_t.
  + exact: hX.
have ex' : `|f t w - (K_1 t X + f_x t X * dx)| <= M_fxx / 2 * (`|dq| * M_f) ^+ 2.
- apply: le_trans.
  + exact: ex.
  + apply: ler_wpM2l.
    * by lra.
    * apply: lerXn2r.
      -- exact: normr_ge0.
      -- apply: norm_bound_ge0.
         exact: dx_bound.
      -- exact: dx_bound.
have em' : `|(f_t t w - f_t t X) * dt| <= M_ftx * (`|dq| * M_f) * `|dt|.
- apply: norm_product_bound.
  + by nra.
  + exact: lexx.
rewrite real_normK in et.
- exact: num_real.
have /ler_normlP [t_taylor_lo t_taylor_hi] :
    `|f (t + dt) w - (f t w + f_t t w * dt)| <= M_ftt / 2 * dt ^+ 2.
- exact: et.
move/ler_normlP: ex' => [x_taylor_lo x_taylor_hi].
move/ler_normlP: em' => [mixed_lo mixed_hi].
have remainder_sum : M_ftt / 2 * dt ^+ 2 + M_fxx / 2 * (`|dq| * M_f) ^+ 2 +
    M_ftx * (`|dq| * M_f) * `|dt| = M_K2 * h ^+ 2.
- rewrite /dt /dq /M_K2.
  rewrite !normrM [`|h|]gtr0_norm //.
  rewrite -[q ^+ 2]real_normK.
  + exact: num_real.
  by ring.
rewrite /K_2 -/dt -/dq -/dx -/w -remainder_sum.
rewrite /dx in x_taylor_lo x_taylor_hi.
rewrite ler_norml.
by lra.
Qed.

(* The order conditions give the same linear term in alpha * K_1 + beta * K_2 and Phi. *)
Local Lemma lemma1_Phi_K_1_K_2 :
  `|alpha * K_1 t X + beta * K_2 h t X - Phi h t X| <=
    `|beta| * (M_K2 * h ^+ 2).
Proof.
pose K_1 := K_1 t X.
pose K_2 := K_2 h t X.
pose linear_K2 := K_1 + f_t t X * (p * h) + K_1 * f_x t X * (q * h).
have match_Phi : alpha * K_1 + beta * linear_K2 = Phi h t X.
- change (alpha * K_1 + beta * linear_K2 =
      K_1 + h / 2 * (f_t t X + K_1 * f_x t X)).
  rewrite /linear_K2.
  rewrite (_ : alpha * K_1 + beta * (K_1 + f_t t X * (p * h) +
    K_1 * f_x t X * (q * h)) =
    (alpha + beta) * K_1 + h * ((beta * p) * f_t t X +
    (beta * q) * (K_1 * f_x t X))).
  + by ring.
  rewrite rk2_weights_sum rk2_order_t rk2_order_x.
  by field.
rewrite -/K_1 -/K_2 -match_Phi.
rewrite opprD addrACA subrr add0r -mulrBr.
rewrite normrM.
apply: ler_wpM2l.
- exact: normr_ge0.
- exact: K_2_taylor_remainder.
Qed.

Local Lemma numerical_Phi_remainder :
  `|rk2_step h t X - (X + h * Phi h t X)| <=
    (`|beta| * M_K2) * h ^+ 3.
Proof.
rewrite /rk2_step.
rewrite opprD addrACA subrr add0r -mulrBr.
rewrite normrM [`|h|]gtr0_norm //.
rewrite (_ : (`|beta| * M_K2) * h ^+ 3 =
             h * (`|beta| * (M_K2 * h ^+ 2))).
- by ring.
apply: ler_wpM2l.
- apply: ltW.
  exact: hpos.
- exact: lemma1_Phi_K_1_K_2.
Qed.

(* Subtract the two expansions and apply the Lipschitz bound for Phi. *)
Local Lemma E_n_step :
  `|x (t + h) - rk2_step h t X| <=
    (1 + h * L) * `|x t - X| + K * h ^+ 3.
Proof.
move/ler_normlP: exact_Phi_remainder => [exact_lo exact_hi].
move/ler_normlP: numerical_Phi_remainder => [num_lo num_hi].
have /ler_normlP [phi_lo phi_hi] :
    `|Phi h t (x t) - Phi h t X| <= L * `|x t - X|.
- apply: Phi_lipschitz.
  + apply: ltW.
    exact: hpos.
  + move: step_time_ge0 endT.
    by lra.
  + exact: step_start_in_f_domain_t.
  + apply: (ode_solution_in_domain solution).
    exact: step_start_in_interval.
  + exact: hX.
have /ler_normlP [error_lo error_hi] : `|x t - X| <= `|x t - X|.
- exact: lexx.
have cubic_bound : (M_3 / 6 + `|beta| * M_K2) * h ^+ 3 <= K * h ^+ 3.
- apply: ler_wpM2r.
  + apply: exprn_ge0.
    apply: ltW.
    exact: hpos.
  + exact: ler_norm.
apply/ler_normlP.
split.
- move: hpos.
  by nra.
- move: hpos.
  by nra.
Qed.

Local Lemma E_n_recurrence :
  E_n h n.+1 <= (1 + h * L) * E_n h n + K * h ^+ 3.
Proof.
rewrite /E_n t_nS.
exact: E_n_step.
Qed.

End AtStage.

Lemma rk2_error_radius_spec :
  let C := rk2_error_radius in
  0 <= C /\ error_bound x C.
Proof.
split.
- apply: mulr_ge0.
  + rewrite /rk2_growth_factor.
    case: ifP => _.
    * apply: ltW.
      exact: T_pos.
    * apply: divr_ge0.
      -- rewrite subr_ge0 -expR0 ler_expR.
         apply: mulr_ge0.
         ++ exact: normr_ge0.
         ++ apply: ltW.
            exact: T_pos.
      -- exact: normr_ge0.
  + exact: normr_ge0.
- move=> h n hpos endT states stages.
  change (E_n h n <= rk2_error_radius * h ^+ 2).
  rewrite /rk2_error_radius.
  apply: E_n_exp_bound.
  + exact: hpos.
  + exact: normr_ge0.
  + exact: normr_ge0.
  + exact: endT.
  + exact: E_n_initial.
  + move=> i hin.
    have hX : X_n h i \in f_domain_x.
    * case: i hin => [|i] hin.
      -- exact: ode_x_0_in_domain.
      -- apply: states.
         by rewrite ltn0Sn hin.
    have grid_le : t_n h i.+1 <= t_n h n.
    * rewrite /t_n ler_pM2r //.
      by rewrite ler_nat.
    apply: E_n_recurrence.
    * exact: hpos.
    * rewrite -t_nS.
      apply: le_trans.
      -- exact: grid_le.
      -- exact: endT.
    * exact: hX.
    * apply: stages.
      exact: hin.
Qed.

End ErrorForSolution.

Lemma rk2_global_error :
  exists2 x : R -> R, ode_solution problem x &
    exists2 C : R, 0 <= C & error_bound x C.
Proof.
case: (ode_solution_exists problem) => x solution.
exists x.
- exact: solution.
- have [C_ge0 C_bound] : let C := rk2_error_radius in
      0 <= C /\ error_bound x C.
  + apply: rk2_error_radius_spec.
    exact: solution.
  exists rk2_error_radius.
  + exact: C_ge0.
  + exact: C_bound.
Qed.

End RK2.
