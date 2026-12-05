From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive realfun landau.
From mathcomp Require Import ring_tactic field_tactic arithmetic_tactic zify.

Require Import taylor_poly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section taylor_theorem.
Context (R : realType) (f : R -> R) (a : R).

(* T_{d;n}(x) = sum_{j=0}^n f^{(d+j)}(a) (x-a)^j / j!. *)
Local Notation "'T_' '(' d ';' n ')'" := (taylor_sum (f^`(d)) n a).

(* R_{d;n}(x) = f^{(d)}(x) - T_{d;n}(x), P_n(x) = (x-a)^n. *)
Local Notation "'R_' '(' d ';' n ')'" := (f^`(d) - T_(d; n)).
Local Notation "'P_' '(' n ')'" := ((id - cst a)^+n).

(* h_{d;n}(x) = R_{d;n}(x) / P_n(x). *)
Local Definition taylor_remainder_peano (d n : nat) (x : R) : R :=
  R_(d; n) x / P_(n) x.
Local Notation "'h_' '(' d ';' n ')'" := (taylor_remainder_peano d n).

(* T'_{d;n+1}(x) = T_{d+1;n}(x), hence R'_{d;n+1}(x) = R_{d+1;n}(x). *)
Local Lemma is_derive_taylor_remainderS (d n : nat) (x : R) :
  derivable (f^`(d)) x 1 -> is_derive x 1 R_(d; n.+1) (R_(d.+1; n) x).
Proof.
move=> df.
apply: DeriveDef.
- apply: derivableB.
  + exact: df.
  + exact: taylor_sum_derivable.
- rewrite deriveB //.
  by rewrite !fctE -derive1E -derive1nS derive_taylor_sumS -derive1nS.
Qed.

(* T_{d;n}(a) = f^{(d)}(a), so R_{d;n}(a) = 0. *)
Local Lemma taylor_remainder_center (d n : nat) : R_(d; n) a = 0.
Proof. by rewrite !fctE taylor_sum_center subrr. Qed.

(* As h -> 0, (f^{(d)}(a+h) - f^{(d)}(a)) / h -> f^{(d+1)}(a). *)
Local Lemma cvg_iterated_derive_increment (d : nat) :
  derivable (f^`(d)) a 1 ->
  (f^`(d) (a + h) - f^`(d) a) / h @[h --> (0 : R)^'] --> f^`(d.+1) a.
Proof.
move=> df.
rewrite derive1nS derive1E.
rewrite (_ : (fun h : R => (f^`(d) (a + h) - f^`(d) a) / h) =
  (fun h : R => h^-1 *: ((f^`(d) \o shift a) (h *: 1) - f^`(d) a))).
- apply: eq_fun.
  move=> h.
  rewrite /comp /shift.
  rewrite scaler1.
  rewrite [h + a]addrC.
  rewrite /GRing.scale /=.
  by rewrite mulrC.
exact: df.
Qed.

(* Substitute h = x-a in the difference quotient. *)
Local Lemma cvg_iterated_derive (d : nat) :
  derivable (f^`(d)) a 1 ->
  (f^`(d) x - f^`(d) a) / (x - a) @[x --> a^'] --> f^`(d.+1) a.
Proof.
move=> df.
rewrite (_ : (fun x : R => (f^`(d) x - f^`(d) a) / (x - a)) =
  (fun h : R => (f^`(d) (a + h) - f^`(d) a) / h) \o (fun x : R => x - a)).
- apply: eq_fun.
  move=> x.
  by rewrite /comp subrKC.
have shift_cvgr : x - a @[x --> a^'] --> (0 : R)^'.
- rewrite /dnbhs.
  apply/cvg_to_withinP.
  split.
  + rewrite -(subrr a).
    apply: cvgB.
    * exact: nbhs_dnbhs.
    * exact: cvg_cst.
  + change (\forall x \near a^', x - a != 0).
    rewrite /dnbhs near_withinE.
    apply: nearW.
    move=> x.
    by rewrite subr_eq0.
apply: cvg_comp.
- exact: shift_cvgr.
- apply: cvg_iterated_derive_increment.
  exact: df.
Qed.

(* h_{d;1}(x) is the difference quotient minus f^{(d+1)}(a). *)
Local Lemma taylor_remainder_peano1E (d : nat) (x : R) :
  x != a ->
  h_(d; 1) x = (f^`(d) x - f^`(d) a) / (x - a) - f^`(d.+1) a.
Proof.
move=> xa.
have sub_neq : x - a != 0.
- by rewrite subr_eq0.
rewrite /taylor_remainder_peano !fctE.
rewrite taylor_sumS taylor_sum0.
rewrite /taylor_term !fctE.
rewrite derive1n1 -derive1nS.
rewrite factS fact0 /=.
rewrite !expr1.
by field.
Qed.

(* Apply L'Hopital to R_{d;i+1} / P_{i+1}. The quotient of derivatives is

   R_{d+1;i}(x)       h_{d+1;i}(x)
   ---------------- = ------------.
   (i+1) (x-a)^i          i+1
*)
Local Lemma lhopital_taylor_remainder (d i : nat) :
  (\forall x \near a, derivable (f^`(d)) x 1) ->
  i.+1%:R^-1 * h_(d.+1; i) x @[x --> a^'] --> 0 ->
  h_(d; i.+1) x @[x --> a^'] --> 0.
Proof.
move=> df derivative_quotient_cvg.
move/nbhs_normP: df => [r /= r_pos df_ball].
pose I := (`]a - r, a + r[%R).
have a_in : a \in I.
- rewrite /I in_itv /=.
  by lra.
have df_itv (x : R) : x \in I -> derivable (f^`(d)) x 1.
- move=> x_in.
  apply: df_ball.
  rewrite /ball_ /= ltr_distlC.
  move: x_in.
  by rewrite /I in_itv /=.
have deriv_R (x : R) : x \in [set` I] `\ a ->
    is_derive x 1 R_(d; i.+1) (R_(d.+1; i) x).
- rewrite inE.
  move=> [x_in _].
  apply: is_derive_taylor_remainderS.
  exact: df_itv.
pose dP (x : R) := i.+1%:R * (x - a)^+i.
have deriv_P (x : R) : x \in [set` I] `\ a -> is_derive x 1 P_(i.+1) (dP x).
- move=> _.
  rewrite /dP.
  apply: is_derive_eq.
  by rewrite !fctE subr0 scaler1.
rewrite /taylor_remainder_peano.
apply: lhopital.
- exact: a_in.
(* R_{d;i+1}(x) -> R_{d;i+1}(a) = 0. *)
- rewrite -[X in _ --> X](taylor_remainder_center d i.+1).
  apply: differentiable_continuous.
  apply/derivable1_diffP.
  apply: ex_derive.
  apply: is_derive_taylor_remainderS.
  exact: df_itv.
(* P_{i+1}(x) -> P_{i+1}(a) = 0. *)
- have P_center : P_(i.+1) a = 0.
  + by rewrite !fctE subrr expr0n.
  rewrite -[X in _ --> X]P_center.
  apply: differentiable_continuous.
  apply/derivable1_diffP.
  by apply: ex_derive.
(* P'_{i+1}(x) <> 0 when x <> a. *)
- move=> x.
  rewrite inE.
  move=> [_ xa].
  rewrite /dP.
  apply: mulf_neq0.
  + by rewrite pnatr_eq0.
  + apply: expf_neq0.
    rewrite subr_eq0.
    apply/eqP.
    exact: xa.
- rewrite (_ :
      (fun x : R => R_(d.+1; i) x / dP x) =
      (fun x : R => i.+1%:R^-1 * h_(d.+1; i) x)).
  + apply: eq_fun.
    move=> x.
    rewrite /dP /taylor_remainder_peano !fctE invfM.
    by ring.
  exact: derivative_quotient_cvg.
Qed.

(* f^{(k-1)} is differentiable at a, and lower derivatives are
   differentiable near a. *)
Context (k : nat).
Context (k_gt0 : (0 < k)%N).
Context (F_Derivable : derivable (f^`(k.-1)) a 1).
Context (F_Derivable_Near : forall (d : nat), (d < k.-1)%N ->
  \forall x \near a, derivable f^`(d) x 1).

(* Induction on i for 1 <= i <= k.
   The remainder h_{k-i;i} has derivative order k-i and degree i. *)
Local Lemma cvg_taylor_remainder_peano (i : nat) :
  (0 < i <= k)%N -> h_(k - i; i) x @[x --> a^'] --> 0.
Proof.
elim: i => [|i IH].
- by [].
move=> /andP [_ iS_le_k].
case: i IH iS_le_k => [|i] IH iS_le_k.
(* i = 1: h_{k-1;1}(x) is the difference quotient minus f^{(k)}(a).
   The two terms have the same limit. *)
- rewrite subn1.
  pose Q (x : R) := (f^`(k.-1) x - f^`(k.-1) a) / (x - a) - f^`(k.-1.+1) a.
  rewrite (_ : h_(k.-1; 1) @ a^' = Q @ a^').
  + apply: near_eq_cvg_eq.
    rewrite /dnbhs near_withinE.
    apply: nearW.
    move=> x xa.
    exact: taylor_remainder_peano1E.
  rewrite /Q -[X in _ --> X](subrr (f^`(k.-1.+1) a)).
  apply: cvgB.
  + apply: cvg_iterated_derive.
    exact: F_Derivable.
  + exact: cvg_cst.
(* Degree i+2: set d = k-(i+2), so d+1 = k-(i+1).
   L'Hopital gives the limit of h_{d+1;i+1}(x) / (i+2), which is 0 by IH. *)
- apply: lhopital_taylor_remainder.
  + apply: F_Derivable_Near.
    by lia.
  + apply: cvgM0.
    * exact: cvg_cst.
    * rewrite subnSK //.
      apply: IH.
      rewrite ltn0Sn /=.
      apply: ltnW.
      exact: iS_le_k.
Qed.

(* At i = k, h_{k-i;i} = h_{0;k}, including h_{0;k}(a) = 0. *)
Theorem taylor_theorem :
    (f x - taylor_sum f k a x) / (x - a)^+k @[x --> a] --> 0.
Proof.
rewrite (_ : (fun x : R => (f x - taylor_sum f k a x) / (x - a)^+k) = h_(0; k)).
- apply: eq_fun.
  move=> x.
  by rewrite /taylor_remainder_peano !fctE.
have h_center : h_(0; k) a = 0.
- by rewrite /taylor_remainder_peano taylor_remainder_center mul0r.
rewrite -[X in _ --> X]h_center.
apply/continuous_withinNx.
rewrite h_center.
have remainder_cvg : h_(k - k; k) x @[x --> a^'] --> 0.
- apply: cvg_taylor_remainder_peano.
  by rewrite k_gt0 leqnn.
rewrite subnn in remainder_cvg.
exact: remainder_cvg.
Qed.

End taylor_theorem.

(* The degree-(n+1) Peano remainder bounds the error after degree n near a. *)
Lemma taylor_expansion (R : realType) (f : R -> R) (n : nat) (a : R) :
  derivable (f^`(n)) a 1 ->
  (forall d : nat, (d < n)%N -> \forall x \near a, derivable (f^`(d)) x 1) ->
  (fun x => f x - taylor_sum f n a x) =O_ (nbhs a) (fun x => (x - a)^+n.+1).
Proof.
move=> df df_near.
have peano : (f x - taylor_sum f n.+1 a x) / (x - a)^+n.+1 @[x --> a] --> 0.
- apply: taylor_theorem.
  + by [].
  + exact: df.
  + exact: df_near.
move/cvgrPdistC_le: peano => quotient_close.
have near_bound : \forall x \near a,
    `|(f x - taylor_sum f n.+1 a x) / (x - a)^+n.+1 - 0| <= 1.
- apply: quotient_close.
  exact: ltr01.
pose c := f^`(n.+1) a / n.+1`!%:R.
apply/eqO_exP.
exists (1 + `|c|).
- have c_ge0 : 0 <= `|c|.
  + exact: normr_ge0.
  by lra.
move: near_bound.
apply: filterS.
move=> x /= quotient_bound.
rewrite normrX.
case: (eqVneq x a) => [-> | xa].
- rewrite taylor_sum_center.
  by rewrite !subrr normr0 expr0n mulr0.
- have remainder_bound : `|f x - taylor_sum f n.+1 a x| <= `|x - a|^+n.+1.
  + rewrite subr0 normf_div normrX in quotient_bound.
    rewrite ler_pdivrMr in quotient_bound.
    * by rewrite exprn_gt0 // normr_gt0 subr_eq0.
    by rewrite mul1r in quotient_bound.
  rewrite (_ : f x - taylor_sum f n a x =
      (f x - taylor_sum f n.+1 a x) + c * (x - a)^+n.+1).
  + rewrite taylor_sumS.
    rewrite /taylor_term !fctE /c.
    by ring.
  apply: le_trans.
  + exact: ler_normD.
  + rewrite normrM normrX.
    rewrite mulrDl mul1r.
    by rewrite lerD2r.
Qed.
