(* Taylor polynomials:
   1. Terms, sums and evaluation at the center
   2. Linear and quadratic expansions
   3. Derivatives of terms and sums
   4. Segments for interval remainders and expansions along a line *)

From mathcomp Require Import boot order ssralg ssrnum interval interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive.
From mathcomp Require Import field_tactic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(* Keep the function expression for differentiation. Use taylor_termE
   to evaluate the coefficient and power at a point. *)
Definition taylor_term (R : realType) (W : normedModType R) (f : R -> W)
    (i : nat) (a : R) : R -> W :=
  fun x : R => (cst i`!%:R^-1 * (id - cst a)^+i) x *: cst (f^`(i) a) x.

(* Include terms of orders 0 through n, so degree zero gives f(a). *)
Definition taylor_sum (R : realType) (W : normedModType R) (f : R -> W)
    (n : nat) (a : R) : R -> W :=
  \sum_(i < n.+1) taylor_term f i a.

Section taylor_polynomial.
Context (R : realType) (W : normedModType R) (f : R -> W) (a : R).

Lemma taylor_termE (i : nat) (x : R) :
  taylor_term f i a x = (i`!%:R^-1 * (x - a)^+i) *: f^`(i) a.
Proof.
by rewrite /taylor_term !fctE.
Qed.

Lemma taylor_sumE (n : nat) (x : R) :
  taylor_sum f n a x = \sum_(i < n.+1) taylor_term f i a x.
Proof.
by rewrite /taylor_sum fct_sumE.
Qed.

(* Vanishing derivatives through order n at a make the whole polynomial zero. *)
Lemma taylor_sum_zero (n : nat) (x : R) :
  (forall i : nat, (i <= n)%N -> f^`(i) a = 0) ->
  taylor_sum f n a x = 0.
Proof.
move=> deriv_zero.
rewrite taylor_sumE.
apply: big1.
move=> i _.
rewrite taylor_termE deriv_zero.
- by rewrite -ltnS.
by rewrite scaler0.
Qed.

(* Only the evaluation point varies, so f need not be differentiable here. *)
Lemma taylor_term_derivable (n : nat) (x : R) :
  derivable (taylor_term f n a) x 1.
Proof.
rewrite /taylor_term.
by apply: ex_derive.
Qed.

Lemma taylor_sum_derivable (n : nat) (x : R) :
  derivable (taylor_sum f n a) x 1.
Proof.
apply: derivable_sum.
move=> i.
exact: taylor_term_derivable.
Qed.

Lemma taylor_term0 (x : R) : taylor_term f 0 a x = f a.
Proof.
rewrite taylor_termE.
rewrite derive1n0.
rewrite fact0 expr0.
by rewrite invr1 mulr1 scale1r.
Qed.

Lemma taylor_sum0 (x : R) : taylor_sum f 0 a x = f a.
Proof.
rewrite taylor_sumE big_ord1.
exact: taylor_term0.
Qed.

Lemma taylor_term_centerS (n : nat) : taylor_term f n.+1 a a = 0.
Proof.
rewrite taylor_termE.
rewrite subrr expr0n /=.
by rewrite mulr0 scale0r.
Qed.

Lemma taylor_sumS (n : nat) (x : R) :
  taylor_sum f n.+1 a x = taylor_sum f n a x + taylor_term f n.+1 a x.
Proof.
by rewrite /taylor_sum big_ord_recr.
Qed.

Lemma taylor_sum_center (n : nat) : taylor_sum f n a a = f a.
Proof.
elim: n.
- exact: taylor_sum0.
- move=> n IH.
  rewrite taylor_sumS.
  rewrite IH.
  by rewrite taylor_term_centerS addr0.
Qed.

Lemma taylor_linear (delta : R) :
  taylor_sum f 1 a (a + delta) = f a + delta *: f^`(1) a.
Proof.
rewrite taylor_sumS taylor_sum0.
rewrite taylor_termE.
congr (_ + _).
congr (_ *: _).
rewrite expr1 (_ : 1`! = 1%N) //.
by field.
Qed.

(* Use the endpoint form when a remainder estimate already fixes x. *)
Lemma taylor_linearE (x : R) :
  taylor_sum f 1 a x = f a + (x - a) *: f^`(1) a.
Proof.
have linear := taylor_linear (x - a).
by rewrite subrKC in linear.
Qed.

Lemma taylor_quadratic (delta : R) :
  taylor_sum f 2 a (a + delta) =
    f a + delta *: f^`(1) a + (delta ^+ 2 / 2) *: f^`(2) a.
Proof.
rewrite taylor_sumS taylor_linear.
rewrite taylor_termE.
congr (_ + _).
congr (_ *: _).
rewrite (_ : 2`! = 2%N) //.
by field.
Qed.

Lemma derive_taylor_term0 (x : R) : 'D_1 (taylor_term f 0 a) x = 0.
Proof.
rewrite (_ : taylor_term f 0 a = cst (f a)).
- apply: eq_fun.
  move=> x'.
  exact: taylor_term0.
exact: derive_cst.
Qed.

Lemma derive_taylor_termS (n : nat) (x : R) :
  'D_1 (taylor_term f n.+1 a) x = taylor_term (f^`()) n a x.
Proof.
rewrite /taylor_term.
rewrite derive_val !fctE.
rewrite derive1Sn.
rewrite !scaler0 !addr0.
congr (_ *: _).
rewrite subr0 scalerA scaler1.
rewrite factS natrM.
by field.
Qed.

Lemma derive_taylor_sum0 (x : R) : 'D_1 (taylor_sum f 0 a) x = 0.
Proof.
rewrite /taylor_sum big_ord1.
exact: derive_taylor_term0.
Qed.

(* Differentiation removes the constant term and lowers the degree by one. *)
Lemma derive_taylor_sumS (n : nat) (x : R) :
  'D_1 (taylor_sum f n.+1 a) x = taylor_sum (f^`()) n a x.
Proof.
rewrite /taylor_sum.
rewrite derive_sum.
- move=> i.
  exact: taylor_term_derivable.

rewrite big_ord_recl /=.
rewrite derive_taylor_term0 add0r.
rewrite fct_sumE.
apply: eq_bigr.
move=> i _.
by rewrite derive_taylor_termS.
Qed.

End taylor_polynomial.

(* Both interval remainders use the closed segment in either orientation. *)
Lemma taylor_segment_subset (R : realType) (I : interval R) (a x : R) :
  a \in I -> x \in I -> {subset `[minr a x, maxr a x]%R <= I}.
Proof.
case: I => l u.
rewrite !itv_boundlr.
move=> /andP [la au] /andP [lx xu].
apply: interval.subitvP.
rewrite interval.subitvE.
apply/andP.
split.
- rewrite /minr.
  by case: ifP.
- rewrite /maxr.
  by case: ifP.
Qed.

(* Map f : V -> W to g : R -> W with g(t) = f(a + t *: h). *)
Definition line (R : realType) (V W : normedModType R)
    (a h : V) (f : V -> W) : R -> W :=
  fun t : R => f (a + t *: h).

Section line_lemmas.
Context (R : realType) (V W : normedModType R).

(* Chain rule: g'(t) = df(a + t *: h)[h]. *)
Lemma is_derive_line (a h : V) (f : V -> W) (t : R) :
  differentiable f (a + t *: h) ->
  is_derive t 1 (line a h f) ('d f (a + t *: h) h).
Proof.
move=> df.
pose path (u : R) := a + u *: h.
have [dp value] : is_derive t 1 path h.
- change (is_derive t 1 (cst a + (fun u : R => id u *: cst h u))%R h).
  apply: is_derive_eq.
  by rewrite scale1r scaler0 addr0 add0r.

move/derivable1_diffP: dp => dp_diff.
change (differentiable f (path t)) in df.
have dg_diff := differentiable_comp dp_diff df.
change (is_derive t 1 (f \o path) ('d f (path t) h)).
apply: DeriveDef.
- by apply/derivable1_diffP.
rewrite deriveE // (diff_comp dp_diff df) /comp.
rewrite deriveE // in value.
by rewrite value.
Qed.

(* Evaluate the linear Taylor polynomial of g at t = 1. *)
Lemma taylor_linear_line (a h : V) (f : V -> W) :
  differentiable f a ->
  taylor_sum (line a h f) 1 0 1 = f a + 'd f a h.
Proof.
move=> df.
have [dg value] : is_derive (0 : R) 1 (line a h f) ('d f (a + 0 *: h) h).
- apply: is_derive_line.
  by rewrite scale0r addr0.
have linear := taylor_linear (line a h f) 0 1.
rewrite add0r scale1r derive1n1 derive1E value in linear.
by rewrite linear /line scale0r addr0.
Qed.

End line_lemmas.
