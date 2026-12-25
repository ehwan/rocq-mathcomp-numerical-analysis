(* Taylor polynomials for R -> W:
   1. Terms, sums and evaluation at the center
   2. Linear and quadratic expansions
   3. Derivatives of terms and sums *)

From mathcomp Require Import boot order ssralg ssrnum interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive.
From mathcomp Require Import field_tactic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Definition taylor_term (R : realType) (W : normedModType R) (f : R -> W)
    (i : nat) (a : R) : R -> W :=
  fun x : R => (cst i`!%:R^-1 * (id - cst a)^+i) x *: cst (f^`(i) a) x.

Definition taylor_sum (R : realType) (W : normedModType R) (f : R -> W)
    (n : nat) (a : R) : R -> W :=
  \sum_(i < n.+1) taylor_term f i a.

Section taylor_polynomial.
Context (R : realType) (W : normedModType R) (f : R -> W) (a : R).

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
rewrite /taylor_term !fctE.
rewrite derive1n0.
rewrite fact0 expr0.
by rewrite invr1 mulr1 scale1r.
Qed.

Lemma taylor_sum0 (x : R) : taylor_sum f 0 a x = f a.
Proof.
rewrite /taylor_sum big_ord1.
exact: taylor_term0.
Qed.

Lemma taylor_term_centerS (n : nat) : taylor_term f n.+1 a a = 0.
Proof.
rewrite /taylor_term !fctE.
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
  rewrite taylor_term_centerS.
  by rewrite addr0.
Qed.

Lemma taylor_linear (delta : R) :
  taylor_sum f 1 a (a + delta) = f a + delta *: f^`(1) a.
Proof.
rewrite taylor_sumS taylor_sum0.
rewrite /taylor_term !fctE.
congr (_ + _).
congr (_ *: _).
rewrite expr1 (_ : 1`! = 1%N) //.
by field.
Qed.

Lemma taylor_quadratic (delta : R) :
  taylor_sum f 2 a (a + delta) =
    f a + delta *: f^`(1) a + (delta ^+ 2 / 2) *: f^`(2) a.
Proof.
rewrite taylor_sumS taylor_linear.
rewrite /taylor_term !fctE.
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
