(* Taylor polynomials and derivatives:
   1. taylor_polynomial   -- 1D Taylor terms, sums, and derivatives
   2. line_lemmas         -- line restrictions, derivatives, and Taylor sums *)

From mathcomp Require Import boot order ssralg ssrnum interval_inference.
From mathcomp Require Import boolp classical_sets functions reals.
From mathcomp Require Import topology tvs normedtype derive.
From mathcomp Require Import ring_tactic field_tactic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Definition taylor_term (R : realType) (f : R -> R) (i : nat) (a : R) : R -> R :=
  cst (f^`(i) a) * cst i`!%:R^-1 * (id - cst a)^+i.

Definition taylor_sum (R : realType) (f : R -> R) (n : nat) (a : R) : R -> R :=
  \sum_(i < n.+1) taylor_term f i a.

Section taylor_polynomial.
Context (R : realType) (f : R -> R) (a : R).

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
by field.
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
by ring.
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
  by ring.
Qed.

Lemma taylor_linear (delta : R) :
  taylor_sum f 1 a (a + delta) = f a + f^`(1) a * delta.
Proof.
rewrite taylor_sumS taylor_sum0.
rewrite /taylor_term !fctE.
rewrite expr1 (_ : 1`! = 1%N) //.
by field.
Qed.

Lemma taylor_quadratic (delta : R) :
  taylor_sum f 2 a (a + delta) =
    f a + f^`(1) a * delta + f^`(2) a * delta ^+ 2 / 2.
Proof.
rewrite taylor_sumS taylor_linear.
rewrite /taylor_term !fctE.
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
rewrite factS natrM.
rewrite /GRing.scale /=.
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

(* Directional derivative iteration:
     D_v^{(0)} f = f,  D_v^{(d+1)} f = D_v (D_v^{(d)} f). *)
Definition derive_n (R : realType) (V : normedModType R)
    (d : nat) (v : V) (f : V -> R) : V -> R :=
  iter d (fun F : V -> R => 'D_v F) f.

Notation "''D_' h ^ ( d ) f" := (derive_n d h f)
  (at level 10, h, f at next level, d at level 200,
   format "''D_' h ^ ( d )  f").

(* t_{i,a}[f](x) = (1 / i!) *: D_{x-a}^{(i)} f(a). *)
Definition taylor_term_v (R : realType) (V : normedModType R)
    (f : V -> R) (i : nat) (a : V) : V -> R :=
  fun x : V => i`!%:R^-1 *: 'D_(x - a)^(i) f a.

(* T_{n,a}[f](x) = sum_{0 <= i <= n} t_{i,a}[f](x). *)
Definition taylor_sum_v (R : realType) (V : normedModType R)
    (f : V -> R) (n : nat) (a : V) : V -> R :=
  \sum_(i < n.+1) taylor_term_v f i a.

(* For fixed a and h, line a h maps (V -> R) to (R -> R). *)
Definition line (R : realType) (V : normedModType R)
    (a h : V) (f : V -> R) : R -> R :=
  fun t : R => f (a + t *: h).

Section line_lemmas.
Context (R : realType) (V : normedModType R).

(* The line and directional difference quotients agree at y = a + t *: h. *)
Local Lemma diff_quotient_line (a h : V) (f : V -> R) (t : R) :
  (fun s : R => s^-1 *: ((line a h f \o shift t) (s *: 1) - line a h f t)) =
  (fun s : R => s^-1 *: ((f \o shift (a + t *: h)) (s *: h) - line a h f t)).
Proof.
apply: eq_fun.
move=> s.
congr (s^-1 *: (_ - _)).
rewrite /comp /shift /line.
rewrite scaler1 scalerDl addrA.
by rewrite [a + s *: h]addrC -addrA.
Qed.

(* Differentiability along the line is equivalent to directional differentiability. *)
Lemma derivable_line (a h : V) (f : V -> R) (t : R) :
  derivable (line a h f) t 1 <-> derivable f (a + t *: h) h.
Proof.
rewrite /derivable.
by rewrite diff_quotient_line.
Qed.

(* The derivative along the line is the derivative in direction h. *)
Local Lemma derive1_line (a h : V) (f : V -> R) (t : R) :
  (line a h f)^`() t = 'D_h f (a + t *: h).
Proof.
rewrite derive1E /derive.
by rewrite diff_quotient_line.
Qed.

(* Differentiate along the same line d times, replacing f at each step. *)
Lemma derive1n_line (a h : V) (f : V -> R) (d : nat) :
  (line a h f)^`(d) = line a h ('D_h^(d) f).
Proof.
elim: d => [|d IH].
- by rewrite derive1n0 /derive_n.
- rewrite derive1nS IH.
  apply: funext.
  move=> t.
  exact: derive1_line.
Qed.

(* At t = 1 the line ends at a + h and each power of t is one. *)
Lemma taylor_sum_line (f : V -> R) (a h : V) (n : nat) :
  taylor_sum (line a h f) n 0 1 = taylor_sum_v f n a (a + h).
Proof.
rewrite /taylor_sum /taylor_sum_v !fct_sumE.
apply: eq_bigr.
move=> i _.
rewrite /taylor_term /taylor_term_v !fctE subr0 expr1n mulr1.
rewrite derive1n_line /line scale0r addr0.
by rewrite [a + h - a]addrAC subrr add0r mulrC.
Qed.

End line_lemmas.
