From mathcomp Require Import boot order ssralg ssrnum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory Num.Theory.

Local Open Scope ring_scope.

Section NormBounds.
Context (R : numDomainType).

Lemma norm_bound_ge0 (a A : R) : `|a| <= A -> 0 <= A.
Proof.
move=> bound.
have a0 : 0 <= `|a|.
- exact: normr_ge0.
apply: le_trans.
- exact: a0.
- exact: bound.
Qed.

Lemma norm_sum_bound (a b A B : R) :
  `|a| <= A -> `|b| <= B -> `|a + b| <= A + B.
Proof.
move=> ha hb.
apply: le_trans.
- exact: ler_normD.
- apply: lerD.
  + exact: ha.
  + exact: hb.
Qed.

Lemma norm_product_bound (a b A B : R) :
  `|a| <= A -> `|b| <= B -> `|a * b| <= A * B.
Proof.
move=> ha hb.
rewrite normrM.
apply: ler_pM.
- exact: normr_ge0.
- exact: normr_ge0.
- exact: ha.
- exact: hb.
Qed.

End NormBounds.
