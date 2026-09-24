(** * Tensor products and partial traces

    MathComp's matrix library has no notion of tensor product: a matrix
    [ 'M[R]_(m, n) ] is just an [m] by [n] grid of scalars, with no built-in
    way to see a [ 'M[R]_(m1 * m2, n1 * n2) ] as acting on a product of two
    spaces of respective dimensions [(m1, n1)] and [(m2, n2)]. This file adds
    exactly that structure, reusing MathComp's own [mxvec_index] /
    [mxvec_cast] machinery (the bijection [ 'I_m * 'I_n <-> 'I_(m * n) ]
    that MathComp's [matrix.v] already uses internally to define [mxvec] and
    [vec_mx]) rather than inventing a new indexing scheme.

    Throughout, a composite index [ 'I_(m1 * m2) ] is identified with a pair
    [ 'I_m1 * 'I_m2 ] using this same bijection, consistently, so that
    [kronmx], [ptraceL] and [ptraceR] below all agree on which factor is
    "first" (A) and which is "second" (B). *)

From QOT Require Export Prelude.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Kronecker (tensor) product *)

(** [kronmx A B] is the Kronecker product [A ⊗ B], the matrix of the tensor
    product map on [ℂ^m1 ⊗ ℂ^m2 -> ℂ^n1 ⊗ ℂ^n2] once we identify
    [ 'I_(m1 * m2) ] with [ 'I_m1 * 'I_m2 ] via [enum_val]/[mxvec_cast], the
    same identification [mxvec]/[vec_mx] use. Entry [(i, j)], read as the
    pair [((i1, i2), (j1, j2))], is [A i1 j1 * B i2 j2]. *)
Definition kronmx (R : nzRingType) (m1 n1 m2 n2 : nat)
    (A : 'M[R]_(m1, n1)) (B : 'M[R]_(m2, n2)) : 'M[R]_(m1 * m2, n1 * n2) :=
  castmx (mxvec_cast m1 m2, mxvec_cast n1 n2)
    (\matrix_(i, j)
       (A (enum_val i).1 (enum_val j).1 * B (enum_val i).2 (enum_val j).2)).

Notation "A *t* B" := (kronmx A B) (at level 40, left associativity) : ring_scope.

(** ** Partial traces

    For a bipartite operator [tau] on [ℂ^d ⊗ ℂ^d] (indices paired via
    [mxvec_index], the same convention [kronmx] uses), [ptraceR tau] traces
    out the second ("B") factor, leaving the marginal on the first ("A")
    factor, and [ptraceL tau] traces out the first factor, leaving the
    marginal on the second. These are exactly the marginals [τ_A] and [τ_B]
    of Definition 1.1. *)
Definition ptraceR (d : nat) (tau : 'M[C]_(d * d)) : 'M[C]_d :=
  \matrix_(i, j) \sum_(k : 'I_d) tau (mxvec_index i k) (mxvec_index j k).

Definition ptraceL (d : nat) (tau : 'M[C]_(d * d)) : 'M[C]_d :=
  \matrix_(i, j) \sum_(k : 'I_d) tau (mxvec_index k i) (mxvec_index k j).

(** [mxvec_index] is injective in both arguments jointly: it identifies
    [ 'I_(d * d) ] with the product [ 'I_d * 'I_d ], so two pairs land on
    the same composite index exactly when they agree componentwise. *)
Lemma mxvec_index_inj (d : nat) (i j k l : 'I_d) :
  (mxvec_index i j == mxvec_index k l) = (i == k) && (j == l).
Proof.
apply/eqP/andP => [eq_mvi | [/eqP -> /eqP ->]//].
have /(congr1 enum_val) : enum_rank (i, j) = enum_rank (k, l).
  by apply: cast_ord_inj eq_mvi.
by rewrite !enum_rankK => -[-> ->].
Qed.

(** Tracing out either factor preserves the total trace: [ptraceR]/[ptraceL]
    just regroup the same diagonal entries of [tau] (reindexed along the
    [mxvec_index] bijection [ 'I_d * 'I_d <-> 'I_(d * d) ]), so summing them
    again recovers [\tr tau]. *)
Lemma ptraceR_trace (d : nat) (tau : 'M[C]_(d * d)) : \tr (ptraceR tau) = \tr tau.
Proof.
rewrite /ptraceR /mxtrace.
under eq_bigr do rewrite mxE.
rewrite (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite pair_bigA /=.
apply: eq_bigr => -[i k] _ //=.
Qed.

Lemma ptraceL_trace (d : nat) (tau : 'M[C]_(d * d)) : \tr (ptraceL tau) = \tr tau.
Proof.
rewrite /ptraceL /mxtrace.
under eq_bigr do rewrite mxE.
rewrite exchange_big /=.
rewrite (reindex (uncurry (@mxvec_index d d)) (curry_mxvec_bij d d)) /=.
rewrite pair_bigA /=.
apply: eq_bigr => -[i k] _ //=.
Qed.

(** The Kronecker product of two row vectors, entrywise: the [(0, (a, b))]
    entry of [w1 *t* w2] (a row vector on [ℂ^d ⊗ ℂ^d]) is the product of
    the [a]-th entry of [w1] and the [b]-th entry of [w2]. Used to build the
    "diagonal" couplings [QuantumOptimalTransport.T_diag_zero] needs, whose
    marginals come from an eigenbasis of a density operator. *)
Lemma kronmx_rvE (d : nat) (w1 w2 : 'rV[C]_d) (a b : 'I_d) :
  (w1 *t* w2) ord0 (mxvec_index a b) = w1 ord0 a * w2 ord0 b.
Proof.
rewrite /kronmx castmxE mxE /= /mxvec_index !cast_ordK !enum_rankK /=.
congr (w1 _ _ * w2 _ _); apply/ord_inj => //=.
by rewrite ord1.
by rewrite ord1.
Qed.

(** [ptraceR]/[ptraceL] are linear in their argument: both are defined
    entrywise as a sum of entries of [tau], so scaling or summing [tau]
    scales or sums the partial trace the same way. Needed to combine
    [QuantumOptimalTransport.T_diag_zero]'s witness coupling -- a mixture
    over an eigenbasis -- from its individual rank-1 terms. *)
Lemma ptraceR_scale (d : nat) (c : C) (tau : 'M[C]_(d * d)) :
  ptraceR (c *: tau) = c *: ptraceR tau.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceL_scale (d : nat) (c : C) (tau : 'M[C]_(d * d)) :
  ptraceL (c *: tau) = c *: ptraceL tau.
Proof.
apply/matrixP => i j; rewrite !mxE mulr_sumr.
by apply: eq_bigr => k _; rewrite mxE.
Qed.

Lemma ptraceR_sum (d k : nat) (F : 'I_k -> 'M[C]_(d * d)) :
  ptraceR (\sum_i F i) = \sum_i ptraceR (F i).
Proof.
apply/matrixP => p q; rewrite !mxE.
under eq_bigr => k0 _ do rewrite summxE.
rewrite exchange_big /=.
rewrite summxE.
apply: eq_bigr => i _.
by rewrite mxE.
Qed.

Lemma ptraceL_sum (d k : nat) (F : 'I_k -> 'M[C]_(d * d)) :
  ptraceL (\sum_i F i) = \sum_i ptraceL (F i).
Proof.
apply/matrixP => p q; rewrite !mxE.
under eq_bigr => k0 _ do rewrite summxE.
rewrite exchange_big /=.
rewrite summxE.
apply: eq_bigr => i _.
by rewrite mxE.
Qed.
