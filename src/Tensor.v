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
