(** * Quantum states

    Density operators, i.e. quantum states, on a finite-dimensional Hilbert
    space [ℂ^n]: Hermitian, positive semidefinite matrices of trace 1. This
    is the set written [D(ℂ^d)] in the paper.

    MathComp already provides the Hermitian half of this: [hermsymmx] from
    [mathcomp.algebra.sesquilinear] is exactly the qualifier "[M] equals its
    own conjugate transpose [M^t*]". Positive semidefiniteness has no
    MathComp counterpart (the closest related notion, [normalmx], is a
    different and strictly weaker condition), so [psdmx] is defined here via
    the usual quadratic-form characterization: [M] is PSD when [v *m M *m
    v^t*] is a nonnegative (real) scalar for every row vector [v]. *)

From QOT Require Export Prelude.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** [M] is positive semidefinite: its quadratic form is nonnegative on every
    vector. Stated as a [Prop] (quantifying over the infinite type
    [ 'rV[C]_n ]) rather than as a decidable MathComp qualifier, since
    positive semidefiniteness of a matrix over an infinite field is not, in
    general, decidable by unfolding a finite check. *)
Definition psdmx n (M : 'M[C]_n) : Prop :=
  forall v : 'rV[C]_n, 0 <= (v *m M *m v^t*) ord0 ord0.

(** [M] is a density operator, i.e. a quantum state: Hermitian, positive
    semidefinite, and of unit trace. This is the predicate cut out by
    [D(ℂ^d)] in the paper. *)
Definition is_density n (M : 'M[C]_n) : Prop :=
  M \is hermsymmx /\ psdmx M /\ \tr M = 1.

(** Conjugate transpose reverses a product, as for plain transpose. *)
Lemma trmxC_mul (m n p : nat) (A : 'M[C]_(m, n)) (B : 'M[C]_(n, p)) :
  (A *m B)^t* = B^t* *m A^t*.
Proof. by rewrite trmx_mul map_mxM. Qed.

(** [hermsymmx] unfolds to the expected equation [M = M^t*], stripping away
    the generic [hermitianmx] scaffolding (the [(-1) ^+ eps] factor is [1]
    for [eps = false]). *)
Lemma herm_eq (n : nat) (M : 'M[C]_n) : (M \is hermsymmx) = (M == M^t*).
Proof. by rewrite is_hermitianmxE expr0 scale1r. Qed.
