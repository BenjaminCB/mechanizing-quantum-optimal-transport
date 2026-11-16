(** * Prelude: the field of scalars

    Every file in this development is built over one fixed field of scalars,
    [C], playing the role of the complex numbers [ℂ] from the quantum optimal
    transport literature (in particular Müller-Hermès, "On the monotonicity
    of a quantum optimal transport cost", the paper these files formalize
    the opening definitions of).

    We take [C := R[i]], the extension of Coq's Stdlib real numbers [R] by an
    imaginary unit, as provided by MathComp's [real_closed] library. Two
    ingredients from the MathComp ecosystem make this the right choice:

    - [mathcomp.reals_stdlib.Rstruct] equips Stdlib's [R] with a [realType]
      instance, i.e. [R] is a Dedekind-complete archimedean field. This is
      what lets us later take genuine infima (via [ereal_inf] on [\bar R],
      MathComp-Analysis's extended reals) rather than merely positing that a
      "min" exists, matching how Definitions 1.1 and 4.1 of the paper are
      stated as a [min]/[inf] over a set of quantum states.
    - The same instance also makes [R] an [rcfType] (real closed field),
      which is exactly what [mathcomp.real_closed.complex] needs to equip
      [R[i]] with a [numClosedFieldType] structure, i.e. [C] is algebraically
      closed and carries the Hermitian/spectral theory of
      [mathcomp.algebra.sesquilinear] and [mathcomp.algebra.spectral]
      ([^t*] conjugate-transpose, the [hermsymmx] qualifier, unitary and
      normal matrices, spectral decomposition).

    No quantum-specific notion (tensor product, partial trace, density
    operator, ...) exists in MathComp itself; those are genuinely new and are
    built on top of this base in [Tensor.v], [QuantumStates.v], [SymAsym.v]
    and [OptimalTransport.v]. Everything reusable from MathComp (matrices,
    the Hermitian/PSD-adjacent sesquilinear form theory, complex numbers,
    extended reals) is imported here, once, and re-exported. *)

From Stdlib Require Export Reals.

From mathcomp Require Export ssreflect ssrfun ssrbool eqtype choice ssrnat.
From mathcomp Require Export seq fintype bigop order ssralg ssrnum.
From mathcomp Require Export matrix mxalgebra.
From mathcomp Require Export sesquilinear spectral.

From mathcomp.reals_stdlib Require Export Rstruct.
From mathcomp.real_closed Require Export complex.

From mathcomp Require Export classical_sets ereal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Export Order.TTheory GRing.Theory Num.Theory Num.Def.

(** A conditional [rewrite] leaves its side conditions after the main goal,
    which is what the scripts of this development rely on ([rewrite foo; last
    by ...]). The flag is on after loading MathComp 2.5 and off after
    loading MathComp 2.6, so it is fixed here for every file that imports
    the prelude. *)
#[export] Set SsrOldRewriteGoalsOrder.

Open Scope ring_scope.
Open Scope complex_scope.
Open Scope classical_set_scope.
Open Scope sesquilinear_scope.

(** [ereal_scope] is deliberately *not* opened globally: it redefines core
    arithmetic notations ([+], [*], [<=], ...) for [\bar R], which would
    silently shadow the identically-spelled [ring_scope] notations used
    everywhere else in this development. [OptimalTransport.v], the one file
    that works with [\bar R], opens it locally instead. *)

(** The field of scalars ("[ℂ]"): complex numbers over Stdlib's Dedekind-
    complete, real closed [R]. *)
Definition C := R[i].

(** Every dimension [d] in the paper indexes the Hilbert space [ℂ^d]; we
    represent an operator on it concretely as a square matrix [ 'M[C]_d ],
    following the usual finite-dimensional convention of working with
    operators (density matrices in particular) directly rather than with
    state vectors. *)
