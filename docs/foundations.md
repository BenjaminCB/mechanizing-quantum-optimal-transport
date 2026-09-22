# Formalizing quantum optimal transport: project setup

This document describes the state of the development after the initial
setup pass: the goal was to get a Rocq/MathComp build reaching the point of
*stating* the two central definitions of

> Alexander Müller-Hermès, ["On the monotonicity of a quantum optimal
> transport cost"](https://arxiv.org/abs/2211.11713) (arXiv:2211.11713;
> PDF in `docs/papers/`),

namely **Definition 1.1** (the quantum optimal transport cost `T`) and
**Definition 4.1** (the stabilized cost `Ts`), with only whatever proofs
Rocq's typechecker actually demanded along the way. No property of `T` or
`Ts` (monotonicity, joint convexity, SDP duality, ...) is proved yet — that
is deliberately left for follow-up work.

## Libraries: MathComp, not CoqQ

The brief was to use CoqQ and MathComp, and to prefer MathComp over
reimplementing anything MathComp already has. In practice this development
uses **MathComp only**, for a concrete reason: CoqQ
([coq-quantum/CoqQ](https://github.com/coq-quantum/CoqQ)) pins to Coq
`8.18.0` with MathComp `2.2.0`/MathComp-Analysis `1.3.1` and an exact
`coq-elpi` version, whereas this repository's Nix shell is built around
**Rocq 9.1.1** with **MathComp 2.5.0** (the current `nixpkgs` package set,
already wired up for `coq-lsp` and the `rocq-mcp` server). Coq→Rocq 8→9 was
a major, non-backwards-compatible rename and API shift; standing up a
second, older toolchain side-by-side just for CoqQ, and re-validating that
its `mxpred`/`mxtens`/partial-trace layer still behaves the same way under
it, was judged to be disproportionate effort for what this stage needs.
Everything CoqQ would have supplied for *this* stage — Kronecker products,
partial traces, density operators — turned out to be short enough to build
directly on MathComp (see below), so the dependency was dropped rather than
carried as dead weight. It is worth reconsidering if later stages need
CoqQ's program logic or its more developed operator theory.

What MathComp *does* directly supply, and this development reuses rather
than reimplements:

- `matrix.v`, `mxalgebra.v` — the finite-dimensional matrix algebra
  (`'M[R]_(m, n)`), including the `mxvec_index`/`enum_val`/`mxvec_cast`
  bijection `'I_m * 'I_n <-> 'I_(m * n)` that this project's tensor product
  and partial trace are built from (see below) — reused, not reinvented.
- `sesquilinear.v`, `spectral.v` — Hermitian/sesquilinear forms
  (`hermsymmx`, conjugate-transpose `M ^t*`), unitary and normal matrices,
  spectral decomposition.
- `real_closed/complex.v` — `R[i]`, the extension of a real closed field by
  an imaginary unit, algebraically closed when the base field is.
- `mathcomp-analysis`'s `classical_sets.v` and `ereal.v` — classical sets
  (`set`, `[set x | P]`, `[set f x | x in A]`) and extended reals (`\bar R`,
  `ereal_inf`).
- `mathcomp-reals-stdlib`'s `Rstruct.v` — gives Coq's Stdlib `R` both a
  `realType` instance (Dedekind completeness) and an `rcfType` instance
  (real closedness), which is what lets the two facts above compose (see
  next section).

None of these provide a *tensor product of two separate matrix spaces*, a
*partial trace*, a *positive-semidefinite* predicate, or a *density
operator* — those are genuinely new, quantum-specific infrastructure, and
are exactly what this project's own files add.

## Choice of scalar field

Every file is built over one fixed field of scalars, `C := R[i]`
(`src/Prelude.v`), where `R` is Coq's Stdlib real numbers. This needed `R`
to satisfy two different roles at once:

- **Real closed** (`rcfType`), so that `R[i]` is algebraically closed and
  gets MathComp's `numClosedFieldType` structure — required for the
  Hermitian/sesquilinear-form theory (`hermsymmx`, `^t*`) to apply to
  `'M[C]_n`.
- **Dedekind-complete** (`realType`), so that `\bar R` (extended reals) has
  well-defined infima/suprema for *any* subset via `ereal_inf` — required
  to state `T` and `Ts` as genuine infima (see below) rather than as values
  merely asserted to exist.

Abstracting over an arbitrary `realType` would not automatically deliver
the first property: MathComp does not have a generic theorem "every
Dedekind-complete archimedean field is real closed" wired up as a
canonical-structure instance, only concrete ones. `mathcomp-reals-stdlib`
supplies exactly such a concrete instance for Stdlib's `R`, so that is what
is fixed as the base field. `Num.Theory.Re`, the generic real-part
operation for any `numClosedFieldType`, is *not* what is used to extract a
real scalar from a trace (it returns another element of `C`, not of `R`);
`complex.Re : R[i] -> R`, the concrete record projection, is used instead,
qualified explicitly since the two share the unqualified name `Re`.

## File layout

| File | Contents |
|---|---|
| `src/Prelude.v` | Fixes `C := R[i]`; imports and re-exports the MathComp pieces above; opens `ring_scope`, `complex_scope`, `classical_set_scope`, `sesquilinear_scope`. Deliberately does *not* open `ereal_scope` globally — it redefines `+`, `*`, `<=`, etc. for `\bar R` and would silently shadow the `ring_scope` versions used everywhere else. |
| `src/Tensor.v` | `kronmx` (Kronecker/tensor product of matrices) and `ptraceL`/`ptraceR` (partial traces), all indexed consistently via MathComp's own `mxvec_index`/`enum_val`/`mxvec_cast` bijection. |
| `src/QuantumStates.v` | `psdmx` (positive semidefinite, as a `Prop` via the quadratic-form characterization — PSD-ness of a matrix over an infinite field isn't a finite/decidable check) and `is_density` (Hermitian + PSD + trace 1), i.e. `D(ℂ^d)`. |
| `src/SymAsym.v` | `flipmx` (the flip operator `F_d`), `Psym`, `Pasym` (the symmetric/antisymmetric subspace projectors), matching the paper's introduction. |
| `src/OptimalTransport.v` | `Marginals` (couplings of `ρ` and `σ`), then `T` (Definition 1.1) and `Ts` (Definition 4.1). |

`_CoqProject` builds these under the library name `QOT`, in the dependency
order above; `just build` (or `just rebuild`) compiles the whole thing.

## Indexing convention

A recurring design choice: an index into a product space `'I_(m1 * m2)` is
identified with a pair `'I_m1 * 'I_m2` via `enum_val (cast_ord (esym
(mxvec_cast m1 m2)) i)`, the exact same identification MathComp's own
`mxvec`/`vec_mx` use internally. `kronmx`, `flipmx`, `ptraceL` and
`ptraceR` all commit to this one convention, so that (for instance) the
first/second projections of an index consistently mean the "A" and "B"
tensor factors across every definition that touches a bipartite space —
this is what lets `Marginals`, built from `ptraceL`/`ptraceR`, correctly
pick out the marginals of a state built from `kronmx`.

## What `T` and `Ts` say

```coq
Definition Marginals (d : nat) (rho sigma : 'M[C]_d) : set 'M[C]_(d * d) :=
  [set tau | is_density tau /\ ptraceR tau = rho /\ ptraceL tau = sigma].

Definition T (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in Marginals rho sigma].

Definition Ts (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set y | exists D (gamma : 'M[C]_D),
    is_density gamma /\ y = T (rho *t* gamma) (sigma *t* gamma)].
```

Both are stated as genuine infima over `\bar R` rather than as a "min" of a
value merely asserted to exist: `ereal_inf` of an empty or unbounded-below
set still yields a definite value (`+oo`/`-oo`), so stating the definitions
needs no side proof of nonemptiness or boundedness. The paper's `min` in
Definition 1.1 is in fact attained (a standard compactness argument for a
semidefinite program over the compact set of states with fixed marginals),
but proving that existence result is no part of *stating* what `T` is, so
it is not formalized here.

## Proof burden, and what remains open

Essentially none: every definition here is a plain `Definition`, not a
theorem, and the whole development compiles with zero uses of `Admitted`,
`Axiom`, `Parameter` or `Conjecture` (checked directly, and confirmed by
`Print Assumptions T.`/`Print Assumptions Ts.`, whose only axioms are the
classical-logic axioms MathComp-Analysis itself already depends on:
propositional and functional extensionality, indefinite description, and
the excluded-middle-flavored axioms behind Stdlib's Dedekind real numbers —
nothing added by this project). The only genuine "proof-shaped" obstacles
hit while reaching this point were elaboration issues, not mathematical
content — e.g. `\matrix_(i, j) E` binding tighter than `*` in `E` (needing
extra parentheses), and a scalar-vs-scalar naming clash between
`Num.Theory.Re` and `complex.Re`.

Natural next steps, none of which this pass attempted:

- Proving `Tr[τ P_asym(d)]` is genuinely real for Hermitian `τ`, so that
  `complex.Re` in the definition of `T` is not silently discarding an
  imaginary part (trace-cyclicity + conjugate-linearity, as noted in
  `OptimalTransport.v`'s comment).
- Basic sanity lemmas: `flipmx d` is an involution/unitary, `Psym d` and
  `Pasym d` are complementary orthogonal projections, `kronmx`/`ptraceL`/
  `ptraceR` are mutually consistent, `is_density (Marginals ...)` closure
  properties.
- The compactness argument giving existence of a minimizer in
  Definition 1.1 (upgrading `ereal_inf` to an attained `min`).
- The paper's actual results: Theorem 2.1 (monotonicity under tensoring),
  Theorem 3.2 (non-monotonicity of `T` under partial traces), and the
  properties of `Ts` in Section 4 (Theorem 4.2's SDP-dual characterization,
  joint convexity, tensor invariance, monotonicity under channels).
