# Handoff: proving `T rho sigma = 0 -> rho = sigma` unconditionally

**CLOSED (this session): `QuantumOptimalTransport.T_zero_eq : T rho sigma =
0 -> rho = sigma` is now a fully proved `Theorem`, in full generality, no
`Admitted`/stray `Axiom` anywhere.** `Print Assumptions T_zero_eq` shows
only the same standard `boolp`/Stdlib-reals classical/choice axioms the
whole development already relies on. `just rebuild` is clean. This was the
actual top-level goal this whole document was written to reach — **the rest
of this document is now historical**, kept for the record of how it was
built and for reuse of its gotchas/infrastructure in future, unrelated
proof work in this repo, but there is nothing left to "resume."

§5.5 (`QuantumOptimalTransport.objective_continuous`, continuity of
`tau |-> Re(Tr[tau P_asym(d)])`) closed exactly as §6 (old revision)
predicted: gluing already-proved `mulmx_continuous_right` +
`mxtrace_continuous` + `Re_continuous` via `continuous_comp` with explicit
`f`/`g` (per §4d's gotcha). One new wrinkle not previously documented:
`continuous_comp`'s conclusion is stated as `{for x, continuous (g \o f)}`,
i.e. it needs the point `x` already introduced (`move=> tau0.` first) —
applying it directly to an un-introduced `continuous (fun tau => ...)` goal
fails with "Cannot apply lemma", even though the composed function is
definitionally exactly `g \o f`.

§5.6 (the Extreme Value Theorem) turned out to be a **non-issue**: contrary
to this document's earlier claim that it "does not exist ready-made", it
*does* — `compact_EVT_min` (and `_max`) are in
`mathcomp.analysis.derive` (grouped there with Rolle/MVT despite needing no
derivatives itself): `A !=set0 -> compact A -> {within A, continuous f} ->
exists2 c, c \in A & forall t, t \in A -> f c <= f t`. The earlier search
apparently didn't check `derive.v`. This eliminated essentially all of
§5.6's planned work; only `From mathcomp Require Import derive.` was
needed, plus `continuous_subspaceT : continuous f -> {within A, continuous
f}` (in `topology_theory/subspace_topology.v`) to convert
`objective_continuous`'s everywhere-continuity into the `{within A, ...}`
form `compact_EVT_min` wants.

§5.7 (final assembly into `T_zero_eq`) is the one part that took genuine
new work, all in `QuantumOptimalTransport.v` (not `Compactness.v` — it's
specific to `T`/`QCouplings`, not generic topology infrastructure). Full
gotcha list, in case anything similar comes up again:

- **Nonemptiness of `QCouplings rho sigma` comes for free from `T rho sigma
  = 0`, no separate witness needed** — exactly as this document's old §5.7
  sketch predicted. Concretely: if `QCouplings rho sigma` were empty, the
  set `T`'s `ereal_inf` ranges over (`[set (Re(Tr[tau P_asym d]))%:E | tau
  in QCouplings rho sigma]`, i.e. literally `f @` QCouplings rho sigma` for
  `f := fun tau => (Re(...))%:E`) would itself be `set0` (image of `set0`),
  forcing `T rho sigma = ereal_inf set0 = +oo` (`ereal_inf0`) — contradicting
  `T rho sigma = 0`. Mechanically: `apply: contrapT => /nonemptyPn HS0. by
  move: HT0; rewrite HS0 ereal_inf0 => HT0'.` closes it outright (`HT0' :
  +oo = 0` is immediately absurd since `\bar R` is a genuine inductive type
  — `+oo` and `EFin 0` have different head constructors, so `by []` /
  the implicit contradiction-closing at the end of the `by` block handles it
  with no explicit "discriminate"-style tactic needed). Then
  `nonempty_image` (`f @` A !=set0 -> A !=set0`, in `classical_sets.v`)
  converts the image set's nonemptiness to `QCouplings rho sigma`'s.
- **`have Hcompact : compact (A : set 'M[C^o]_(d*d)) := SomeLemma.` (term
  mode, no tactic) can fail to unify even when the exact same lemma applied
  via `exact:`/`apply:` in tactic mode works fine**, with a confusing error
  about `set_system`/`ProperFilter` mismatches (`compact` unfolds to a
  `forall F, ProperFilter F -> F A -> exists a, ...` filter-cluster
  statement, and something about how Coq's plain term-mode elaborates
  implicit-argument insertion against that unfolded shape doesn't play well
  with the `^o`-cast target type, even though the types are genuinely
  equal). **Fix: always write `have H : T. exact: lemma.` (tactic-mode) for
  this kind of fact, never `have H : T := lemma.` (term-mode)**, matching
  what was already standard practice elsewhere in this file/`Compactness.v`
  — this is a new, sharper version of the general "check `About` before
  assuming elaboration goes through" family of gotchas (§3.5/§4a-d), but
  specific to term-mode `have ... :=` vs tactic-mode `have ... . exact:`.
- **`compact_EVT_min`'s conclusion `c \in A` (`A : set T`, not a `pred`) is
  NOT the same syntactic form as `A tau`/`QCouplings rho sigma tau` (plain
  set application), even though they're logically equivalent** — after
  destructuring `compact_EVT_min`'s result as `[tau0 Htau0in Htau0min]`,
  `Htau0in : tau0 \in QCouplings rho sigma` needs `rewrite inE` (or `move:
  Htau0in; rewrite inE => Htau0in`) before `case: Htau0in => [Hdens [HptR
  HptL]]` can destructure it into `QCouplings`'s defining conjunction. Same
  fix needed to instantiate `Htau0min` (`forall t, t \in A -> ...`) at a
  specific `t` known only via plain set membership — supply `t \in A`'s
  proof as `by rewrite inE` rather than trying to feed the plain-membership
  proof directly.
- **Squeezing the attained value to exactly the infimum uses two different
  `ereal_inf` lemmas, one per direction, not one "attained ⟹ equals inf"
  lemma (none exists ready-made for this exact shape):**
  `ereal_inf_lbound S : lbound S (ereal_inf S)` (i.e. `S x -> ereal_inf S <=
  x`) gives `0 <= f tau0` directly from `(f tau0) \in` the image set (via
  `exists tau0`) and `HT0 : ereal_inf S = 0`, no destructuring of
  `compact_EVT_min`'s minimality needed for this half. The other half —
  `f tau0 <= 0` — needs the *minimality* fact and goes through
  `ereal_infP S x : reflect (forall y, S y -> x <= y) (x <= ereal_inf S)`
  backward: supply the "`f tau0` is a lower bound of the whole image set"
  proof (from `Htau0min` applied at each `t` witnessing a point of the
  image set, via `lee_fin` to cross from the real `<=` `Htau0min` gives to
  the `\bar R`-valued one `ereal_infP` wants) to conclude `(f tau0)%:E <=
  ereal_inf S = 0`. Then `apply/eqP; rewrite eq_le Hle0 H0le.` (real-order
  antisymmetry, lifted to `\bar R`, works the same way) closes `f tau0 = 0`.
- **A bare numeral `0` written where `Local Open Scope ereal_scope.` is the
  ambient scope is NOT the generic polymorphic ring `0` — it is
  monomorphically pinned to `\bar R`'s zero, and a `:> R` type ascription
  on the *statement* does not redirect it.** Concretely: `have Hf0' :
  complex.Re (\tr (tau0 *m Pasym d)) = 0 :> R.` fails to even state,
  erroring "The term 0%R has type \bar ?t while expected type R" — `0`'s
  notation, once resolved via the open `ereal_scope`, denotes a term
  already committed to living in some `\bar _` structure, and the trailing
  `:> R` ascription (applied to the whole equality, after the fact) cannot
  retroactively change what `0` already elaborated to. **Fix: avoid stating
  the real-valued fact as its own `have ... : ... = 0`-shaped goal at all
  when `ereal_scope` is open near the same proof.** Instead derive it
  directly as a *term* via `EFin_inj` applied to the already-proved `\bar
  R`-level fact: `have Hf0' := EFin_inj Hf0.` (where `Hf0 : f tau0 = 0 :>
  \bar R`, itself fine since that `0` and its ambient type genuinely agree)
  — `EFin_inj : injective (@EFin R)`, and Coq infers the resulting real
  equation's exact statement from `Hf0`'s shape rather than from re-parsing
  a fresh `0` under the wrong scope. This is a new instance of the
  recurring "don't fight elaboration, restate as a `have :=` term instead"
  family of gotchas (compare §4a's `ball`-unfolding note), specific to
  scope-pinned numeral literals rather than canonical-structure rewrite
  paths.

The rest of this document (§2 onward) is preserved below as-built history.

---

**Status update (previous session): §5.3 AND §5.4 are now both fully DONE.**
The session that picked this up at "§5.4's closedness half remains" (see §6,
old revision) finished all four closedness facts (`hermsymmx`, `psdmx`,
trace = 1, and the `ptraceR`/`ptraceL` fibers) and assembled them with the
already-done boundedness fact into `QuantumOptimalTransport.QCouplings_compact
: compact (QCouplings rho sigma : set 'M[C^o]_(d * d))` — **the couplings of
any `(rho, sigma)` form a compact set**, i.e. §5.3+§5.4's target is proved in
full, not just planned. All new lemmas are in `src/Compactness.v` (generic
topology infrastructure plus the four closedness facts) and
`src/QuantumOptimalTransport.v` (`QCouplings_closed`, `QCouplings_bounded`,
`QCouplings_compact`, at the end of the file, after `coupling_Pasym_zero_eq`).
`just rebuild` is clean; `Print Assumptions QCouplings_compact` shows only the
standard `boolp`/Stdlib-reals classical/choice axioms this whole development
already relies on (no stray `Admitted`/`Axiom`). **Resume at §5.5** (continuity
of the objective `tau |-> Re (Tr[tau P_asym(d)])`) — see the updated §6 at the
bottom of this document for specifics and new gotchas found this session
(most importantly: a *second*, independent instance of the "`t*)` ends a
doc-comment early" gotcha from §4c, and an implicit-argument trap specific to
`in1W`/`preimage_closed`-style lemma application — both detailed in the new
§4d below). Do not re-derive anything in `Compactness.v` above the new
"§5.4 closedness" section, or `QCouplings_closed`/`_bounded`/`_compact` in
`QuantumOptimalTransport.v` — all of it is done, tested, and building.

**Paper cross-check (done this session):** `docs/papers/on-quantum-optimal-transport.pdf`
is actually Cole, Eckstein, Friedland & Życzkowski, "On Quantum Optimal
Transport", *Math. Phys. Anal. Geom.* 26:14 (2023) — **not** the
Müller-Hermès arXiv:2211.11713 paper this doc's §1 heading below cites; that
citation looks like a mislabel from an earlier session (possibly the two
papers are close companions — Cole et al.'s abstract mentions a companion
paper — but they are not the same document, and only the Cole et al. PDF is
actually present in the repo to check against). Reassuringly, Cole et al.'s
own notation lines up closely with this formalization: their `C^Q` cost
matrix is exactly this repo's `Pasym` (the antisymmetric-subspace
projector), and their Def. (1.4) defines `T_C^Q(rho^A,rho^B)` as a **`min`**
(not `inf`) over the coupling set `Gamma^Q(rho^A,rho^B)` — i.e. the paper
itself takes attainment of the optimum for granted. Their own proof of
continuity of `T_C^Q` (proof of their Prop. 2.2, p. 10) spells out exactly
why: "the set of density matrices of a fixed dimension is a compact set...
Gamma^Q(rho^A,rho^B), viewed as a fiber over (rho^A,rho^B), is a compact
convex set" — this is precisely the Heine–Borel-on-`'M[C]_(m,n)` +
closedness-of-the-coupling-fiber argument this document's §5.3/§5.4 already
plans, so the mechanization strategy below is confirmed to be the right
one, not a detour. The paper does not spell out the Heine–Borel argument
itself (it treats "density matrices of fixed dimension form a compact set"
as unremarkable background fact), so there's no additional proof detail to
mine from it for §5.3 onward — the informativeness of the cross-check was
in confirming the *strategy*, not in supplying missing proof steps.

## 1. The math goal

`T` (Definition 1.1 of Müller-Hermès, "On the monotonicity of a quantum
optimal transport cost", arXiv:2211.11713) is defined in
`src/QuantumOptimalTransport.v` as an `ereal_inf` over couplings:

```coq
Definition T (d : nat) (rho sigma : 'M[C]_d) : \bar R :=
  ereal_inf [set (complex.Re (\tr (tau *m Pasym d)))%:E | tau in QCouplings rho sigma].
```

We already have (proved, in `src/QuantumOptimalTransport.v`):

```coq
Theorem coupling_Pasym_zero_eq (d : nat) (rho sigma : 'M[C]_d)
    (tau : 'M[C]_(d * d)) :
  is_density tau -> ptraceR tau = rho -> ptraceL tau = sigma ->
  complex.Re (\tr (tau *m Pasym d)) = 0 -> rho = sigma.
```

i.e. *if some coupling achieves the value 0 exactly*, `rho = sigma`. The
remaining gap to the full, unconditional

```coq
Theorem T_zero_eq (d : nat) (rho sigma : 'M[C]_d) : T rho sigma = 0 -> rho = sigma.
```

is showing the infimum in `T`'s definition is **attained** by some coupling
— i.e. build a witness `tau` and feed it to `coupling_Pasym_zero_eq`. This
is a genuine real-analysis fact (compactness of the coupling set + extreme
value theorem), not pure algebra, and it is what this session was building
when it ran out of a reasonable stopping point.

**Do not re-derive `coupling_Pasym_zero_eq` or the `PSD.v` lemmas** — they
are done and tested. Only the attainment argument remains.

## 2. Repo layout / what's already done

```
src/Prelude.v                  -- C := R[i] (R = Stdlib reals via Rstruct), base imports
src/Compactness.v              -- Real-analysis infrastructure; now imports PSD (see §4c).
                                   See §4/§4c below for exact contents.
src/Tensor.v                   -- kronmx, ptraceL/ptraceR
src/QuantumStates.v             -- psdmx, is_density
src/PSD.v                      -- psd_quad_zero_mx (the algebraic core, DONE, do not touch)
                                   plus the §5.4 boundedness lemmas (is_density_entry_le1
                                   etc., see §4c) added in the session that closed
                                   boundedness. Also DONE, do not touch.
src/SymAsym.v                  -- flipmx, Pasym, Pasym_herm, Pasym_idem
src/QuantumOptimalTransport.v  -- T, T_sym, coupling_Pasym_zero_eq
```

`_CoqProject`'s file list is `Prelude, Compactness, Tensor, QuantumStates, PSD,
SymAsym, QuantumOptimalTransport` (left as-is, cosmetic only — see §4c: the
*actual* build order, computed by `coqdep` from `Require` statements, is
`Prelude, QuantumStates, PSD, Compactness, Tensor, SymAsym,
QuantumOptimalTransport`, since `Compactness.v` now imports `PSD.v`). The
whole project builds clean (`just rebuild`).

Everything committed so far is **uncommitted** in the working tree (the user
asked not to auto-commit). `git status` will show modified
`QuantumOptimalTransport.v`/`SymAsym.v`/`_CoqProject` and new
`Compactness.v`/`PSD.v`. Leave commits to the user unless asked.

## 3. CRITICAL environment gotchas (read before running anything)

### 3.1 The `rocq` MCP tool's `pet` process is unusable here — don't bother with it

`mcp__rocq__rocq_start` / `rocq_check` / `rocq_query` etc. all route through
a persistent `pet` subprocess whose `PATH` was captured at server-launch
time, **before** `direnv`/the flake devShell was loaded. That `pet` resolves
a *different*, mathcomp-less `rocq` binary and cannot find MathComp at all
(`Cannot load mathcomp.boot.ssreflect`). Do not waste time on it. Instead:

**Use `Bash` directly, always prefixing with the devShell's `rocq` on PATH**:

```bash
export PATH="/nix/store/pgccfpikmb18lbwb2lkqw9jdv2m314j8-rocq-with-packages-9.1.1/bin:$PATH"
```

(Confirm this exact store path is still valid by running `eval "$(direnv export bash)"`
once in the repo root and checking `which rocq`; the hash can change if the
flake is updated. If it changed, re-derive it that way.)

With that PATH prefix, two workflows work well:

- **Batch compile a whole file**: `rocq c -Q src QOT -w -notation-overridden -w -ambiguous-paths -w -redundant-canonical-projection src/Foo.v`
  (matches the project's own warning flags). Use this to check a real file
  after editing it.
- **Interactive iteration on a lemma**: write a self-contained `.v` fragment
  to a scratch file (your scratchpad dir), and pipe it into `rocq repl`:
  ```bash
  rocq repl -Q src QOT -w -notation-overridden -w -ambiguous-paths -w -redundant-canonical-projection < scratch.v
  ```
  Put `Show.` after tactics you want to inspect; grep the output for
  `Error` to find where something broke. This was the effective loop used
  all session — **always start each scratch fragment with**
  `From QOT Require Import QuantumOptimalTransport.` (or whichever QOT file
  has what you need) so you get the project's actual `C`/`R`/lemmas, not a
  generic mathcomp-only context. Remember every `Lemma`/`Goal` needs an
  explicit `Proof.` line — a missing one causes a confusing cascade of
  "illegal begin of toplevel" errors on all following lines, which looks
  like something else broke.

`just build` / `just rebuild` also work fine via Bash with the PATH prefix
(the `just` recipes call `direnv`-aware `rocq` themselves once `direnv` has
primed `.direnv/`, which it already has in this repo).

### 3.2 `C`/`R` need `^o` to get a topology instance at all

This is the single biggest time-sink this session. QOT's `C := R[i]` with
`R` from `mathcomp.reals_stdlib.Rstruct` (Stdlib reals). Plain `R` and `C`
**do not** resolve as `pseudoMetricType`/`topologicalType` even after
`Import numFieldTopology.Exports.`:

```coq
Check (fun (x y:R)(e:R) => ball x e y).   (* FAILS: PseudoMetric.sort ?s mismatch *)
Check (fun (x y:R^o)(e:R) => ball x e y). (* WORKS *)
```

`mathcomp.analysis.topology_theory.num_topology` registers the topology
instances on `R^o` / `C^o` (a "regular copy" type alias,
`GRing.regular_lmodType`-style), not on `R`/`C` directly — this is a
deliberate mathcomp-analysis pattern to avoid canonical-structure diamond
conflicts. `R^o` and `R` (resp. `C^o`/`C`) are the *same* carrier and
interconvert silently in most contexts (e.g. `'M[C]_(m,n)` values coerce
into `'M[C^o]_(m,n)` fine), but **any lemma about `ball`/`nbhs`/`continuous`
needs the `^o` spelling** at the type it's stated over. `C^o : numClosedFieldType`
and `R^o : realType` typecheck directly, so this composes fine with the rest
of the algebraic hierarchy.

Also: for `x,y : C^o`, `ball x e y` needs `e : C` (**not** `e : R`) — the
ball radius type is *the field itself*, since mathcomp's generic
`numFieldType` framework doesn't have a separate "real" companion type; a
complex "distance" is still typed `C` even though (by `lecE`) `0 <= z : C`
forces `Im z = 0` so it behaves like a real. See `Re_continuous` in
`Compactness.v` for the pattern of crossing between a `C`-radius ball and an
`R`-radius ball via `e%:C` and `ltcR`.

### 3.3 `rewrite` needs a `[X in ...]` selector when canonical-structure paths differ

Repeatedly, a lemma like `mx_normrE : mx_norm x = \big[maxr/0]_ij ...` (or
`mx_normE`, or `conjC`-related generic morphism lemmas like `raddfN`) would
fail with "LHS does not match any subterm of the goal" even though the goal
*visibly* contained exactly that pattern (as `` `|A - B| ``, printed via
notation). The fix is almost always: target the occurrence explicitly with
an `in`-selector so elaboration unifies against that specific subterm
instead of trying (and failing) a purely syntactic head match:

```coq
rewrite [X in X < e]mx_normrE.   (* works *)
rewrite mx_normrE.               (* "LHS does not match" *)
```

Related: `!mxE` (repeat) is very often needed where a single `mxE` leaves a
residual unreduced subterm (e.g. `(A - B) (i,j).1 (i,j).2` after one
`mxE`) — `by rewrite !mxE.` closes goals that a bare `rewrite mxE.` does
not, because the *second* pass both reduces the pair projections **and**
turns matrix subtraction into scalar subtraction in the *same* subtraction
notation on both sides (mixing `x - y` and `x + (- y)` forms blocks `apply`/
`exact` unification even though they're definitionally equal).

Also: generic morphism lemmas (`raddfN`, `raddfD`, `rmorphM`, ...) applied
via `rewrite` produce a term that goes through a *different* (though
convertible) canonical-structure projection path than a bare `conjC`/`Re`/
etc. written directly, which breaks later syntactic `rewrite` matching. The
fix used throughout `PSD.v` (see `conjC_opp`, `conjC_add`) is to *restate*
the generic fact as its own tiny lemma using the plain head symbol, proved
via `exact: raddfN` (which type-checks up to conversion even though
`rewrite raddfN` wouldn't match), then use *that* restated lemma for all
subsequent rewrites. Reuse this pattern for any new generic-morphism need.

### 3.4 `\near F, P` needs `F` to be a bound name, and `P` refers to the point by reusing `F`'s name

```coq
\near nbhs x0, P x        (* syntax error: "This expression should be a name" *)
```
Fix: `pose F := nbhs x0. have HF : Filter F := nbhs_filter x0.` first, then
write `\near F, P F` (yes — reuse the filter's own name `F` inside `P` to
refer to "the nearby point"; this matches how `cvg_ballP` itself is stated:
`\near F, ball y eps (f F)`). See `continuous_into_mx` and `Re_continuous`
in `Compactness.v` for two full worked examples of this pattern, including
combining several `\near F, ...` facts with `filter_forall` (finite
conjunction) and closing a goal with `filterS` (monotonicity) instead of
`near=> x; ...; near: x` when the goal after introducing `x` depends on
further-bound variables (`near: x` refuses to generalize past them — the
`filterS`-based restructuring in `continuous_into_mx`'s last three lines is
the fix; copy that pattern rather than fighting `near=>`/`near:` again).

### 3.5 `Set Implicit Arguments` changes argument counts — check with `About` before `apply: lemma _ _ eps0`

After `Set Implicit Arguments`, which type/dimension arguments become
implicit is **not** uniform (roughly: implicit iff inferable from a later
explicit argument's type). Guessing the number of `_`s to supply wastes many
cycles. Always run `About lemma_name.` (or check the error message, which
usually shows the *actual* expected type at the mismatched position) before
chaining `apply: (lemma _ _ ... proof_term)`. Example from this session:
`mx_ball_coord`'s `A B` stayed explicit even though `K m n` became implicit,
so the correct call was `mx_ball_coord _ _ eps0` (two underscores for `A
B`), not `mx_ball_coord eps0` or six underscores.

### 3.6 No `ring` tactic for `C`

`ring`/`field` are not set up for QOT's `C`
("Cannot find a declared ring structure"). Any polynomial identity needs to
be proved by hand via `mulrDl`/`mulrDr`/`mulrBl`/`mulNr`/`mulrN`/`mulrNN`/
`opprD`/`addrA`/`addrC`/associativity-commutativity juggling. See
`PSD.v`'s `quad_identity` for a fully worked (if tedious) example of this
style — expect this kind of grind for the Cauchy–Schwarz boundedness lemma
in §5.4 below.

### 3.7 Import list that actually gets you a working topology context

```coq
From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp Require Import matrix.
From mathcomp Require Import boolp classical_sets reals topology normedtype.
From mathcomp Require Import real_closed.complex.   (* only if you need complex.Re/Im directly *)
Import numFieldTopology.Exports.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Import Order.TotalTheory.                            (* for bigmax_ltP/bigmax_geP over Num.max *)
```
If you need `{nonneg R}` / `%:nng` / `%:num` notations (rarely needed —
`PSD.v` avoided them, prefer that), you additionally need
`From mathcomp Require Import interval_inference. Import Itv.Exports.` and
**must** have `Local Open Scope ring_scope.` already active or the notation
still won't resolve.

`complex.Re` (the raw `R[i] -> R` field projector) gets shadowed by
`Num.Theory.Re` (`C -> C`, stays in the same field) once `Import
Num.Theory` is in scope with a generic name `Re`. Always write
`complex.Re` qualified when you want the real *projector* landing in `R`.

## 4. Exact state of `src/Compactness.v` right now

```coq
(* imports as in §3.7, plus `From QOT Require Import Prelude.` and
   `From mathcomp Require Import interval_inference. Import Itv.Exports.`
   (needed for {nonneg K}/nonnegP -- see the mx_ball_coord comment below) *)

Lemma mx_ball_coord (K : numFieldType) (m n : nat) (A B : 'M[K]_(m,n)) (e:K) :
  0 < e -> (ball A e B <-> forall i j, ball (A i j) e (B i j)).

Lemma continuous_into_mx (X : topologicalType) (K : numFieldType) (m n : nat)
    (f : X -> 'M[K]_(m,n)) (x0 : X) :
  (forall i j, {for x0, continuous (fun x => f x i j)}) ->
  {for x0, continuous f}.

Lemma Re_continuous : continuous (fun z : C^o => complex.Re (z:C) : R^o).

(* added in the session that did §5.1/§5.2 below *)
Lemma normc_ge_Im (x : C) : `|complex.Im x|%:C <= `|x|.
Lemma Im_continuous : continuous (fun z : C^o => complex.Im (z:C) : R^o).

Lemma sqrtr_add_le_add_sqrt (a b : R) : sqrtr (a ^+ 2 + b ^+ 2) <= `|a| + `|b|.
Lemma e_split (e : C) : 0 < e -> e = (complex.Re e)%:C /\ 0 < complex.Re e.
Lemma Complex_continuous : continuous (fun p : R^o * R^o => Complex p.1 p.2 : C^o).

(* added in the session that did §5.3 step 4 below *)
Lemma Complex_sub (K : nzRingType) (a b c d : K) :
  Complex a b - Complex c d = Complex (a - c) (b - d) :> K[i].
Lemma Complex_mx_continuous (m n : nat) :
  continuous (fun PQ : 'M[R^o]_(m,n) * 'M[R^o]_(m,n) =>
    \matrix_(i,j) (Complex (PQ.1 i j : R) (PQ.2 i j : R) : C^o) : 'M[C^o]_(m,n)).

(* added in the session that did §5.3 step 5 -- THIS closes §5.3 entirely *)
Lemma mxvec_index_inj (m n : nat) :
  injective (fun ij : 'I_m * 'I_n => mxvec_index ij.1 ij.2).
Lemma mx_norm_vec_mx (K : numFieldType) (m n : nat) (v : 'rV[K]_(m*n)) :
  mx_norm (vec_mx v) = mx_norm v.
Lemma mx_norm_mxvec (K : numFieldType) (m n : nat) (A : 'M[K]_(m,n)) :
  mx_norm (mxvec A) = mx_norm A.
Lemma vec_mx_continuous (K : numFieldType) (m n : nat) : continuous (@vec_mx K m n).
Lemma box_rV_compact (R : realType) (p : nat) (M : R) : 0 <= M ->
  compact [set v : 'rV[R]_p | mx_norm v <= M].
Lemma box_mx_compact (R : realType) (m n : nat) (M : R) : 0 <= M ->
  compact [set A : 'M[R]_(m,n) | mx_norm A <= M].
Lemma mx_norm_ge_entry (K : numFieldType) (m n : nat) (A : 'M[K]_(m,n)) i j :
  `|A i j| <= mx_norm A.
Lemma mx_norm_le (K : realDomainType) (m n : nat) (A : 'M[K]_(m,n)) (c : K) :
  0 <= c -> (forall i j, `|A i j| <= c) -> mx_norm A <= c.
(* THE §5.3 GOAL, now proved: *)
Lemma mx_bounded_closed_compact (m n : nat) (A : set 'M[C^o]_(m,n)) :
  bounded_set A -> closed A -> compact A.
```

All are proved and the file compiles (`rocq c -Q src QOT ... src/Compactness.v`
is clean, and it's wired into `_CoqProject` / `just rebuild`). These are
real, reusable building blocks — do not redo them. §5.1, §5.2 and now all of
§5.3 are DONE (see §4a for gotchas hit while proving §5.1–§5.3 step 4, and
§4b for gotchas hit while proving §5.3 step 5). **`mx_ball_coord` and
`continuous_into_mx` were WIDENED in an earlier session from
`K : realFieldType` to `K : numFieldType`** (a strict generalization, same
names, old call sites unaffected) — see the first §4a bullet below.

**§5.3 step 5 (general closed+bounded subset of `'M[C]_(m,n)` is compact,
i.e. `mx_bounded_closed_compact`) is DONE**, and via a route noticeably
*more economical* than either sub-plan originally sketched for it (the
"per-entry disk decomposed via a two-index `rV_compact`" plan, or a bespoke
Tychonoff argument): it goes directly through the real/imaginary
decomposition already built for §5.3 step 4 (`Complex_mx_continuous`).
Concretely: pull a real bound `Mr` out of the `bounded_set A` hypothesis
(picking `Mr := `|Re M| + 1` specifically so `0 <= Mr` holds
*unconditionally* — no case split needed on whether `A` is empty, which
was the obvious trap here); split every `tau ∈ A` entrywise into
real/imaginary parts each bounded by `Mr` (via `normc_ge_Re`/`normc_ge_Im`,
already available from §5.1/§5.2); note `A` is therefore a subset of the
continuous image (under `Complex_mx_continuous`) of a compact "box"
`D := [mx_norm <= Mr] `*` [mx_norm <= Mr]` in `'M[R^o]_(m,n) *
'M[R^o]_(m,n)` (compact via `compact_setX` + a new `box_mx_compact`, itself
Heine-Borel for real matrices, transported up from the library's
row-vector-only `bounded_closed_compact` via a norm-preserving `vec_mx`
bijection — see §4b); conclude with `subclosed_compact`. No new Tychonoff
machinery, no per-entry disk lemma, no reindexing over a two-index product
`rV_compact` variant — all of that turned out to be unnecessary once the
`Complex_mx_continuous`-based route was tried directly. Resume at §5.4.

### 4a. New gotchas found while doing §5.1–§5.3 step 4 (read before continuing)

- **CORRECTED THIS SESSION, read before trusting any older note that says
  otherwise: `mx_ball_coord`/`continuous_into_mx` generalize cleanly to
  `K : numFieldType` (including `K := C^o`), because `mx_norm` is *defined*
  via a `bigmax` over `{nonneg K}` (see `mx_normE`), not over `K` itself,
  and `{nonneg K} : orderType` holds *generically* for any `numDomainType`
  K — checked directly: `Check ({nonneg C} : orderType _)` succeeds, even
  though `Check (C : Order.Total.type _)` fails. (Makes sense: the nonneg
  cone of any numeric field is always order-isomorphic to nonneg reals via
  its norm, totally ordered, regardless of whether the field itself is.)
  The trap is `mx_normrE` (`mx_norm x = \big[maxr/0]_ij ...`, reformulated
  back at the bare-`K` level via `maxr`) — THAT one genuinely needs
  `K : realDomainType` and is a dead end for `K := C`. The old
  `mx_ball_coord` used `mx_normrE`; the fix is to instead go through
  `mx_normE` (the raw, always-true definitional equation) + `nonnegP`
  (splits `0 < e : K` into a `{nonneg K}` witness) + `num_lt`/`num_le`
  (relate `{nonneg K}`-level comparisons to their `%:num`-projected
  `K`-level counterparts) + `bigmax_ltP`/`bigmax_geP` applied at the
  `{nonneg K}` level — exactly the technique `mx_norm_ball`'s own proof (in
  `matrix_normedtype.v`) already uses internally, generically, without
  ever needing `K` itself to be totally ordered. Copy the current
  `mx_ball_coord` proof in `Compactness.v` verbatim as the template for any
  similar "entrywise ⟺ whole-matrix" fact you need over `C` in §5.4+.
  **Do not re-attempt the old "build a bespoke `Complex_mx_continuous`
  from raw `cvg_ballP` + `filter_forall` over `i,j`, avoiding
  `continuous_into_mx` entirely" plan** — it's unnecessary now that
  `continuous_into_mx` itself works for `K := C^o`; composing it with
  `coord_continuous` and `Complex_continuous` entrywise is enough (see
  `Complex_mx_continuous`'s proof), and is much shorter than the bespoke
  route would have been.
- **`Complex a b` for `a b : R^o` elaborates at type `R^o[i]`, NOT `C^o`**
  — these are different (though carrier-isomorphic) types, since `(R^o)[i]`
  and `(R[i])^o` apply `^o`("regular copy") and `[i]`("complex numbers
  over") in different orders, and only the latter (`= C^o`) has the
  registered `ball`/topology instance. `Check (fun (a b:R^o) => Complex a b
  : C^o)` outright fails to typecheck if `a`,`b` are used as-is. **Fix**:
  cast down to bare `R` before applying `Complex`, i.e. always write
  `Complex (a : R) (b : R)` (not `Complex a b`) when `a b : R^o` — since
  `R^o` and `R` share the same carrier, this cast is free, and the result
  lands cleanly in `R[i] = C`, coercing to `C^o` wherever needed from
  there. This bit `Complex_mx_continuous` hard (see its proof for the
  fully-worked pattern: `Complex (PQ.1 i j : R) (PQ.2 i j : R)`
  throughout, never bare `Complex (PQ.1 i j) (PQ.2 i j)`).
- **A scalar-level `ball` built through `numFieldTopology`'s own
  registration for `C^o` does NOT `rewrite -ball_normE` cleanly, even
  though it's definitionally the exact same fact `ball_normE` describes.**
  Concretely: `ball (Complex a b) e (Complex c d)` (for `a b c d : R`)
  fails `rewrite -ball_normE` with "RHS does not match any subterm",
  despite `rewrite -ball_normE` working fine on a goal like `ball (x:C^o)
  e y` for a bare variable `x`. The difference: `numFieldTopology.v`
  registers `C^o`'s pseudoMetric via its own `NumField_sort`-tagged
  canonical path, which isn't literally the same registration chain
  `ball_normE` (from `pseudometric_normed_Zmodule.v`, stated for
  `pseudoMetricNormedZmodType`) expects — they're provably (definitionally)
  the same fact but syntactically different rewrite targets, and which
  path a given `ball` term took depends on exactly how its arguments were
  elaborated (confirmed via `Set Printing All` — not obvious from the
  pretty-printed goal, which looks identical either way). **Fix: don't
  fight this with `rewrite` at all.** Instead prove the needed bound as
  its own free-standing `have`, typed directly in the unfolded
  `` `|_ - _| < _ `` form (which typechecks fine on its own, no rewriting
  needed since you're *stating* it that way, not *deriving* it via
  rewrite), then close the actual (still-folded) `ball` goal with a bare
  `exact: that_have` — this works unconditionally via definitional
  conversion, regardless of which canonical path the goal's `ball` took.
  This is the same "don't fight it, just state the end form and `exact`"
  principle behind how `Re_continuous`/`Im_continuous` originally worked
  around the "bare `rewrite /ball_ /=` is a no-op" gotcha (§4a below/old);
  `Complex_mx_continuous`'s proof is the fully-worked example of applying
  it when a straightforward `have -> : ... by [].` (which worked fine for
  `Complex_continuous`'s simpler, non-matrix-entry case) does NOT work.
- **Scalar ball on `C`/`R` does NOT unfold via bare `rewrite /ball_ /=`**,
  contrary to what it looks like `Re_continuous`'s proof does. Tested
  directly: `Goal forall (x y:C^o)(e:C), ball x e y. rewrite /ball_ /=.`
  makes **zero progress** (goal unchanged). `Re_continuous`'s two
  `rewrite /ball_ /=` lines are actually no-ops — the proof after them
  works anyway because the *later* steps (`le_lt_trans`, `rewrite ltcR`)
  typecheck via definitional equality/conversion, not via what `rewrite`
  displays. **If you want `ball x e y` to actually rewrite/display as**
  `` `|x - y| < e ``, **you must go through** `ball_normE : ball_ normr =
  ball` **backwards first**: `rewrite -ball_normE /ball_ /=.` (confirmed:
  this actually changes the goal, unlike bare `/ball_`). Prefer this
  explicit form in new proofs — it's more robust and easier to debug than
  relying on conversion. Also watch out: `move: H1 H2; rewrite -!ball_normE
  /ball_ /= => H1 H2.` (with `!` = repeat) will unfold `ball` **everywhere
  it appears, including in the main goal if the goal also contains a bare
  `ball`** — don't then try to unfold the main goal again with a second
  `rewrite -ball_normE`, it'll fail with "RHS does not match any subterm"
  because there's nothing left to unfold.
- **`Set Implicit Arguments` silently made `e_split`'s `e : C` argument
  implicit** (per the §3.5 gotcha, already documented, but this is a fresh
  concrete instance worth flagging): `Lemma e_split (e : C) : 0 < e -> ...`
  compiles fine, but because `e` is inferable from the *type* of the second
  (proof) argument, it becomes implicit under `Set Implicit Arguments`
  (active in `Compactness.v`). So the correct call is `e_split e0` (one
  arg), **not** `e_split e e0` — the latter type-errors confusingly ("e has
  type C but expected is_true (0 < ?e)"), because the explicit `e` you
  supplied gets matched against the *proof* argument slot. This bit twice:
  scratch files without `Set Implicit Arguments` needed `e_split e e0`,
  but the real file (which has the flag on) needed `e_split e0` — always
  test lemma call sites in a scratch file that mirrors the target file's
  actual flags/opens, not a bare minimal one, or double check via `About`
  right before wiring a new lemma into `Compactness.v` itself.
- **`ler_wpDl`/`splitr`/`ltrD` are the useful real-arithmetic lemma names**
  found this round (mathcomp naming isn't always guessable): `ler_wpDl :
  0<=x -> y<=z -> y<=x+z`; `splitr : x = x/2+x/2` (rewrite *forward*, with
  an `[X in ...]` selector, to turn a bound `... < d` into `... < d/2+d/2`
  — using `-[d]splitr` backward is wrong, since backward rewrite matches
  splitr's *RHS* `x/2+x/2` pattern, which `d` doesn't look like); `ltrD :
  x<y -> z<t -> x+z<y+t`; `real_normK : x \is Num.real -> `|x|^+2 = x^+2`
  (use `real_normK (num_real a)` for any `a : R`, since every element of a
  real field is real).

### 4b. New gotchas found while doing §5.3 step 5 (read before continuing to §5.4)

- **A compiled module's `Require Import` of a mathcomp library does NOT
  transitively re-export that library's notations to a file that later
  `Require`s the compiled module.** Concretely: `From QOT Require Import
  Compactness.` alone, in a *fresh* scratch file, does **not** give you the
  `'rV[K]_n` notation (or any other bare mathcomp notation), even though
  `Compactness.v` itself does `From mathcomp Require Import matrix.` —
  because that `Import` inside `Compactness.v` only affects *its own*
  compilation, and is not re-exported (no `Export`) to files that merely
  `Require` the resulting `.vo`. Symptom: `'rV[K]_p` fails to parse at all
  ("`[lconstr] expected after ':'`"), even though the exact same notation
  works fine inside the real project files. **Fix**: any scratch file that
  needs both project lemmas (via `From QOT Require Import Compactness.`)
  *and* bare mathcomp notations must **also** redo the full `From mathcomp
  Require Import ...` block from §3.7 itself, on top of the `QOT` import —
  do this from now on for every scratch fragment that uses `'rV`/`'M`
  notation directly (as opposed to just calling already-defined QOT
  lemmas that happen to mention those types).
- **Test scratch fragments with the exact same `Set Implicit Arguments`
  flag as the real target file, always, no exceptions** (a sharper
  restatement of the §4a/§3.5 warning, from a concrete new instance): a
  lemma like `mx_norm_ge_entry (K : numFieldType) (m n : nat) (A :
  'M[K]_(m,n)) i j : ...`, called positionally as `mx_norm_ge_entry tau i
  j`, type-errors ("tau has type 'M_(m,n) while expected numFieldType")
  in a scratch file *without* `Set Implicit Arguments` (where `K` stays
  explicit), yet works fine with it on (where `K` becomes implicit,
  inferred from `A`'s type). Since `Compactness.v` has the flag on, a
  scratch file without it will send you chasing a phantom bug. Always add
  `Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit
  Defensive.` to any scratch fragment testing something destined for this
  file.
- **`'M[C]_(m,n)` (bare `C`, no `^o`) does not resolve as a
  `topologicalType`/`compact`-able type at all** — same underlying issue
  as scalar `C` needing `^o` (§3.2), but easy to forget applies to the
  matrix type too: `compact A` for `A : set 'M[C]_(m,n)` fails to
  typecheck ("expected Topological.sort ?T"); it must be `A : set
  'M[C^o]_(m,n)`. `'M[K]_(m,n)` for a *variable* `K : numFieldType`
  parameter is fine either way (no `^o` needed there, since the topology
  instance is registered generically over the `numFieldType` parameter,
  not over a fixed problematic type like `C`/`R` — this is why
  `mx_ball_coord`/`continuous_into_mx`/`box_mx_compact` etc. above are all
  stated with a bare `K : numFieldType`/`realType` parameter with no
  `^o`; only concrete, already-`^o`-needing fields like `C`/`R` force it).
- **`apply/cvg_ballP` fails outright on a bare `'M[K]_(m,n)`-typed domain
  point, even for something as trivial as `continuous (@id 'M[K]_(m,n))`**
  — confirmed by direct test: `move=> v0. apply/cvg_ballP => e e0.`
  produces "No assumption in (Filter [set P | exists2 i, ...])" instead of
  introducing `e`/`e0`. The reason: `'M[K]_(m,n)`'s registered `nbhs`
  unfolds to an awkward finite-product/`exists2`-shaped filter-base
  formula (structurally resembling `product_topology`'s nbhs, not a plain
  ball-based one), which `cvg_ballP`'s view application chokes on, even
  though `ball` itself (used by `mx_ball_coord` etc.) is registered
  cleanly via `mx_norm`. **Never call `cvg_ballP`/`nbhs_ballP` directly on
  a bare matrix-typed point.** Instead always go through
  `continuous_into_mx` (continuity INTO a matrix type, reduced to
  entrywise continuity via `coord_continuous`) for the domain direction
  too, by making the matrix type the *source* of a trivial per-entry
  projection map, exactly as `vec_mx_continuous`'s proof in `Compactness.v`
  does: `vec_mx x i j` is *literally* `x 0 (mxvec_index i j)` (one
  `coord_continuous` fact), which sidesteps ever touching `cvg_ballP` on
  the matrix type at all. This is a stronger, more general version of the
  advice already given for `Complex_mx_continuous`'s construction.
- **Proving `mx_norm (vec_mx v) = mx_norm v`** (needed to transport
  Heine–Borel from row vectors to matrices) reduces to a `bigop` `reindex`
  along the bijection `mxvec_index : 'I_m * 'I_n -> 'I_(m*n)` (paired with
  the forced-`ord0` trivial row index) — but getting the *bijectivity side
  goal* discharged is fiddly. **Do not hand-build the inverse function and
  fight `{on _, cancel _ & _}`/`{in _, cancel _ & _}` unfolding** (both
  `curry_mxvec_bij`'s own packaged witness and a from-scratch
  `enum_val`/`cast_ord`-based inverse were tried and got bogged down in
  `surjective_pairing`/`ord1` rewriting mismatches). **Instead**: prove
  plain `injective (fun ij => (ord0, mxvec_index ij.1 ij.2))` directly
  (short: compose `can_inj cast_ordK` with `enum_rank_inj`, see
  `mxvec_index_inj`), then get the "on"-qualified bijectivity `reindex`
  wants via `apply: onW_bij; apply: inj_card_bij` (the latter needs only
  injectivity plus a *cardinality* inequality, dischargeable by `rewrite
  !card_prod !card_ord mul1n` — much less fiddly than constructing and
  verifying an inverse function's cancellation by hand). This is the
  general pattern to reuse for any future "reindex along a
  known-injective, same-cardinality map between finite index types" need.
- **`bigmax_leP`'s "start value" side-condition behaves very differently
  depending on which `mx_norm` characterization you rewrite through.**
  Going through `mx_normE` (the generic `{nonneg K}`-level definition,
  needed for `K := C`) leaves a side-goal `widen_itv 0%:itv <= c` at the
  `{nonneg K}`/interval-inference level that does **not** auto-close with
  `//` even when `c : {nonneg K}` is directly nonneg by type (unlike the
  strict-`<` case in the already-working `mx_ball_coord`, where an
  in-context `0 < e` hypothesis of the *matching* post-substitution type
  happens to close it) — chasing down the right `{nonneg K}`-level lemma
  name for this is a time sink and wasn't resolved. **Sidestep it
  entirely by restricting to `K : realDomainType` and using `mx_normrE`
  instead** (the plain, non-`{nonneg _}`-wrapped bigmax characterization —
  see the §4a note on why it's a dead end for `K := C` generally, but it
  is exactly what's needed for `mx_norm_le`, since that lemma is only ever
  applied to *real* matrices `'M[R^o]_(m,n)` in `mx_bounded_closed_compact`
  in any case): there, `apply/bigmax_leP; split=> // ...` closes the
  side-goal `0 <= c` immediately via the hypothesis already in context, no
  detour needed. Moral: don't reach for the `{nonneg K}`-generic route by
  default — use the `realDomainType`-specific `mx_normrE` route whenever
  the actual use site only ever needs real (not complex) matrices, exactly
  as `mx_norm_ge_entry` (generic, `K : numFieldType`, needed for `C`) vs.
  `mx_norm_le` (restricted, `K : realDomainType`, only ever used for `R^o`)
  now do in `Compactness.v`.
- **`RRe_real (R:rcfType)(x:R[i]) : x \is Num.real -> (complex.Re x)%:C =
  x`** (in `real_closed/complex.v`) is the general "a real complex number
  equals the embedding of its own real part" fact — the one missing piece
  needed to convert a `bounded_set`-supplied bound `M : C` (known only to
  be `\is Num.real`, not necessarily positive, unlike `e_split`'s `0 < e`
  hypothesis) into a genuine `R`-valued bound. Don't rederive this by hand
  the way `e_split` does (that proof is specific to strict positivity via
  `ltcE`); `RRe_real` is the general form and was not previously in this
  document's list of known lemma names.
- **Picking `Mr := `|Re M| + 1` instead of `Mr := Re M + 1` avoids a case
  split entirely.** With the naive `Re M + 1` bound, proving `0 <= Mr`
  requires knowing something about the sign of `M` — which you don't have
  in general, forcing a case split on whether the bounded set `A` is empty
  (if `A` is empty the bound is moot; if nonempty you can extract `0 <=
  Mr` from an actual witness, but that needs `m > 0`/`n > 0` for `ord0` to
  even exist, adding yet another case split for degenerate matrix
  dimensions). Wrapping in `` `| _ | `` up front (`Mr := `|Re M| + 1`)
  makes `0 <= Mr` provable unconditionally in one line (`addr_ge0`), and
  `M < Mr%:C` still follows in two more (`RRe_real` + `ler_norm` +
  `ltrDl`, chained through `le_lt_trans`) — no case split, no degenerate-
  dimension handling, applies uniformly. Prefer this "wrap in a norm before
  adding slack" trick generally whenever you need a slack-adjusted bound
  guaranteed nonnegative regardless of the sign of the original quantity.

## 5. What's left, in the order it was being tackled (each is a substantial unit)

### 5.1 `Im_continuous` — DONE
Proved via `normc_ge_Im` (a from-scratch proof mirroring `normc_ge_Re`'s
own proof shape in `real_closed/complex.v`, not derived from `normc_ge_Re`
via a rotation trick — direct was just as easy: `case: x => a b; simpc;
rewrite -sqrtr_sqr ler_wsqrtr // lerDr sqr_ge0.`) plus a copy of
`Re_continuous`'s structure with `Re` swapped for `Im`. Both now in
`Compactness.v` (§4).

### 5.2 Continuity of the reverse embedding `Complex : R -> R -> C` — DONE
Proved as `Complex_continuous : continuous (fun p : R^o * R^o => Complex
p.1 p.2 : C^o)`, i.e. over the *product topological type* `R^o * R^o`
(mathcomp-analysis registers `prod_ball`/product topology generically for
any two `pseudoMetricType`s over the same radius type — no need to build
this by hand). This was the hardest single lemma so far — see §4a above
for the three real gotchas hit (the `ball`-unfolding one especially cost
significant time). Key supporting facts, also now in `Compactness.v`:
`sqrtr_add_le_add_sqrt : sqrtr (a^+2+b^+2) <= |a|+|b|` (the real
triangle-type bound used both here and structurally similar to what
`normc_le_add_Re_Im`, if it existed, would give — it doesn't exist in
`real_closed/complex.v`, hand-derive as done here) and `e_split` (turns a
positive `e : C` into `(Re e)%:C` with `0 < Re e`, needed because
`cvg_ballP`'s epsilon lives in `C` but the product-domain ball radius
needs to be a genuine `R`-value — see `ltcE`/`real_complexE` in
`real_closed/complex.v`).

### 5.3 Compactness of closed+bounded subsets of `'M[C]_(m,n)`
The target Heine–Borel statement. Plan settled on before pausing:
1. `bounded_closed_compact : forall (R:realType) n (A : set 'rV[R]_n), bounded_set A -> closed A -> compact A`
   exists ready-made in `mathcomp.analysis.normedtype_theory.matrix_normedtype`
   (for **real** row vectors only — does not apply to `C` directly since `C`
   is not `realType`, order isn't total).
2. `rV_compact : forall (T:ptopologicalType) n (A:'I_n -> set T), (forall i, compact (A i)) -> compact [set v:'rV[T]_n | forall i, A i (v ord0 i)]`
   also exists ready-made (same file), for **any** pointed topological
   factor type `T` — this is the Tychonoff-for-finite-products building
   block; do not re-derive it, it's already proved (~60 lines of filter/
   ultrafilter gymnastics in the library, see `rV_compact_nondegenerate`
   in `matrix_normedtype.v` if you need to understand its proof, but you
   should just *use* `rV_compact`, not reprove it).
3. Get "closed+bounded disk in `C^o` is compact" via the `R^2` embedding
   (§5.1/§5.2's `Re`/`Im`/`Complex` continuity) + `bounded_closed_compact`
   applied to `'rV[R]_2`, transported through the embedding.
4. Extend from a single `C^o` factor to `'M[C^o]_(m,n)` — **DONE**, and
   much easier than either of the two routes originally sketched here
   turned out to be necessary: **NEITHER a bespoke `mx_compact` Tychonoff
   analogue NOR an `mxvec`/`vec_mx` reduction was needed.** Once
   `mx_ball_coord`/`continuous_into_mx` were widened to `K : numFieldType`
   (§4a, the session's main development), the "combine two real matrices
   into a complex matrix, continuously" fact — `Complex_mx_continuous`,
   now in `Compactness.v` — falls out directly from `continuous_into_mx`
   (with `K := C^o`) composed entrywise with `coord_continuous` and
   `Complex_continuous`. (An earlier version of this note, written before
   that widening was found, wrongly declared this composition impossible
   and prescribed a bespoke ball-chasing construction instead — ignore
   that; it was based on the mistaken belief that `C` needing
   `Order.Total` for `mx_ball_coord`'s *old* proof meant it needed it
   *at all*, which §4a's first bullet now explains is false.)
   Getting `Complex_mx_continuous` to actually typecheck was still real
   work — two further gotchas specific to matrix-entry-level `Complex`
   terms are documented in §4a (the `R^o[i]` vs `C^o` type mismatch, and
   the `ball_normE` rewrite-vs-`numFieldTopology` canonical-path mismatch)
   — read those before writing anything structurally similar in §5.4+.
5. General closed+bounded (not just a "box") subset of `'M[C]_(m,n)` is
   compact — **DONE**, as `mx_bounded_closed_compact` in `Compactness.v`.
   **This closes §5.3 in full.** The route actually taken is *simpler*
   than every version of the plan sketched in earlier revisions of this
   note (both the "per-(i,j) disk decomposed via a two-index `rV_compact`"
   plan immediately below this paragraph in older revisions, and a
   bespoke-Tychonoff alternative) — neither a per-entry disk-compactness
   lemma nor any two-index reindexing of `rV_compact` turned out to be
   necessary. Instead: pull a real bound `Mr := `|Re M| + 1` out of the
   `bounded_set A` hypothesis (chosen so `0 <= Mr` holds *unconditionally*,
   sidestepping a case split on `A` empty/nonempty); split every `tau ∈ A`
   entrywise into real/imaginary parts each bounded by `Mr` (via
   `normc_ge_Re`/`normc_ge_Im` from §5.1/§5.2); this puts `A` inside the
   *continuous image*, under `Complex_mx_continuous` (already built for
   step 4 above), of the compact box `D := [mx_norm <= Mr] `*` [mx_norm <=
   Mr]` in `'M[R^o]_(m,n) * 'M[R^o]_(m,n)` — compact via `compact_setX`
   plus a new `box_mx_compact` (Heine–Borel for real *matrices*, built by
   transporting the library's row-vector-only `bounded_closed_compact` up
   through a norm-preserving `vec_mx` bijection, see §4b); conclude with
   `subclosed_compact`. See §4b for the full gotcha list from getting this
   route to actually typecheck (the `vec_mx` norm-preservation argument
   especially).

### 5.4 Closedness and boundedness of `is_density`, closedness of the `ptraceR`/`ptraceL` fibers

**Boundedness is now DONE** (the session that did this dropped in mid-§5.4
per the prior revision of this doc, tackled boundedness first since it was
flagged as the largest remaining piece, and finished it in full). See §4c
below for the exact lemma list and the gotchas hit getting there — most
notably, the `mx_norm_le`-for-`{nonneg K}` obstacle flagged as "unresolved"
in §4b **was resolved** this session (see `Compactness.mx_norm_le_numField`
and `Compactness.nng_ge0`). **Only closedness remains** for §5.4:

- `hermsymmx`-membership: closed (preimage of `{0}` under the continuous
  map `tau |-> tau - tau^t*`; need continuity of `^t*`, likely another
  `continuous_into_mx`-style entrywise argument composed with
  `Re_continuous`/`Im_continuous`/`conjC` continuity).
- `psdmx`: closed as an *arbitrary* intersection, over all row vectors `v`,
  of the closed half-space `{tau | 0 <= Re (v *m tau *m v^t*) ord0 ord0}`
  (each is a preimage of a closed real half-line under a continuous linear
  functional of `tau`, for fixed `v`).
- `\tr tau = 1`: closed (continuous linear functional, preimage of a
  point).
- `ptraceR tau = rho` / `ptraceL tau = sigma`: closed (continuous linear
  map, preimage of a point) once `ptraceR`/`ptraceL` are shown continuous
  (should again reduce to `continuous_into_mx` + `coord_continuous`, since
  each output entry is a finite sum of input entries).

Once these four closedness facts and the now-done boundedness fact are in
hand, `QCouplings rho sigma` (a conjunction of exactly these four
predicates, per its definition in `QuantumOptimalTransport.v`) is a finite
intersection of closed sets intersected with a bounded set, hence closed
and bounded, hence compact via `mx_bounded_closed_compact` — closing §5.3
and §5.4 together into the compactness fact §5.5–5.7 need.

#### 4c. Boundedness (DONE this session) — lemma list and gotchas

Added to **`src/PSD.v`** (pure algebra, no topology imports needed):
`delta_mul`, `delta_cross`, `delta_cross_mx`, `delta_bilinear` (reusable
infrastructure: testing a Hermitian PSD matrix at standard basis row
vectors, singly and as linear combinations), `mx_diag_conjC`,
`mx_diag_ge0`, `mx_diag0_row0`, `mx_herm_sym` (elementary PSD/Hermitian
facts), `offdiag_identity` (the polynomial identity, proved by hand as
usual — no `ring` tactic for `C`), `psd_offdiag_sq` (the Cauchy–Schwarz
bound `M i j * conjC (M i j) <= M i i * M j j`, THE substantial new
mathematical content flagged in earlier revisions of this doc as the
largest remaining piece), `mx_diag_le1`, `mx_entry_le1`,
`is_density_entry_le1` (every entry of a density operator has modulus
`<= 1`).

Added to **`src/Compactness.v`**: `nng_ge0`, `mx_norm_le_numField` (the
generic-`numFieldType` version of `mx_norm_le`, resolving §4b's flagged
obstacle — see below), and the capstone
`is_density_mx_norm_le1 : is_density M -> mx_norm M <= 1`.

**`Compactness.v` now imports `PSD.v`** (`From QOT Require Import PSD.`),
reversing the dependency direction implied by the OLD `_CoqProject`
listed order (`Prelude, Compactness, Tensor, QuantumStates, PSD, ...`).
This is fine and required no `_CoqProject` edit: `coq_makefile`'s
generated Makefile computes the real build order from `coqdep`, not from
the file list's order, so `just rebuild` transparently rebuilds in the
order `Prelude, QuantumStates, PSD, Compactness, Tensor, SymAsym,
QuantumOptimalTransport` — confirmed by watching `just rebuild`'s own
`ROCQ compile` lines. **Do not "fix" `_CoqProject`'s listed order to
match** — it's cosmetic only; leave it as documentation of the original
intent, or update it in a purely cosmetic follow-up if it bothers you, but
it is not a build correctness issue.

**New gotchas hit resolving the previously-"unresolved" `mx_norm_le` /
`{nonneg K}` obstacle (§4b called this a time sink and punted on it —
it's resolved now, read this before re-deriving anything similar):**

- **The `nonnegP` substitution ("case-split promoting a real `0 <= c`
  hypothesis into a `{nonneg K}`-typed witness `c%:num`") only succeeds if
  *every* occurrence of `c` in the CURRENT GOAL is reverted first** —
  including other hypotheses that mention `c`, not just the one being
  destructed. Concretely, for `mx_norm_le_numField`'s proof, `c` appears
  in both the hypothesis `Hc : forall i j, |A i j| <= c` and the goal
  `mx_norm A <= c`; `move: c0 => /nonnegP[{}c] ...` (reverting only `c0`)
  fails outright ("`_c_` is used in hypothesis `Hc`"), and even
  `case: (nonnegP c0) => ...` (bypassing the `move:` step) fails
  confusingly with "No assumption in (... = true)" for the same
  underlying reason. **Fix**: `move: c0 Hc => /nonnegP[{}c] Hc.` — revert
  *both* `c0` and every other hypothesis mentioning `c` (here just `Hc`),
  in the order `c0` first then the others, then re-introduce the others
  with their own names after the view's destructuring pattern (which
  itself only consumes `c0`'s slot). Getting the intro-pattern *count*
  right after the view is easy to fumble (e.g. writing `c0 Hc` as if two
  things remained to introduce when only `Hc` does, since `c0` was
  already consumed by the view) — if you see "No assumption in
  (`goal = true`)" immediately after a `[{}x]`-destructuring view
  application, suspect an intro-pattern *count* mismatch first, not a
  view-application failure.
- **After that substitution, the leftover `{nonneg K}`-level side-goal
  `widen_itv 0%:itv <= c` (arising from `bigmax_leP`'s starting-value
  condition) is exactly `nng_ge0`**: `valP c : Itv.spec (Itv.num_sem
  (R:=K)) (Itv.Real \`[0, +oo[) (\val c)`, which
  `rewrite /Itv.spec /Itv.num_sem /=` unfolds to
  `(c%:num \is Num.real) && (c%:num \in \`[0, +oo[) -> 0 <= c%:num`; from
  there `move=> /andP[_]; rewrite in_itv /= andbT` finishes it. This is
  the missing lemma §4b said "wasn't resolved" — it's `nng_ge0` now, in
  `Compactness.v`, reusable for any future `{nonneg K}`-level nonnegativity
  side-goal of this exact shape.
- **`Num.nneg` (the boolean *qualifier*, `x \is Num.nneg <-> 0 <= x`, used
  by `ler_pXn2r`) is an entirely different thing from `{nonneg K}` (the
  itv-tagged *subtype* used by `mx_normE`/`nonnegP` above) — don't
  confuse them.** `x \is Num.nneg` (no `a`!) — writing `\is a Num.nneg`
  instead produces a confusing "qualifier 0 vs qualifier 1" unification
  error, since `Num.nneg` is a plain qualifier, not a `PredClass`-wrapped
  one needing the `\is a` spelling. Prove `x \is Num.nneg` via
  `rewrite qualifE; exact: <a 0 <= x fact>` (e.g. `normr_ge0`, `ler01`).
- **`sqr_normc : \`|x|^+2 = x * conjC x` (in `real_closed/complex.v`)
  rewrites `conjC x` to the notation `x^*%C`**, a different (though
  convertible) display of the same term. `by rewrite sqr_normc.` alone
  will NOT close a goal that also has a hypothesis stated with plain
  `conjC x` — SSReflect's `by`/`done` do try `assumption`-style closing
  via conversion, so this usually isn't fatal, but don't be surprised if
  a bare `rewrite sqr_normc.` leaves an apparently-already-proved goal
  open; follow it with an explicit `exact: <hyp>` rather than relying on
  `by` alone to notice.
- **`ler_pXn2r` needs its final `x <= y` conclusion extracted via `move:
  H; rewrite (ler_pXn2r ...)` (a REWRITE of a moved hypothesis),
  not `rewrite -(ler_pXn2r ...)` applied directly to the goal** — the
  lemma is a `{mono}` fact `(x^+n <= y^+n) = (x <= y)`, and the natural
  use here is turning an ALREADY-PROVED hypothesis `|x|^+2 <= 1^+2` into
  `|x| <= 1` by rewriting *forward* through it, then closing the
  (now-identical) goal with the rewritten hypothesis via `by []`/`exact`
  — trying to `rewrite -(...)` the goal directly is the wrong direction
  and produces "No applicable tactic"/goal-shape mismatches.
- **A lemma whose only explicit-looking parameter (besides `n`/`M`) is
  used *solely in the conclusion*, not in any hypothesis's type, stays
  fully explicit under `Set Implicit Arguments`** — this bit multiple
  call sites this session (`mx_herm_sym i j Mherm`, not `mx_herm_sym
  Mherm`; `psd_offdiag_sq i j Mpsd Mherm`, not `psd_offdiag_sq Mpsd
  Mherm`; `delta_bilinear M i j a b c d`, with `M` ALSO explicit since
  nothing forces it implicit either). This is the same rule already
  documented in §3.5/§4a/§4b, restated because it kept recurring: always
  check with `About` before assuming a parameter appearing only in a
  lemma's *statement* (not in any of its *hypotheses'* types) has become
  implicit — it has not.
- **A `(** ... *)` doc comment containing the literal substring `t*)`
  (e.g. writing `v^t*)` to close a parenthesis right after the `^t*`
  notation) terminates the comment early**, since Rocq's lexer treats
  `*)` as comment-end regardless of context, producing a confusing
  "illegal begin of vernac" error possibly dozens of lines further into
  the file (wherever the accidentally-reopened code region next fails to
  parse). If you see this class of error with no obvious syntax problem
  at the reported location, grep nearby comments for `t\*)` (or any
  other `*)`-ending notation used inside a comment) first.

### 4d. New gotchas found closing §5.4's closedness half (read before continuing to §5.5)

- **The `t*)`-ends-a-comment gotcha (§4c above) recurs easily and is worth
  actively grepping for after writing ANY new doc comment that discusses
  `^t*`.** Hit twice more this session, in freshly-written comments for
  `trmxC_continuous` and `psdmx_closed` (the latter: `(v *m M *m v^t*) ord0
  ord0` inside a `[...]` code-span, where the `)` closing the outer `(v *m
  M *m v^t* )` landed immediately after `t*`). Both times the reported
  error location (`Syntax error: illegal begin of vernac`) was dozens of
  lines *below* the actual broken comment, exactly as §4c warned. Prefer
  rephrasing around the `^t*` notation in prose (e.g. "conjugate
  transpose", or inserting a space: `` v^t* `` with a trailing space before
  any following `)`) over fighting this after the fact.
- **`apply:`/`exact:` with a generic combinator lemma (`continuousB`,
  `continuousD`, `continuous_comp`) very often fails to unify when its `f`/
  `g` arguments are left implicit, even when the goal's function is
  *syntactically* `fun x => f x OP g x` for an obvious `f`/`g`.** This bit
  nearly every continuity proof this session (`hermsymmx_closed`'s
  `M - M^t*`, `mulmx_continuous_left`/`_right`'s inner sum terms,
  `quad_form_continuous`'s two-stage composition). The fix used
  throughout: always supply `f`/`g` explicitly, e.g. `apply: (continuousB
  (f := fun M => M) (g := fun M => M^t*))`, `apply: (continuous_comp (f :=
  ...) (g := ...))`. This is a stronger, generalized restatement of the
  "give `mulrl_continuous`/`mulrr_continuous`/`conjC_continuous` etc.
  explicit type arguments" pattern — treat it as the default style for
  *any* combinator application from now on, not just as a fallback when a
  bare `apply:` fails.
- **`apply/cvg_ballP` needs a `have _ : Filter (nbhs x0) := nbhs_filter
  x0.` seeded into context *before* it, even for a plain SCALAR domain
  point (`x0 : C^o`), not just for matrix-typed points as §4b documented.**
  Confirmed directly: omitting this line before `apply/cvg_ballP => e e0`
  on a goal `continuous_at x0 (fun z : C^o => conjC z : C^o)` fails with
  the exact same "No assumption in (Filter [set P | ...])" error §4b
  described for matrices. Always open a fresh `continuous`-via-`cvg_ballP`
  proof with `move=> x0. have HF0 : Filter (nbhs x0) := nbhs_filter x0.`
  as the first two lines, regardless of the domain type, matching
  `Re_continuous`'s existing structure exactly rather than treating that
  `have` line as optional boilerplate.
- **A goal of the exact shape `` `|f x0 - f z| < e `` — the "unfolded
  ball" form — can already be the DISPLAYED goal right after `apply:
  filterS Hnear => z Hz` even though nothing has rewritten it there yet**,
  because for a field's own registered `ball`, the notation `` `|_-_|<_ ``
  IS (not just provably equal to) the underlying `ball_` term, so it
  prints unfolded automatically. Concretely, in a proof following
  `Re_continuous`'s exact template but for a *different* target function
  (e.g. `conjC`), the second `rewrite -ball_normE /ball_ /=.` step (mirror
  of `Re_continuous`'s own second such line) fails with "RHS does not
  match any subterm" — not because something broke, but because the goal
  was *already* in that form and there is nothing left to rewrite. Fix:
  drop that redundant second rewrite line; check the actual printed goal
  with `Show.` before assuming a copied proof skeleton needs every line
  verbatim.
- **`{nonneg K}`/implicit-argument traps aside, an ordinary `Set Implicit
  Arguments`-implicit parameter that is inferable from ANOTHER explicit
  argument's type (not just from a hypothesis) still needs `@lemma args`
  or reordered positional args to supply it explicitly when partially
  applying the lemma as a bare term (as opposed to `apply:`, which unifies
  against the goal and often infers it for free).** Concretely:
  `quad_form_continuous`'s `n` is implicit (inferred from `v`'s type
  `` 'rV[C^o]_n ``); `have cf := quad_form_continuous v.` *looks* right but
  silently mis-elaborates (it tries to unify `v` against `continuous`'s
  own explicit point-of-continuity argument, since `n` and `v` are BOTH
  already implicit and get auto-filled by unification metavariables before
  `v` is consumed) — producing a confusing type-mismatch error about
  `nbhs (...)`. The fix: `have cf := @quad_form_continuous n v.` (fully
  explicit via `@`). This is a sharper, concrete instance of the
  recurring "check with `About` before assuming an argument's implicit
  status" rule (§3.5/§4a/§4b/§4c) — specifically for the "storing a
  partially-applied lemma in a `have` for later reuse (rather than feeding
  it straight to `apply:`/`exact:`)" idiom, which is exactly where this
  bites and `apply:`/`exact:` alone would not have.
- **`\bigcap_(v : T) F v`'s membership unfolds with an extra `[set: T] v`
  guard that needs its own `move=>`/`apply:` step — it is NOT simply
  `forall v, F v x`.** `psdmx M` (the plain definition, `forall v, 0 <=
  ...`) and `(\bigcap_(v:T) [set M | ...]) M` (its intended set-theoretic
  reformulation) are *not* syntactically interchangeable via a single
  uniform `split => M HM v` intro pattern applied to both `seteqP`
  directions at once, because only ONE of the two directions' resulting
  goal carries the extra `[set: T] v -> ...` guard (the direction whose
  goal, after introducing `v`, is the bigcap-side predicate; the direction
  whose goal is `psdmx M` itself has no such guard, since `psdmx` doesn't
  encode it). Trying `split => M HM v _` (guessing the guard needs
  discharging on BOTH sides) fails on the ungapped side with "No
  assumption in (0 <= ... = true)"; trying `split => M HM v` (guessing
  neither side needs it) fails on the gapped side with "Cannot apply
  lemma HM" (`HM v` alone doesn't typecheck — `HM v` still expects a
  proof of `[set: T] v` as a further argument). **Fix: handle the two
  `seteqP` directions with separate tactic blocks** (`split => M HM.` first,
  *then* a `move=> v _; exact: HM v.` on one branch and a `move=> v;
  apply: (HM v); by [].` on the other) rather than a single chained intro
  pattern — see `psdmx_closed`'s proof in `Compactness.v` for the
  fully-worked example. The trivial membership side-condition `[set: T]
  v` itself discharges via a bare `by []` (it reduces to `True`).
- **`bounded_set A` (`QuantumOptimalTransport.QCouplings_bounded`'s goal)
  does NOT respond to the `near=> M` tactic directly**, even though it is
  *notation* for `\forall M \near +oo, globally A [set x | `|x|<=M]` (a
  filter-eventually statement, exactly the shape `near=>` is built for):
  `near=> M.` on a raw `bounded_set A` goal fails with "No assumption in
  (Filter bounded_set)", because the notation needs one further unfold
  before `near`'s machinery recognizes it as a `\near`-shaped goal. **Two
  ways to sidestep it, both simpler than chasing the right unfold:** either
  (a) go through `apply/ex_bound` first (needs `ProperFilter (globally
  A)`, in turn needs `A` nonempty — not always convenient to establish),
  or (b) — the route actually used in `QCouplings_bounded` — supply the
  witness directly via the RAW underlying existential form: `exists M,
  M \is Num.real /\ (forall x, M < x -> globally A [set x0 | `|x0|<=x])`,
  discovered by doing `move=> tau Htau /=. Show.` on the (deliberately
  broken) `near=> M` attempt and reading off the residual goal shape —
  which is exactly the same `[M [Mreal normAltM]]` pattern
  `Compactness.mx_bounded_closed_compact` already destructs on its
  hypothesis side. `exists 1; split; first exact: real1.` (`real1 : (1:K)
  \is Num.real`, generic for any `K`) is the natural choice of witness
  whenever a boundedness fact only needs a *fixed*, dimension-independent
  bound (as `is_density_mx_norm_le1`'s `mx_norm <= 1` does here) — no
  `near`/`end_near` machinery needed at all for this shape of goal.

### 5.5 Continuity of the objective `tau |-> complex.Re (\tr (tau *m Pasym d))`
Composition of: `tau |-> tau *m Pasym d` (linear in `tau` for fixed
`Pasym d`, entrywise a finite sum — `continuous_into_mx` + `coord_continuous`
again), `\tr` (finite sum of diagonal entries — same technique), and
`Re_continuous` (already proved). Should be comparatively quick once §5.3–5.4's
groundwork exists, since it's just gluing already-continuous pieces.

### 5.6 The extreme value theorem itself
**Checked this session: does not exist ready-made** in this
mathcomp-analysis install (searched `compact`+`min`/`max`/`inf`/`sup`/
`extreme`/`EVT` — nothing). Will need deriving: continuous image of a
nonempty compact set is compact (should exist generically — search
`continuous_compact` or similar); a compact subset of `R` is closed and
bounded, hence its infimum is a real number that is *also a member of the
set* (a compact subset of `R` contains its inf/sup — search
`compact_ereal_inf` around `mathcomp.analysis.normedtype_theory.ereal_normedtype`,
or derive via "compact ⟹ closed ⟹ contains its own inf/sup as a limit
point", possibly through `closure_sup`/similar lemmas already seen in
`num_topology.v`). This is its own multi-lemma unit.

### 5.7 Final assembly
- From `T rho sigma = 0` (an equality of `\bar R` values, note
  `Local Open Scope ereal_scope` is active in `QuantumOptimalTransport.v`
  from `T_sym` onward — remember to `Local Open Scope ring_scope.` again
  locally for any new theorem needing ordinary ring notation, exactly as
  `coupling_Pasym_zero_eq` already does).
- Derive nonemptiness of `QCouplings rho sigma` from `T rho sigma = 0`
  (since `ereal_inf` of the *empty* set is `+oo` by convention — confirm
  this convention exactly, e.g. `Search "ereal_inf" "set0"` /
  `ereal_inf0`-style lemma — and `+oo <> 0%E`, so nonemptiness follows
  directly from the hypothesis, no need to separately construct
  `rho *t* sigma` as a witness).
- §5.3–5.6 give: `QCouplings rho sigma` compact, objective continuous ⟹
  the real-valued infimum is *attained* at some `tau0 \in QCouplings rho sigma`.
- Connect that real attained value to the `\bar R`-valued
  `T rho sigma = ereal_inf [set (Re (...))%:E | ...]`: need a small lemma
  relating `ereal_inf` of an `%:E`-embedded real set to the plain real
  `inf`, when the underlying real set is nonempty (should exist somewhere
  in `mathcomp.analysis.ereal` — search before deriving).
- Conclude `complex.Re (\tr (tau0 *m Pasym d)) = 0`, then
  `apply: coupling_Pasym_zero_eq` (already proved) to finish
  `T_zero_eq : T rho sigma = 0 -> rho = sigma`.

## 6. How to resume efficiently

1. Re-read §3 in full before writing any Rocq — it will save the most time.
2. Confirm the environment still works: `export PATH=...` (§3.1), then
   `just rebuild` should succeed cleanly (baseline check).
3. **§5.1–5.4 are ALL DONE, and so is the assembly closing them together:**
   `QuantumOptimalTransport.QCouplings_compact` is a proved theorem —
   `QCouplings rho sigma` is compact, for any `rho sigma : 'M[C]_d`. §5.3
   finished as `Compactness.mx_bounded_closed_compact` (see §4b for the
   gotchas). §5.4's boundedness half finished as `PSD.is_density_entry_le1`
   + `Compactness.is_density_mx_norm_le1` (§4c). §5.4's closedness half
   (this session) finished as `Compactness.hermsymmx_closed`,
   `Compactness.psdmx_closed`, `Compactness.trace_eq1_closed`,
   `Compactness.ptraceR_fiber_closed`/`ptraceL_fiber_closed` — see §4d for
   the gotchas hit getting there (most importantly: always give
   `continuousB`/`continuousD`/`continuous_comp` explicit `f`/`g` args;
   handle `\bigcap`'s extra membership guard per-branch, not via one
   uniform intro pattern; watch for `t*)` in new doc comments *again*).
   These were assembled into `QuantumOptimalTransport.QCouplings_closed`,
   `QCouplings_bounded`, and finally `QCouplings_compact` (via
   `mx_bounded_closed_compact`), all in `QuantumOptimalTransport.v` after
   `coupling_Pasym_zero_eq`. **Resume at §5.5** (continuity of the
   objective `tau |-> Re (Tr[tau P_asym(d)])`) — it is the next unit of
   comparable size, and should go quickly by gluing already-proved
   continuity facts (`Compactness.mulmx_continuous_right` composed with
   `Compactness.mxtrace_continuous` and `Compactness.Re_continuous`) rather
   than needing new infrastructure. §5.6 (the extreme value theorem itself)
   and §5.7 (final assembly into `T_zero_eq`) remain untouched.
4. Iterate via the `rocq repl < scratch.v` loop (§3.1), not by guessing and
   editing the real file directly — every lemma in `Compactness.v` and
   `PSD.v` was built that way, with many small `Show.`-guided corrections
   per lemma. Expect the same cadence here.
5. Once a lemma is solid (`grep -c Error` on the repl output is 0 and the
   final state says "No more goals"), copy it into `src/Compactness.v` (or
   a new file if it doesn't belong there — e.g. the boundedness Cauchy–Schwarz
   lemma in §5.4 might fit better in `src/PSD.v` alongside its sibling
   `psd_quad_zero_row`) and recompile the whole project with `just rebuild`
   to catch integration issues immediately, rather than batching many
   lemmas before the first real build.
