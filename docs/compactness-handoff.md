# Handoff: proving `T rho sigma = 0 -> rho = sigma` unconditionally

This document is for a **fresh chat/session** picking up this formalization
task. Read it before doing anything else — it front-loads context and
environment gotchas that took a long debugging session to discover.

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
src/Compactness.v              -- NEW this session, only imports Prelude. Real-analysis
                                   infrastructure. See §4 below for exact contents.
src/Tensor.v                   -- kronmx, ptraceL/ptraceR
src/QuantumStates.v             -- psdmx, is_density
src/PSD.v                      -- NEW this session. psd_quad_zero_mx (the algebraic core:
                                   PSD + zero-trace-against-projector => matrix is zero).
                                   DONE, do not touch.
src/SymAsym.v                  -- flipmx, Pasym, Pasym_herm, Pasym_idem (Pasym_herm/idem
                                   added this session)
src/QuantumOptimalTransport.v  -- T, T_sym, coupling_Pasym_zero_eq (added this session)
```

`_CoqProject` build order: `Prelude, Compactness, Tensor, QuantumStates, PSD,
SymAsym, QuantumOptimalTransport`. `Compactness.v` is wired in and the whole
project builds clean (`just rebuild`).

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
(* imports as in §3.7, plus `From QOT Require Import Prelude.` *)

Lemma mx_ball_coord (K : realFieldType) (m n : nat) (A B : 'M[K]_(m,n)) (e:K) :
  0 < e -> (ball A e B <-> forall i j, ball (A i j) e (B i j)).

Lemma continuous_into_mx (X : topologicalType) (K : realFieldType) (m n : nat)
    (f : X -> 'M[K]_(m,n)) (x0 : X) :
  (forall i j, {for x0, continuous (fun x => f x i j)}) ->
  {for x0, continuous f}.

Lemma Re_continuous : continuous (fun z : C^o => complex.Re (z:C) : R^o).
```

All three are proved and the file compiles (`rocq c -Q src QOT ... src/Compactness.v`
is clean, and it's wired into `_CoqProject` / `just rebuild`). These three
are real, reusable building blocks — do not redo them.

## 5. What's left, in the order it was being tackled (each is a substantial unit)

### 5.1 `Im_continuous`
Structurally identical to `Re_continuous` — same proof shape, swap `Re` for
`Im`. `normc_ge_Re : |Re x|%:C <= |x|` was the key bound used; check
`Search "normc_ge_Im"` first (it wasn't found in a quick search this
session, so may need `normc_ge_Im` proved from `normc_ge_Re` applied to
`x * 'i` or similar rotation trick, or derived directly the same way
`normc_ge_Re` presumably is in `real_closed/complex.v` — worth reading that
file's source for the `Im` analogue before reinventing).

### 5.2 Continuity of the reverse embedding `Complex : R -> R -> C` (or `R^o * R^o -> C^o`)
Needed to pull compactness *back* from the real-coordinatized space to
`C`-space (continuous image of compact is compact, applied to this map).
Expect a similar ball-chasing proof to `Re_continuous`, likely easier since
it's building *up* rather than projecting *down* — bound
`` `|Complex a b| `` in terms of `` `|a| `` and `` `|b| `` (triangle-inequality-style;
check for an existing `normc_le_add_Re_Im`-style lemma in `real_closed/complex.v`
before deriving by hand).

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
4. Extend from a single `C^o` factor to `'M[C^o]_(m,n)`: either (a) write a
   direct `mx_compact` analogue of `rV_compact` for two-index products
   (same Tychonoff proof, reindexed `'I_m -> 'I_n` instead of `'I_n`), or
   (b) reduce via `mxvec`/`vec_mx` (`'M_(m,n) <-> 'rV_(m*n)`, already used
   throughout `Tensor.v`) — for (b) you need `mxvec`/`vec_mx` continuous
   both ways, which should follow from `continuous_into_mx` (§4, already
   proved) plus `coord_continuous` (existing lemma, projections from a
   matrix are continuous) composed entrywise, since each `mxvec`/`vec_mx`
   output entry is literally a relabeled input entry (`mxvecE`). Route (b)
   is probably less work given `continuous_into_mx` is already in hand.
5. General closed+bounded (not just a "box") subset of `'M[C]_(m,n)`:
   embed it in a compact box of closed disks (per-entry bound `M+1`, same
   trick as `bounded_closed_compact`'s own proof) and use
   `subclosed_compact` (closed subset of compact is compact) — copy the
   proof shape of `bounded_closed_compact` itself, swapping in the pieces
   from steps 3–4.

### 5.4 Closedness and boundedness of `is_density`, closedness of the `ptraceR`/`ptraceL` fibers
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
- **Boundedness (genuinely new math, not yet started)**: PSD + trace-1
  implies `mx_norm tau <= 1`. Diagonal entries: `0 <= tau_ii` and
  `sum_i tau_ii = 1` forces each `tau_ii <= 1`. Off-diagonal: a
  Cauchy–Schwarz-style bound `|tau_ij|^2 <= tau_ii * tau_jj <= 1`, which is
  the *same flavor* of "polarize the PSD quadratic form at a chosen test
  vector" argument as `PSD.psd_quad_zero_row`'s core trick (test
  `psdmx tau` at `v := lam *: e_i + e_j` and optimize `lam`), but for a
  genuine *inequality* bound rather than a zero conclusion — expect this to
  be comparable in length/difficulty to `psd_quad_zero_row` itself. This is
  the single largest remaining piece of new mathematical content.
- `ptraceR tau = rho` / `ptraceL tau = sigma`: closed (continuous linear
  map, preimage of a point) once `ptraceR`/`ptraceL` are shown continuous
  (should again reduce to `continuous_into_mx` + `coord_continuous`, since
  each output entry is a finite sum of input entries).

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
3. Pick up at §5.1 (`Im_continuous`) and work down the list in order — each
   step depends on the previous ones being in place, and each was sized to
   be roughly a single focused session's work based on how §4's three
   lemmas actually took to get right.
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
