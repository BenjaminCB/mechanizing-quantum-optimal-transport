(** * Topology and compactness infrastructure

    This file builds the analysis machinery needed to show that the
    infimum defining [T] (Definition 1.1) is *attained*: the couplings of
    a fixed [(rho, sigma)] form a compact subset of ['M[C]_(d * d)], and
    the objective [tau |-> complex.Re (\tr (tau *m Pasym d))] is
    continuous, so a standard extreme-value argument produces a coupling
    achieving the infimum exactly. Combined with [PSD] and
    [QuantumOptimalTransport.coupling_Pasym_zero_eq], this closes the gap
    left open there: [T rho sigma = 0 -> rho = sigma] outright, not just
    for an assumed witness coupling. *)

(* The prelude comes first: it exports Stdlib's [Reals], whose [compact] and
   [bounded] would otherwise shadow the ones of mathcomp-analysis. *)
From QOT Require Import Prelude.
From QOT Require Import PSD.
From QOT Require Import Tensor.
From mathcomp Require Import all_boot all_order all_algebra.
From mathcomp Require Import matrix.
From mathcomp Require Import boolp classical_sets reals topology normedtype.
From mathcomp Require Import real_closed.complex.
From mathcomp Require Import interval_inference.
Import numFieldTopology.Exports.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Import Order.TotalTheory.
Import Itv.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** ** Entrywise characterization of the matrix ball, over any numeric field

    Note this holds for ANY [numFieldType K] -- including [K := C^o], where
    [K] itself is not totally ordered. The key fact making this work is
    that [mx_norm] is *defined* via a [bigmax] over [{nonneg K}], not over
    [K] itself (see [mx_normE]), and [{nonneg K} : orderType] holds
    generically for any [numDomainType] (checked directly: the nonneg cone
    of a numeric field is always totally ordered, even when the field
    itself isn't -- e.g. [{nonneg C}] is order-isomorphic to nonneg reals).
    So [bigmax_ltP]/[bigmax_geP] (which need [Order.Total]) apply fine at
    the [{nonneg K}] level. This is *not* the same route as [mx_normrE]
    (which reformulates the bigmax back at the bare-[K] level via [maxr],
    and genuinely does need [K : realDomainType] for that reformulation to
    make sense) -- avoid [mx_normrE] here, use [mx_normE] + [nonnegP] +
    [num_lt]/[num_le] instead, exactly as [mx_norm_ball]'s own proof
    (in [matrix_normedtype.v]) does internally. *)

Lemma mx_ball_coord (K : numFieldType) (m n : nat) (A B : 'M[K]_(m,n)) (e:K) :
  0 < e -> (ball A e B <-> forall i j, ball (A i j) e (B i j)).
Proof.
move=> e0.
rewrite mx_norm_ball /ball_ /= [X in X < e]mx_normE.
move: e0 => /[dup] => /ltW/nonnegP[{}e] e_gt0.
rewrite num_lt.
split.
  move=> H i j.
  rewrite /ball_ /=.
  apply: (le_lt_trans _ H).
  apply/bigmax_geP; right.
  exists (i,j) => //=.
  rewrite !mxE.
  exact: lexx.
move=> H; apply/bigmax_ltP; split=> // -[i j] _ /=.
have Hij : `|A i j - B i j| < e%:num := H i j.
rewrite !mxE -num_lt /=.
exact: Hij.
Qed.

(** ** A map into a matrix space (over any numeric field, real or complex)
    is continuous as soon as every entry is *)

Lemma continuous_into_mx (X : topologicalType) (K : numFieldType) (m n : nat)
    (f : X -> 'M[K]_(m,n)) (x0 : X) :
  (forall i j, {for x0, continuous (fun x => f x i j)}) ->
  {for x0, continuous f}.
Proof.
move=> Hf.
apply/cvg_ballP => eps eps0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hcoord : forall i j, \near F, ball (f x0 i j) eps (f F i j).
  by move=> i j; move/cvg_ballP: (Hf i j) => /(_ eps eps0).
have Hrow : forall i, \near F, forall j, ball (f x0 i j) eps (f F i j).
  by move=> i; apply: filter_forall => j; exact: Hcoord.
have Hall : \near F, forall i j, ball (f x0 i j) eps (f F i j).
  by apply: filter_forall => i; exact: Hrow.
have Hstep : forall y, (forall i j, ball (f x0 i j) eps (f y i j)) ->
    ball (f x0) eps (f y).
  by move=> y Hy; exact: (mx_ball_coord _ _ eps0).2.
exact: (filterS Hstep Hall).
Qed.

(** ** Continuity of the real-part map on QOT's own scalar field [C]

    NB: [C]/[R] need the [^o] "regular topology" type alias to be seen as
    [pseudoMetricType]/[topologicalType] at all -- see the module-level
    comment below for why. *)

Lemma Re_continuous : continuous (fun z : C^o => complex.Re (z:C) : R^o).
Proof.
move=> x0.
have HF0 : Filter (nbhs x0) := nbhs_filter x0.
apply/cvg_ballP => e e0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hnear : \near F, ball x0 (e%:C) F.
  apply/nbhs_ballP; exists (e%:C); last by [].
  by rewrite /= ltcR.
apply: filterS Hnear => z Hz.
move: Hz; rewrite /ball_ /= => Hz.
rewrite /ball_ /=.
have Hc : `|complex.Re (x0 - z)|%:C <= `|x0 - z| := normc_ge_Re (x0 - z).
have Hlt : `|complex.Re (x0 - z)|%:C < e%:C := le_lt_trans Hc Hz.
by move: Hlt; rewrite ltcR raddfB.
Qed.

(** ** Continuity of the imaginary-part map, mirroring [Re_continuous] *)

Lemma normc_ge_Im (x : C) : `|complex.Im x|%:C <= `|x|.
Proof.
by case: x => a b; simpc; rewrite -sqrtr_sqr ler_wsqrtr // lerDr sqr_ge0.
Qed.

Lemma Im_continuous : continuous (fun z : C^o => complex.Im (z:C) : R^o).
Proof.
move=> x0.
have HF0 : Filter (nbhs x0) := nbhs_filter x0.
apply/cvg_ballP => e e0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hnear : \near F, ball x0 (e%:C) F.
  apply/nbhs_ballP; exists (e%:C); last by [].
  by rewrite /= ltcR.
apply: filterS Hnear => z Hz.
move: Hz; rewrite /ball_ /= => Hz.
rewrite /ball_ /=.
have Hc : `|complex.Im (x0 - z)|%:C <= `|x0 - z| := normc_ge_Im (x0 - z).
have Hlt : `|complex.Im (x0 - z)|%:C < e%:C := le_lt_trans Hc Hz.
by move: Hlt; rewrite ltcR raddfB.
Qed.

(** ** Continuity of the reverse embedding [Complex : R -> R -> C]

    Needed to pull compactness back from the real-coordinatized plane to
    [C]: a closed+bounded disk in [C^o] is compact because it corresponds,
    via [Re]/[Im] (forward) and [Complex] (backward), to a closed+bounded
    box in ['rV[R]_2] where Heine-Borel ([bounded_closed_compact] in
    [matrix_normedtype.v]) already applies. *)

Lemma sqrtr_add_le_add_sqrt (a b : R) : sqrtr (a ^+ 2 + b ^+ 2) <= `|a| + `|b|.
Proof.
have habge0 : 0 <= `|a| + `|b| by rewrite addr_ge0.
rewrite -(ger0_norm habge0) -sqrtr_sqr ler_wsqrtr //.
rewrite sqrrD -(real_normK (num_real a)) -(real_normK (num_real b)).
rewrite -addrA lerD2l.
apply: ler_wpDl; last exact: lexx.
by apply: mulrn_wge0; apply: mulr_ge0.
Qed.

(** Any positive [e : C] is forced (by [C]'s order, which only compares
    "real" elements) to be the real embedding of its own real part -- see
    the [^o]/order discussion above. *)
Lemma e_split (e : C) : 0 < e -> e = (complex.Re e)%:C /\ 0 < complex.Re e.
Proof.
move=> e0.
have := e0; rewrite ltcE => /andP[/eqP HIm HRe].
split=> //.
case: e HIm {e0 HRe} => a b /= ->.
by [].
Qed.

Lemma Complex_continuous : continuous (fun p : R^o * R^o => Complex p.1 p.2 : C^o).
Proof.
move=> p0.
apply/cvg_ballP => e e0.
have [-> d0] := e_split e0.
set d := complex.Re e.
have hd2 : 0 < d / 2 by apply: divr_gt0 => //.
pose F := nbhs p0.
have HfF : Filter F := nbhs_filter p0.
have Hnear : \near F, ball p0 (d/2) F.
  apply/nbhs_ballP; exists (d/2); last by [].
  exact: hd2.
apply: filterS Hnear => z Hz.
move: Hz; rewrite {1}/ball /= /prod_ball => -[Hz1 Hz2].
move: Hz1 Hz2; rewrite -!ball_normE /ball_ /= => Hz1 Hz2.
have -> : p0.1 +i* p0.2 - (z.1 +i* z.2) = (p0.1 - z.1) +i* (p0.2 - z.2) by [].
rewrite normc_def /= ltcR.
apply: (le_lt_trans (sqrtr_add_le_add_sqrt _ _)).
rewrite [X in _ < X]splitr.
by apply: ltrD.
Qed.

(** ** Continuity of assembling a complex matrix from its real/imaginary
    parts, entrywise

    This is the "combine real matrices back into a complex matrix"
    direction needed for §5.3 step 4 of the compactness handoff. It
    composes [continuous_into_mx] (now generalized to any [numFieldType],
    so it applies directly with [K := C^o] -- see that lemma's comment)
    with [Complex_continuous] applied entrywise.

    NB: getting this to typecheck/rewrite cleanly was the second-hardest
    fight of this file, after [Complex_continuous] itself. Two gotchas,
    both now folded into the proof below:
    - [Complex (P i j) (Q i j)] for [P Q : 'M[R^o]_(m,n)] silently
      elaborates at type [R^o[i]], NOT [C^o] -- these are *different*
      types (even though carrier-isomorphic) since [(R^o)[i]] and
      [(R[i])^o] apply [^o]/[complex] in different orders. Fix: cast the
      matrix entries down to bare [R] before applying [Complex], i.e.
      write [Complex (P i j : R) (Q i j : R)] everywhere.
    - Even with that fix, a scalar-level entry ball like
      [ball (Complex a b) e (Complex c d)] (built via [numFieldTopology]'s
      own registration for [C^o]) does NOT [rewrite -ball_normE] cleanly
      -- it fails with "RHS does not match any subterm" despite being
      definitionally the same fact. Fix: never [rewrite] the goal's
      [ball] here; instead prove the needed bound as its own [have] typed
      directly in unfolded [`|_| < _] form, then close the actual [ball]
      goal with a bare [exact], which works via conversion regardless of
      which canonical path the goal's [ball] took. *)

Lemma Complex_sub (K : nzRingType) (a b c d : K) :
  Complex a b - Complex c d = Complex (a - c) (b - d) :> K[i].
Proof. by []. Qed.

Lemma Complex_mx_continuous (m n : nat) :
  continuous (fun PQ : 'M[R^o]_(m,n) * 'M[R^o]_(m,n) =>
    \matrix_(i,j) (Complex (PQ.1 i j : R) (PQ.2 i j : R) : C^o) : 'M[C^o]_(m,n)).
Proof.
move=> p0.
apply: continuous_into_mx => i j.
have -> : (fun x0 : 'M[R^o]_(m,n)*'M[R^o]_(m,n) =>
    (\matrix_(i0,j0) (Complex (x0.1 i0 j0 : R) (x0.2 i0 j0 : R) : C^o) : 'M[C^o]_(m,n)) i j)
  = (fun x0 => Complex (x0.1 i j : R) (x0.2 i j : R) : C^o).
  by apply: funext => x; rewrite mxE.
apply/cvg_ballP => e e0.
have [-> d0] := e_split e0.
set d := complex.Re e.
have hd2 : 0 < d / 2 by apply: divr_gt0 => //.
pose F := nbhs p0.
have HfF : Filter F := nbhs_filter p0.
have Hnear : \near F, ball p0 (d/2) F.
  apply/nbhs_ballP; exists (d/2); last by [].
  exact: hd2.
apply: filterS Hnear => z Hz.
move: Hz; rewrite {1}/ball /= /prod_ball => -[Hz1 Hz2].
have Hz1' : ball (p0.1 i j) (d/2) (z.1 i j) := (mx_ball_coord _ _ hd2).1 Hz1 i j.
have Hz2' : ball (p0.2 i j) (d/2) (z.2 i j) := (mx_ball_coord _ _ hd2).1 Hz2 i j.
move: Hz1' Hz2'; rewrite -!ball_normE /ball_ /= => Hz1' Hz2'.
have Hbound : `|Complex (p0.1 i j : R) (p0.2 i j : R) - Complex (z.1 i j : R) (z.2 i j : R)| < d%:C.
  rewrite Complex_sub normc_def /= ltcR.
  apply: (le_lt_trans (sqrtr_add_le_add_sqrt _ _)).
  rewrite [X in _ < X]splitr.
  by apply: ltrD.
exact: Hbound.
Qed.

(** ** §5.3 step 5: a closed, bounded subset of ['M[C]_(m,n)] is compact

    This is the general Heine-Borel theorem for complex matrices, the last
    piece of §5.3. The route that actually worked is more economical than
    the "per-entry disk decomposed via [rV_compact]" plan originally
    sketched in the handoff doc: it goes through the real/imaginary
    decomposition already built above ([Complex_mx_continuous]) directly,
    landing on a compact SUPERSET of the given set via [subclosed_compact],
    with no need for a bespoke two-index Tychonoff argument. *)

(** *** Boilerplate: [mxvec]/[vec_mx] are a norm-preserving bijection
    between ['M[K]_(m,n)] and ['rV[K]_(m*n)]

    [mxvec]/[vec_mx] (from MathComp's [matrix.v]) are already known to be
    mutually inverse (Ssee [mxvecK]/[vec_mxK]) and linear (registered via
    [SwizzleLin] in [matrix.v]) -- but *norm*-preservation isn't recorded
    anywhere, and is needed to transport Heine-Borel from row vectors
    (where the library's own [bounded_closed_compact] applies) up to
    general matrices. [mxvec_index] is a bijection ['I_m * 'I_n ->
    'I_(m*n)] (indexing entries into the flattened row), so [mx_norm] --
    a [bigmax] over matrix entries -- is unchanged by reindexing along
    it; that's the whole content of [mx_norm_vec_mx] below, proved by a
    [reindex] along [mxvec_index] paired with the trivial ['I_1] index. *)

Lemma mxvec_index_inj (m n : nat) :
  injective (fun ij : 'I_m * 'I_n => mxvec_index ij.1 ij.2).
Proof.
move=> [i1 j1] [i2 j2] /= /(can_inj (@cast_ordK _ _ (mxvec_cast m n))).
by move=> /enum_rank_inj [-> ->].
Qed.

Lemma mx_norm_vec_mx (K : numFieldType) (m n : nat) (v : 'rV[K]_(m*n)) :
  mx_norm (vec_mx v) = mx_norm v.
Proof.
rewrite [mx_norm (vec_mx v)]mx_normE [mx_norm v]mx_normE.
rewrite (reindex (fun ij : 'I_m * 'I_n => (ord0, mxvec_index ij.1 ij.2) : 'I_1 * 'I_(m*n))) /=.
  congr (_%:num); apply: eq_bigr => -[i j] _ /=.
  by rewrite mxE.
apply: onW_bij; apply: inj_card_bij.
  move=> [i1 j1] [i2 j2] /= Heq.
  have Heq2 : mxvec_index i1 j1 = mxvec_index i2 j2 := congr1 snd Heq.
  exact: (@mxvec_index_inj m n (i1,j1) (i2,j2) Heq2).
by rewrite !card_prod !card_ord mul1n.
Qed.

Lemma mx_norm_mxvec (K : numFieldType) (m n : nat) (A : 'M[K]_(m,n)) :
  mx_norm (mxvec A) = mx_norm A.
Proof. by rewrite -{2}[A]mxvecK mx_norm_vec_mx. Qed.

(** [vec_mx] is continuous, by [continuous_into_mx]: each output entry is
    literally a single input coordinate ([mxvecE]), so this reduces
    directly to [coord_continuous] with no ball-chasing needed. (The
    naive route -- [apply/cvg_ballP] directly on a bare ['M[K]_(m,n)]
    domain point -- does NOT work: that type's registered [nbhs] unfolds
    to an awkward product-style [exists2] form that [cvg_ballP]'s view
    application chokes on, even for something as simple as [id]. Always
    go through [continuous_into_mx]/[coord_continuous] for matrix-typed
    domains/codomains instead of touching [cvg_ballP] directly.) *)

Lemma vec_mx_continuous (K : numFieldType) (m n : nat) : continuous (@vec_mx K m n).
Proof.
move=> v0; apply: continuous_into_mx => i j.
have -> : (fun x : 'rV[K]_(m*n) => vec_mx x i j) = (fun x => x 0 (mxvec_index i j)).
  by apply: funext => x; rewrite mxE.
exact: coord_continuous.
Qed.

(** *** Heine-Borel for matrices, over a [realType]

    [box_rV_compact] is just the library's [bounded_closed_compact]
    applied to the explicit set [mx_norm v <= M]; [box_mx_compact] lifts
    it from row vectors to general matrices via the [vec_mx] isometry
    above and [continuous_compact]. *)

Lemma box_rV_compact (R : realType) (p : nat) (M : R) : 0 <= M ->
  compact [set v : 'rV[R]_p | mx_norm v <= M].
Proof.
move=> M0.
apply: bounded_closed_compact.
  have PF : ProperFilter (globally [set v : 'rV[R]_p | mx_norm v <= M]).
    apply: (globally_properfilter (a := (0:'rV[R]_p))).
    by rewrite /= mx_norm0.
  apply/ex_bound; exists M => v /= Hv.
  exact: Hv.
apply: (preimage_closed (f := @mx_norm R 1 p) (D := [set x : R | x <= M])).
  exact: in1W (@norm_continuous R _).
exact: closed_le.
Qed.

Lemma box_mx_compact (R : realType) (m n : nat) (M : R) : 0 <= M ->
  compact [set A : 'M[R]_(m,n) | mx_norm A <= M].
Proof.
move=> M0.
have Heq : [set A : 'M[R]_(m,n) | mx_norm A <= M] =
    vec_mx @` [set v : 'rV[R]_(m*n) | mx_norm v <= M].
  rewrite eqEsubset; split.
    move=> A /= HA.
    by exists (mxvec A); [rewrite mx_norm_mxvec | rewrite mxvecK].
  move=> A /= [v Hv <-].
  by rewrite mx_norm_vec_mx.
rewrite Heq.
apply: continuous_compact.
  by apply: continuous_subspaceT; exact: vec_mx_continuous.
exact: box_rV_compact.
Qed.

(** *** Entrywise bound lemmas, in both directions

    [mx_norm_ge_entry] works over any [numFieldType] (needed for [C]);
    [mx_norm_le] is stated only for [realDomainType] since it goes
    through [mx_normrE] (a plain, un-[{nonneg _}]-wrapped bigmax
    characterization that only holds for [realDomainType] -- see the
    [mx_ball_coord] comment near the top of this file for why the
    [{nonneg K}]-level route taken by [mx_normE] is the one that
    generalizes to [K := C], not [mx_normrE]). This is the only place we
    actually need [mx_norm_le], and it is only ever applied to real
    matrices ([R^o]), so the restriction costs nothing here. *)

Lemma mx_norm_ge_entry (K : numFieldType) (m n : nat) (A : 'M[K]_(m,n)) i j :
  `|A i j| <= mx_norm A.
Proof.
rewrite mx_normE.
have -> : `|A i j| = (`|A i j|%:nng)%:num by [].
rewrite num_le.
apply/bigmax_geP; right.
by exists (i,j).
Qed.

Lemma mx_norm_le (K : realDomainType) (m n : nat) (A : 'M[K]_(m,n)) (c : K) :
  0 <= c -> (forall i j, `|A i j| <= c) -> mx_norm A <= c.
Proof.
move=> c0 Hc.
rewrite mx_normrE.
by apply/bigmax_leP; split=> // -[i j] _ /=; exact: Hc.
Qed.

(** *** [mx_norm_le], generalized to any [numFieldType] (needed for [C])

    §4b of the compactness handoff flagged this as previously unresolved:
    going through [mx_normE] (the [{nonneg K}]-level bigmax
    characterization, needed since [mx_normrE] only holds for
    [realDomainType]) leaves a side-goal [0 <= c] at the [{nonneg K}]
    level that doesn't auto-close. The fix: [nonnegP] turns a real
    hypothesis [0 <= c] into a [{nonneg K}]-typed witness -- but the
    *substitution* it performs only succeeds if every occurrence of the
    real value [c] in the current goal is reverted first (both the
    conclusion and any other hypothesis mentioning [c], e.g. the
    entrywise bound [Hc] here), matching the "used in a later argument's
    type" pattern already noted for [Set Implicit Arguments] in the
    handoff's §3.5/§4a. Once [c] is genuinely replaced by [c%:num] this
    way, the leftover [{nonneg K}]-level side-goal [0 <= c] is exactly
    [nng_ge0], extracted from the [{nonneg K}] subtype's own itv-tagged
    membership proof ([valP]/[Itv.spec]). *)

Lemma nng_ge0 (K : numFieldType) (c : {nonneg K}) : 0 <= c%:num.
Proof.
have H := valP c.
move: H; rewrite /Itv.spec /Itv.num_sem /=.
by move=> /andP[_]; rewrite in_itv /= andbT.
Qed.

Lemma mx_norm_le_numField (K : numFieldType) (m n : nat) (A : 'M[K]_(m,n)) (c : K) :
  0 <= c -> (forall i j, `|A i j| <= c) -> mx_norm A <= c.
Proof.
move=> c0 Hc.
rewrite mx_normE.
move: c0 Hc => /nonnegP[{}c] Hc.
rewrite num_le.
apply/bigmax_leP; split=> [|-[i j] _ /=].
  by rewrite -num_le nng_ge0.
by rewrite -num_le /=; exact: Hc.
Qed.

(** *** The main theorem: closed + bounded in ['M[C]_(m,n)] is compact

    Strategy: extract a real bound [Mr] on [A] from [bounded_set A] (via
    [normAltM], picking [Mr := `|Re M| + 1] so that [0 <= Mr]
    unconditionally, sidestepping any case split on whether [A] is
    empty); split each [tau] entrywise into real/imaginary parts bounded
    by [Mr] (via [normc_ge_Re]/[normc_ge_Im], already proved above for
    §5.1/§5.2); recognize [A] as a subset of the continuous image (under
    [Complex_mx_continuous]) of the compact box [D] -- a product of two
    real matrix boxes, compact via [box_mx_compact] and [compact_setX];
    conclude via [subclosed_compact]. *)

Lemma mx_bounded_closed_compact (m n : nat) (A : set 'M[C^o]_(m,n)) :
  bounded_set A -> closed A -> compact A.
Proof.
move=> [M [Mreal normAltM]] Acl.
pose Mr : R := `|complex.Re M| + 1.
have Mr_ge0 : 0 <= Mr.
  by rewrite /Mr addr_ge0.
have HMrC : M < Mr%:C.
  rewrite -(RRe_real Mreal) /Mr rmorphD/= -[1%:C]/(1:C).
  apply: (le_lt_trans (y := `|complex.Re M|%:C)).
    by rewrite lecR ler_norm.
  by rewrite ltrDl.
have HM1 : globally A [set x0 | `|x0| <= Mr%:C].
  exact: normAltM.
have Hentry : forall tau : 'M[C^o]_(m,n), A tau -> forall i j,
    `|complex.Re (tau i j)| <= Mr /\ `|complex.Im (tau i j)| <= Mr.
  move=> tau Atau i j.
  have Htau : `|tau i j| <= Mr%:C.
    apply: (le_trans (mx_norm_ge_entry tau i j)).
    exact: (HM1 tau Atau).
  split.
    have H1 : `|complex.Re (tau i j)|%:C <= Mr%:C := le_trans (normc_ge_Re _) Htau.
    by move: H1; rewrite lecR.
  have H2 : `|complex.Im (tau i j)|%:C <= Mr%:C := le_trans (normc_ge_Im _) Htau.
  by move: H2; rewrite lecR.
pose D := [set A : 'M[R^o]_(m,n) | mx_norm A <= Mr] `*`
          [set A : 'M[R^o]_(m,n) | mx_norm A <= Mr].
have Dco : compact D.
  by apply: compact_setX; exact: box_mx_compact.
have Aim : A `<=`
    (fun PQ : 'M[R^o]_(m,n) * 'M[R^o]_(m,n) =>
       \matrix_(i,j) (Complex (PQ.1 i j : R) (PQ.2 i j : R) : C^o)) @` D.
  move=> tau Atau.
  exists (\matrix_(i,j) complex.Re (tau i j), \matrix_(i,j) complex.Im (tau i j)).
    split; apply: mx_norm_le => // i j; rewrite !mxE.
      exact: (proj1 (Hentry tau Atau i j)).
    exact: (proj2 (Hentry tau Atau i j)).
  apply/matrixP => i j; rewrite !mxE.
  by case: (tau i j).
apply: subclosed_compact Acl _ Aim.
apply: continuous_compact.
  by apply: continuous_subspaceT; exact: Complex_mx_continuous.
exact: Dco.
Qed.

(** ** §5.4 boundedness: a density operator has [mx_norm <= 1]

    The genuinely new mathematical content flagged in the compactness
    handoff as "the single largest remaining piece": combines
    [PSD.is_density_entry_le1] (PSD + Hermitian + trace 1 forces every
    entry to have modulus at most 1) with [mx_norm_le_numField] above to
    bound the whole matrix's [mx_norm]. This is exactly the boundedness
    half of what [mx_bounded_closed_compact] needs to conclude
    [QCouplings rho sigma] is compact in [QuantumOptimalTransport.v]: any
    [tau] satisfying [is_density tau] (regardless of its marginals) has
    [mx_norm tau <= 1], so [1] itself is a uniform bound witnessing
    [bounded_set (QCouplings rho sigma)]. *)
Lemma is_density_mx_norm_le1 (n : nat) (M : 'M[C^o]_n) :
  is_density M -> mx_norm M <= 1.
Proof.
move=> Mdens.
apply: mx_norm_le_numField => // i j.
exact: is_density_entry_le1.
Qed.

(** ** §5.4 closedness: [hermsymmx], [psdmx], trace-one, and the
    [ptraceR]/[ptraceL] fibers are each closed

    Combined with the boundedness fact above, this finishes §5.4: every
    conjunct of [QCouplings rho sigma]'s defining predicate cuts out a
    closed set, so the whole intersection is closed, and (being also
    bounded) compact via [mx_bounded_closed_compact]. See
    [QuantumOptimalTransport.QCouplings_compact] for the final assembly. *)

(** *** Continuity of conjugation and of the Hermitian conjugate [^t*]

    [conjC] is norm-preserving ([normcJ], from [real_closed.complex]) and
    additive, so it is (uniformly) continuous by the same direct
    ball-chasing argument as [Re_continuous]/[Im_continuous] above. The
    Hermitian conjugate [M^t*] is then continuous entrywise, since entry
    [i, j] of [M^t*] is [conjC (M j i)] (via [mxE]), composing
    [coord_continuous] with [conjC_continuous]. *)

Lemma conjC_sub (x y : C) : conjC (x - y) = conjC x - conjC y.
Proof. exact: raddfB. Qed.

Lemma conjC_continuous : continuous (fun z : C^o => conjC (z:C) : C^o).
Proof.
move=> x0.
have HF0 : Filter (nbhs x0) := nbhs_filter x0.
apply/cvg_ballP => e e0.
pose F := nbhs x0.
have HfF : Filter F := nbhs_filter x0.
have Hnear : \near F, ball x0 e F.
  apply/nbhs_ballP; exists e => //.
apply: filterS Hnear => z Hz.
move: Hz; rewrite -ball_normE /ball_ /= => Hz.
have -> : conjC x0 - conjC z = conjC (x0 - z) :> C by rewrite -conjC_sub.
by rewrite normcJ.
Qed.

Lemma trmxC_continuous (m n : nat) :
  continuous (fun M : 'M[C^o]_(m,n) => M^t* : 'M[C^o]_(n,m)).
Proof.
move=> M0.
apply: continuous_into_mx => i j.
have -> : (fun M : 'M[C^o]_(m,n) => (M^t* : 'M[C^o]_(n,m)) i j)
    = (fun M => conjC (M j i : C) : C^o).
  by apply: funext => M; rewrite !mxE.
apply: continuous_comp; last exact: conjC_continuous.
exact: coord_continuous.
Qed.

(** *** Generic closedness of a singleton fiber, for any
    [pseudoMetricNormedZmodType]

    A [pseudoMetricNormedZmodType] is Hausdorff ([norm_hausdorff]), hence
    accessible (T1), hence every singleton is closed
    ([accessible_closed_set1]); a fiber [f^-1 {y}] of a continuous map is
    then closed as the preimage of a closed set. This covers both scalar
    ([C^o]) and matrix ([ 'M[C^o]_(m,n) ]) codomains uniformly, since both
    are registered as [pseudoMetricNormedZmodType] instances (the latter
    via [mx_norm], see the module-level comment near the top of this
    file). *)

Lemma pmnz_hausdorff (K : numFieldType) (V : pseudoMetricNormedZmodType K) :
  hausdorff_space V.
Proof. exact: norm_hausdorff. Qed.

Lemma pmnz_closed_eq (K : numFieldType) (V : pseudoMetricNormedZmodType K) (y : V) :
  closed [set x : V | x = y].
Proof.
have Hacc : accessible_space V := hausdorff_accessible (@pmnz_hausdorff K V).
have -> : [set x : V | x = y] = [set y] by apply/seteqP; split.
exact: accessible_closed_set1 Hacc y.
Qed.

Lemma pmnz_preimage_eq_closed (T : topologicalType) (K : numFieldType)
    (V : pseudoMetricNormedZmodType K) (f : T -> V) (y : V) :
  continuous f -> closed [set x | f x = y].
Proof.
move=> cf.
have -> : [set x | f x = y] = f @^-1` [set x : V | x = y] by [].
apply: preimage_closed; last exact: pmnz_closed_eq.
exact: in1W cf.
Qed.

(** *** [hermsymmx]-membership is closed

    [M \is hermsymmx] is (by [herm_eq]) [M = M^t*], i.e. [M - M^t* = 0]:
    the fiber over [0] of the continuous map [M - M^t*]. *)

Lemma hermsymmx_closed (n : nat) : closed [set M : 'M[C^o]_n | M \is hermsymmx].
Proof.
have Heq : [set M : 'M[C^o]_n | M \is hermsymmx] = [set M | M - M^t* = 0].
  apply/seteqP; split => M /=.
    rewrite herm_eq => /eqP HM.
    by rewrite {1}HM subrr.
  move=> HM.
  rewrite herm_eq -subr_eq0.
  by apply/eqP; exact: HM.
rewrite Heq.
apply: (pmnz_preimage_eq_closed (f := fun M : 'M[C^o]_n => M - M^t*)).
move=> M.
apply: (continuousB (f := fun M : 'M[C^o]_n => M) (g := fun M : 'M[C^o]_n => M^t*)).
  exact: cvg_id.
exact: trmxC_continuous.
Qed.

(** *** A finite-sum generalization of [continuousD]

    Needed repeatedly below: [\tr], [ptraceR] and [ptraceL] are each a
    finite sum of coordinate projections, so their continuity reduces to
    this generic fact by induction on the (finite) index list, using
    [cst_continuous] for the empty sum and [continuousD] for [big_cons]. *)

Lemma continuous_sum (T : topologicalType) (K : numFieldType) (V : normedModType K)
    (I : eqType) (r : seq I) (f : I -> T -> V) (x0 : T) :
  (forall i, i \in r -> {for x0, continuous (f i)}) ->
  {for x0, continuous (fun x => \sum_(i <- r) f i x)}.
Proof.
elim: r => [|i r IH] Hf.
  have -> : (fun x : T => \sum_(i <- [::]) f i x) = (fun x : T => (0:V)).
    by apply: funext => x; rewrite big_nil.
  exact: cst_continuous.
have -> : (fun x : T => \sum_(i0 <- i :: r) f i0 x)
    = (fun x : T => f i x + \sum_(i0 <- r) f i0 x).
  by apply: funext => x; rewrite big_cons.
apply: (continuousD (f := f i) (g := fun x => \sum_(i0 <- r) f i0 x)).
  by apply: Hf; rewrite in_cons eqxx.
apply: IH => j jr; apply: Hf; by rewrite in_cons jr orbT.
Qed.

(** *** The trace-one fiber is closed

    [\tr M = \sum_i M i i] is continuous ([continuous_sum] applied to the
    coordinate projections), so [{M | \tr M = 1}] is a closed fiber. *)

Lemma mxtrace_continuous (n : nat) : continuous (fun M : 'M[C^o]_n => \tr M : C^o).
Proof.
move=> M0.
have -> : (fun M : 'M[C^o]_n => \tr M : C^o) = (fun M : 'M[C^o]_n => \sum_(i < n) M i i).
  by apply: funext => M; rewrite /mxtrace.
apply: (continuous_sum (f := fun i (M : 'M[C^o]_n) => M i i)) => i _.
exact: coord_continuous.
Qed.

Lemma trace_eq1_closed (n : nat) : closed [set M : 'M[C^o]_n | \tr M = 1].
Proof. apply: pmnz_preimage_eq_closed; exact: mxtrace_continuous. Qed.

(** *** The [ptraceR]/[ptraceL] fibers are closed

    Each entry of [ptraceR tau]/[ptraceL tau] is (by definition, see
    [Tensor.v]) a finite sum of entries of [tau], so both maps are
    continuous entrywise via [continuous_into_mx] + [continuous_sum]; the
    fiber over a fixed marginal is then closed as in [trace_eq1_closed]. *)

Lemma ptraceR_continuous (d : nat) :
  continuous (fun tau : 'M[C^o]_(d*d) => ptraceR tau : 'M[C^o]_d).
Proof.
move=> tau0.
apply: continuous_into_mx => i j.
have -> : (fun tau : 'M[C^o]_(d*d) => (ptraceR tau : 'M[C^o]_d) i j)
    = (fun tau : 'M[C^o]_(d*d) => \sum_(k : 'I_d) tau (mxvec_index i k) (mxvec_index j k)).
  by apply: funext => tau; rewrite mxE.
apply: (continuous_sum
    (f := fun (k:'I_d) (tau : 'M[C^o]_(d*d)) => tau (mxvec_index i k) (mxvec_index j k))) => k _.
exact: coord_continuous.
Qed.

Lemma ptraceL_continuous (d : nat) :
  continuous (fun tau : 'M[C^o]_(d*d) => ptraceL tau : 'M[C^o]_d).
Proof.
move=> tau0.
apply: continuous_into_mx => i j.
have -> : (fun tau : 'M[C^o]_(d*d) => (ptraceL tau : 'M[C^o]_d) i j)
    = (fun tau : 'M[C^o]_(d*d) => \sum_(k : 'I_d) tau (mxvec_index k i) (mxvec_index k j)).
  by apply: funext => tau; rewrite mxE.
apply: (continuous_sum
    (f := fun (k:'I_d) (tau : 'M[C^o]_(d*d)) => tau (mxvec_index k i) (mxvec_index k j))) => k _.
exact: coord_continuous.
Qed.

Lemma ptraceR_fiber_closed (d : nat) (rho : 'M[C^o]_d) :
  closed [set tau : 'M[C^o]_(d*d) | ptraceR tau = rho].
Proof. apply: pmnz_preimage_eq_closed; exact: ptraceR_continuous. Qed.

Lemma ptraceL_fiber_closed (d : nat) (sigma : 'M[C^o]_d) :
  closed [set tau : 'M[C^o]_(d*d) | ptraceL tau = sigma].
Proof. apply: pmnz_preimage_eq_closed; exact: ptraceL_continuous. Qed.

(** *** [psdmx] is closed

    [psdmx M] is an ARBITRARY (not finite) intersection, over every row
    vector [v], of the closed half-space where the quadratic form
    [v *m M *m v^t* ] at position [ord0, ord0] is nonnegative: closed
    since it is the preimage, under that continuous quadratic-form map,
    of the nonnegative cone [{z : C | 0 <= z}] -- itself closed, decomposed via
    [lecE] as [Im z = 0] (closed, preimage of [0] under [Im_continuous])
    intersected with [0 <= Re z] (closed, preimage of a closed half-line
    under [Re_continuous]). Continuity of the quadratic form itself
    reduces, via [mulmx_continuous_left]/[mulmx_continuous_right] (fixed-
    matrix multiplication on either side, each continuous entrywise by
    [continuous_sum] since matrix multiplication is a finite sum), to
    composing two continuous linear maps and a coordinate projection. *)

Lemma mulmx_continuous_left (p n m : nat) (A : 'M[C^o]_(p,n)) :
  continuous (fun M : 'M[C^o]_(n,m) => A *m M : 'M[C^o]_(p,m)).
Proof.
move=> M0.
apply: continuous_into_mx => i j.
have -> : (fun M : 'M[C^o]_(n,m) => (A *m M : 'M[C^o]_(p,m)) i j)
    = (fun M : 'M[C^o]_(n,m) => \sum_(k : 'I_n) A i k * M k j).
  by apply: funext => M; rewrite mxE.
apply: (continuous_sum (f := fun (k:'I_n) (M : 'M[C^o]_(n,m)) => A i k * M k j)) => k _.
apply: (continuous_comp (f := fun M : 'M[C^o]_(n,m) => M k j) (g := *%R (A i k))).
  exact: coord_continuous.
exact: mulrl_continuous.
Qed.

Lemma mulmx_continuous_right (n m q : nat) (B : 'M[C^o]_(m,q)) :
  continuous (fun M : 'M[C^o]_(n,m) => M *m B : 'M[C^o]_(n,q)).
Proof.
move=> M0.
apply: continuous_into_mx => i j.
have -> : (fun M : 'M[C^o]_(n,m) => (M *m B : 'M[C^o]_(n,q)) i j)
    = (fun M : 'M[C^o]_(n,m) => \sum_(k : 'I_m) M i k * B k j).
  by apply: funext => M; rewrite mxE.
apply: (continuous_sum (f := fun (k:'I_m) (M : 'M[C^o]_(n,m)) => M i k * B k j)) => k _.
apply: (continuous_comp (f := fun M : 'M[C^o]_(n,m) => M i k) (g := *%R^~ (B k j))).
  exact: coord_continuous.
exact: mulrr_continuous.
Qed.

Lemma quad_form_continuous (n : nat) (v : 'rV[C^o]_n) :
  continuous (fun M : 'M[C^o]_n => (v *m M *m v^t*) ord0 ord0 : C^o).
Proof.
move=> M0.
apply: (continuous_comp
    (f := fun M : 'M[C^o]_n => v *m M *m v^t* : 'M[C^o]_1)
    (g := fun N : 'M[C^o]_1 => N ord0 ord0)); last exact: coord_continuous.
apply: (continuous_comp
    (f := fun M : 'M[C^o]_n => v *m M : 'M[C^o]_(1,n))
    (g := fun N : 'M[C^o]_(1,n) => N *m v^t* : 'M[C^o]_1)).
  exact: mulmx_continuous_left.
exact: mulmx_continuous_right.
Qed.

Lemma C_ge0_closed : closed [set z : C^o | 0 <= (z:C)].
Proof.
have Heq : [set z : C^o | 0 <= (z:C)] =
    [set z : C^o | (complex.Im (z:C) : R^o) = 0] `&`
    [set z : C^o | 0 <= (complex.Re (z:C) : R^o)].
  apply/seteqP; split => z /=.
    rewrite lecE /= => /andP[/eqP HIm HRe].
    by split=> //; rewrite -HIm.
  move=> [HIm HRe].
  by rewrite lecE /= HIm eqxx HRe.
rewrite Heq.
apply: closedI.
  apply: pmnz_preimage_eq_closed; exact: Im_continuous.
apply: (preimage_closed (f := fun z : C^o => complex.Re (z:C) : R^o) (D := [set x : R^o | 0 <= x])).
  exact: in1W Re_continuous.
exact: closed_ge.
Qed.

Lemma psdmx_closed (n : nat) : closed [set M : 'M[C^o]_n | psdmx M].
Proof.
have Heq : [set M : 'M[C^o]_n | psdmx M] =
    \bigcap_(v : 'rV[C^o]_n) [set M : 'M[C^o]_n | 0 <= ((v *m M *m v^t*) ord0 ord0 : C)].
  apply/seteqP; split => M HM.
    by move=> v _; exact: HM v.
  move=> v; apply: (HM v); by [].
rewrite Heq.
apply: closed_bigI => v _.
have -> : [set M : 'M[C^o]_n | 0 <= ((v *m M *m v^t*) ord0 ord0 : C)]
    = (fun M : 'M[C^o]_n => (v *m M *m v^t*) ord0 ord0 : C^o) @^-1`
        [set z : C^o | 0 <= (z:C)] by [].
apply: preimage_closed; last exact: C_ge0_closed.
have cf := @quad_form_continuous n v.
exact: in1W cf.
Qed.
