(** * Positive semidefinite matrices: a polarization identity

    The key fact proved here is [psd_quad_zero_mx]: if [M] is a PSD
    Hermitian operator and [Tr[W M W^t*]] vanishes for some matrix [W],
    then already [W *m M = 0] outright (not merely "on average"). This is
    what lets [QuantumOptimalTransport.v] turn "the antisymmetric part of a
    coupling [tau] has zero expectation" into "[tau] is exactly symmetric
    under the swap [F_d]", which is the crux of showing the quantum optimal
    transport cost only vanishes between equal states.

    The single-vector case ([psd_quad_zero_row]) is proved by a
    polarization/AM-GM argument: testing the defining inequality of
    [psdmx M] at the specific vector [V := (d+1) *: w + (- e) *: r], where
    [r := w *m M], [e := <r,r>], [d := <r,M r>], collapses (via
    [quad_identity]) to the inequality [0 <= - e^2 (d+2)]. Since [d >= 0],
    this forces [e = <r,r> = 0], hence [r = w *m M = 0]. The matrix case
    ([psd_quad_zero_mx]) reduces to the single-vector case one row of [W]
    at a time, using that [Tr] being zero forces every (necessarily
    nonnegative) diagonal term of the PSD matrix [W M W^t*] to vanish. *)

From QOT Require Export Prelude.
From QOT Require Export QuantumStates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Elementary facts about the Hermitian conjugate [^t*] *)

Lemma trmxC_add (m n : nat) (A B : 'M[C]_(m, n)) : (A + B)^t* = A^t* + B^t*.
Proof. by apply/matrixP => i j; rewrite !mxE rmorphD. Qed.

Lemma trmxC_sub (m n : nat) (A B : 'M[C]_(m, n)) : (A - B)^t* = A^t* - B^t*.
Proof. by apply/matrixP => i j; rewrite !mxE rmorphB. Qed.

Lemma trmxC_scale (m n : nat) (c : C) (A : 'M[C]_(m, n)) :
  (c *: A)^t* = (conjC c) *: A^t*.
Proof. by apply/matrixP => i j; rewrite !mxE rmorphM. Qed.

Lemma trmxC1 (n : nat) : (1%:M : 'M[C]_n)^t* = 1%:M.
Proof. by apply/matrixP => i j; rewrite !mxE eq_sym conjC_nat. Qed.

(** [X *m M *m X^t* ] is always Hermitian when [M] is. *)
Lemma sesq_herm (n : nat) (M : 'M[C]_n) (k : nat) (X : 'M[C]_(k, n)) :
  M \is hermsymmx -> (X *m M *m X^t*) \is hermsymmx.
Proof.
rewrite herm_eq => /eqP HM.
by rewrite herm_eq !trmxC_mul trmxCK -HM mulmxA.
Qed.

(** The single diagonal entry of a Hermitian [1 x 1] matrix is
    self-conjugate, i.e. "real". *)
Lemma herm1_conjC (X : 'M[C]_1) :
  X \is hermsymmx -> conjC (X ord0 ord0) = X ord0 ord0.
Proof. by rewrite herm_eq => /eqP HX; rewrite {2}HX !mxE. Qed.

(** Plain-[conjC]-headed restatements of generic additive/ring-morphism
    facts about [conjC]: the generic lemmas ([raddfN], [raddfD], ...) go
    through a different (though convertible) canonical-structure
    projection than a bare [conjC] head, which defeats later [rewrite]s
    that match syntactically. Restating them once here, and using only
    these from then on, keeps everything downstream syntactically uniform. *)
Lemma conjC_opp (x : C) : conjC (- x) = - conjC x.
Proof. exact: raddfN. Qed.

Lemma conjC_add (x y : C) : conjC (x + y) = conjC x + conjC y.
Proof. exact: raddfD. Qed.

Lemma conjC_sum (I : finType) (P : pred I) (F : I -> C) :
  conjC (\sum_(i | P i) F i) = \sum_(i | P i) conjC (F i).
Proof. exact: raddf_sum. Qed.

(** The trace of the conjugate transpose is the conjugate of the trace. *)
Lemma trace_conjC (n : nat) (A : 'M[C]_n) : conjC (\tr A) = \tr (A^t*).
Proof.
rewrite /mxtrace conjC_sum.
by apply: eq_bigr => i _; rewrite !mxE.
Qed.

(** A self-conjugate complex number with zero real part is zero. *)
Lemma selfconj_re0_eq0 (z : C) : conjC z = z -> complex.Re z = 0 -> z = 0.
Proof.
case: z => a b /= /eqP; rewrite eq_complex /= => /andP [_ /eqP Hb] Ha.
have Hbb : b + b = 0 by rewrite -{1}Hb addNr.
have Hb0 : b = 0.
  apply/eqP; move: Hbb; rewrite -mulr2n => /eqP.
  by rewrite mulrn_eq0 => /orP [//|//].
by rewrite Ha Hb0.
Qed.

(** ** The self Hermitian form of a row vector *)

Lemma rv_selfdot_herm (n : nat) (w : 'rV[C]_n) : (w *m w^t*) \is hermsymmx.
Proof. by rewrite herm_eq trmxC_mul trmxCK. Qed.

Lemma rv_selfdot_ge0 (n : nat) (w : 'rV[C]_n) : 0 <= (w *m w^t*) ord0 ord0.
Proof.
rewrite mxE.
under eq_bigr => k _ do rewrite !mxE.
by apply: sumr_ge0 => k _; exact: mul_conjC_ge0.
Qed.

Lemma rv_selfdot_eq0 (n : nat) (w : 'rV[C]_n) :
  (w *m w^t*) ord0 ord0 = 0 -> w = 0.
Proof.
rewrite mxE => Hsum.
have Heq : \sum_(k : 'I_n) (w ord0 k * conjC (w ord0 k))
           = \sum_(j : 'I_n) w ord0 j * (w^t*) j ord0.
  by apply: eq_bigr => k _; rewrite !mxE.
have Hsum' : \sum_(k : 'I_n) (w ord0 k * conjC (w ord0 k)) = 0 by rewrite Heq.
have Hterm := psumr_eq0P (fun k (_ : true) => mul_conjC_ge0 (w ord0 k)) Hsum'.
apply/matrixP => i j; rewrite ord1 mxE.
by move/eqP: (Hterm j erefl); rewrite mul_conjC_eq0 => /eqP.
Qed.

(** ** The polarization identity itself *)

(** The scalar identity driving [psd_quad_zero_row]: expanding
    [V M V^t* ] at [V := (d+1) w - e r] collapses to [-e^2 (d+2)]. Proved
    by hand since this development has no [ring] tactic available for
    [C]. *)
Lemma quad_identity (e d : C) :
  (d + 1) * (- e) * e + ((d + 1) * (- e) * e + e * e * d) = - (e * e) * (d + 2).
Proof.
rewrite mulrDl !mul1r !mulNr !mulrDr !mulr1 !opprD.
rewrite !mulrBl !mulrN.
rewrite !mulNr ![d * e * e]mulrAC [d * e]mulrC.
rewrite ![e * d * e]mulrAC.
rewrite addrA addrC -!addrA.
rewrite addrA subrr add0r.
by rewrite addrC -addrA.
Qed.

(** The core "polarization" lemma: if [M] is PSD Hermitian and the
    quadratic form [w M w^t* ] vanishes at a row vector [w], then already
    [w M = 0]. *)
Lemma psd_quad_zero_row (n : nat) (M : 'M[C]_n) (w : 'rV[C]_n) :
  psdmx M -> M \is hermsymmx -> (w *m M *m w^t*) ord0 ord0 = 0 -> w *m M = 0.
Proof.
move=> Mpsd Mherm Hw0.
have HMs : M^t* = M.
  by move: Mherm; rewrite herm_eq => /eqP <-.
set r := w *m M.
have Hrt : r^t* = M *m w^t*.
  by rewrite /r trmxC_mul HMs.
have HQA : (w *m M *m r^t*) ord0 ord0 = (r *m r^t*) ord0 ord0.
  by rewrite Hrt !mulmxA.
have HQB : (r *m M *m w^t*) ord0 ord0 = (r *m r^t*) ord0 ord0.
  by rewrite {2}/r -!mulmxA Hrt.
set e := (r *m r^t*) ord0 ord0.
set d := (r *m M *m r^t*) ord0 ord0.
have He0 : 0 <= e := rv_selfdot_ge0 r.
have Hd0 : 0 <= d := Mpsd r.
have Hec : conjC e = e := herm1_conjC (rv_selfdot_herm r).
have Hdc : conjC d = d := herm1_conjC (sesq_herm r Mherm).
set V := (d + 1) *: w + (- e) *: r.
have HVt : V^t* = (d + 1) *: w^t* + (- e) *: r^t*.
  by rewrite /V trmxC_add !trmxC_scale conjC_opp Hec conjC_add Hdc conjC1.
have HVM : V *m M = (d + 1) *: r + (- e) *: (r *m M).
  by rewrite /V mulmxDl -!scalemxAl.
have Hs1 : \sum_(j < n) r ord0 j * (w^t*) j ord0 = 0.
  have -> : \sum_(j < n) r ord0 j * (w^t*) j ord0 = (r *m w^t*) ord0 ord0.
    by rewrite mxE.
  by rewrite /r Hw0.
have Hs2 : \sum_(j < n) r ord0 j * (r^t*) j ord0 = e.
  by rewrite -[RHS]/((r *m r^t*) ord0 ord0) mxE.
have Hs3 : \sum_(j < n) (r *m M) ord0 j * (w^t*) j ord0 = e.
  have -> : \sum_(j < n) (r *m M) ord0 j * (w^t*) j ord0
            = (r *m M *m w^t*) ord0 ord0.
    by rewrite mxE.
  by rewrite HQB.
have Hs4 : \sum_(j < n) (r *m M) ord0 j * (r^t*) j ord0 = d.
  by rewrite -[RHS]/((r *m M *m r^t*) ord0 ord0) mxE.
have HQV : (V *m M *m V^t*) ord0 ord0 = - (e * e) * (d + 2).
  rewrite HVM HVt mulmxDl !mulmxDr -!scalemxAl -!scalemxAr !scalerA.
  rewrite !mxE Hs1 Hs2 Hs3 Hs4 mulr0 add0r [(- e) * (d + 1)]mulrC mulrNN.
  exact: quad_identity.
have HVpsd : 0 <= (V *m M *m V^t*) ord0 ord0 := Mpsd V.
rewrite HQV in HVpsd.
have H2 : 0 <= (2:C) by [].
have Hd2 : 0 <= d + 2 := addr_ge0 Hd0 H2.
have Hee0 : 0 <= e * e := mulr_ge0 He0 He0.
have Hprod_ge0 : 0 <= (e * e) * (d + 2) := mulr_ge0 Hee0 Hd2.
have Hprod_le0 : (e * e) * (d + 2) <= 0.
  by rewrite -oppr_ge0 -mulNr.
have Hprod0 : (e * e) * (d + 2) = 0.
  by apply/eqP; rewrite eq_le Hprod_le0 Hprod_ge0.
have Hd2n0 : d + 2 != 0.
  have H2d : 2 <= d + 2 by rewrite addrC lerDl.
  have H02 : (0:C) < 2 by [].
  have Hpos : 0 < d + 2 := lt_le_trans H02 H2d.
  by rewrite lt0r_neq0.
have Hee : e * e = 0.
  move/eqP: Hprod0; rewrite mulf_eq0 (negbTE Hd2n0) orbF => /eqP.
  by [].
have He : e = 0.
  move/eqP: Hee; rewrite mulf_eq0 orbb => /eqP.
  by [].
by apply: rv_selfdot_eq0; rewrite -/e He.
Qed.

(** The single diagonal entry of [(row i W) *m M *m (row i W)^t* ] equals
    the [(i,i)] entry of [W *m M *m W^t* ], connecting the per-row
    quadratic forms used by [psd_quad_zero_row] to the trace used by
    [psd_quad_zero_mx]. *)
Lemma row_diag_entry (n k : nat) (M : 'M[C]_n) (W : 'M[C]_(k, n)) (i : 'I_k) :
  (row i W *m M *m (row i W)^t*) ord0 ord0 = (W *m M *m W^t*) i i.
Proof.
rewrite -row_mul !mxE.
by apply: eq_bigr => l _; rewrite !mxE.
Qed.

(** The matrix-level generalization of [psd_quad_zero_row]: if [M] is PSD
    Hermitian and [Tr[W M W^t* ]] vanishes, every row of [W] satisfies the
    single-vector hypothesis of [psd_quad_zero_row] (each diagonal term of
    the PSD matrix [W M W^t* ] is itself [>= 0] and they sum to the
    trace), so [W *m M = 0] entirely. *)
Lemma psd_quad_zero_mx (n k : nat) (M : 'M[C]_n) (W : 'M[C]_(k, n)) :
  psdmx M -> M \is hermsymmx -> \tr (W *m M *m W^t*) = 0 -> W *m M = 0.
Proof.
move=> Mpsd Mherm HW0.
have Hdiag : forall i : 'I_k, 0 <= (row i W *m M *m (row i W)^t*) ord0 ord0.
  by move=> i; exact: Mpsd (row i W).
have Heq : \sum_(i < k) (row i W *m M *m (row i W)^t*) ord0 ord0
           = \tr (W *m M *m W^t*).
  rewrite /mxtrace; apply: eq_bigr => i _; exact: row_diag_entry.
have Hsum : \sum_(i < k) (row i W *m M *m (row i W)^t*) ord0 ord0 = 0.
  by rewrite Heq HW0.
have Hrow := psumr_eq0P (fun i (_ : true) => Hdiag i) Hsum.
apply/matrixP => i j.
have := psd_quad_zero_row Mpsd Mherm (Hrow i erefl).
rewrite -row_mul => /matrixP /(_ ord0 j).
by rewrite !mxE.
Qed.

(** ** Boundedness: a density operator has [mx_norm <= 1]

    This is the algebraic content needed for §5.4 of the compactness
    handoff: PSD + Hermitian + trace 1 forces every entry to have modulus
    at most 1, hence [mx_norm tau <= 1] (proved in [Compactness.v], which
    combines [is_density_entry_le1] below with the generic entrywise bound
    [mx_norm_le_numField]).

    The diagonal bound ([mx_diag_le1]) is elementary: the diagonal entries
    are nonnegative ([mx_diag_ge0], itself [psdmx] tested at the standard
    basis row vector [delta_mx ord0 i], via [delta_cross]) and sum to the
    trace, so each is at most the trace ([mxtrace]'s [bigD1] split).

    The off-diagonal bound ([psd_offdiag_sq], a Cauchy-Schwarz-type
    inequality [|M i j|^2 <= M i i * M j j]) is the substantial new
    argument: testing [psdmx M] at [v := M j j *: e_i - M i j *: e_j]
    (a concrete choice, no division needed) and expanding via
    [delta_bilinear] gives [0 <= M j j * (M j j * M i i - M i j * conjC
    (M i j))]; when [M j j > 0] this is exactly the claimed inequality
    (via [pmulr_rge0]), and when [M j j = 0] the whole [j]-th row of [M]
    vanishes ([mx_diag0_row0], via [psd_quad_zero_row] applied to
    [e_j]), forcing [M i j = 0] too. The final polynomial identity
    underlying [delta_bilinear]'s expansion is [offdiag_identity],
    proved by hand (no [ring] tactic for [C], as elsewhere in this file). *)

(** [delta_mx ord0 i], multiplied into [M] on the left, picks out row [i]
    of [M] -- the basic fact driving all the [delta_*] lemmas below. *)
Lemma delta_mul (n : nat) (M : 'M[C]_n) (i k : 'I_n) :
  ((delta_mx ord0 i : 'rV[C]_n) *m M) ord0 k = M i k.
Proof.
rewrite mxE.
under eq_bigr => l _ do rewrite mxE.
rewrite (bigD1 i) //= eqxx mul1r big1 ?addr0 // => l /negbTE Hl.
by rewrite Hl mul0r.
Qed.

(** Testing [M] at the pair of standard basis row vectors [e_i, e_j]
    recovers the entry [M i j] exactly -- the identity used throughout
    to connect the PSD quadratic form ([psdmx]) to individual entries of
    [M]. ([delta_cross i i] is [delta_quad]/[delta_cross]'s diagonal
    case, needed by [mx_diag_ge0].) *)
Lemma delta_cross (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  ((delta_mx ord0 i : 'rV[C]_n) *m M *m (delta_mx ord0 j : 'rV[C]_n)^t*) ord0 ord0 = M i j.
Proof.
rewrite mxE.
under eq_bigr => k _ do rewrite delta_mul !mxE eqxx conjC_nat.
rewrite (bigD1 j) //= eqxx mulr1 big1 ?addr0 // => k /negbTE Hk.
by rewrite Hk mulr0.
Qed.

(** The matrix-level (pre-entry-projection) form of [delta_cross]: the
    whole [1 x 1] product matrix, not just its unique entry, equals the
    constant matrix [(M i j)%:M]. Needed as a rewrite target inside
    [delta_bilinear]'s proof, where the four cross terms appear as bare
    matrix subterms (wrapped in further [*:]/[+]), not yet entry-projected
    -- rewriting at the entry level directly there is ambiguous, since
    [mxE] cannot tell apart "unfold this product's entry" from "unfold the
    outer sum/scale's entry" (see the compactness handoff's §4 gotchas for
    the general pattern). *)
Lemma delta_cross_mx (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  (delta_mx ord0 i : 'rV[C]_n) *m M *m (delta_mx ord0 j : 'rV[C]_n)^t* = (M i j)%:M.
Proof.
apply/matrixP => x y.
by rewrite ord1 [y]ord1 delta_cross [X in _ = X]mxE eqxx mulr1n.
Qed.

(** The general bilinear expansion of the PSD quadratic form at a
    combination of two standard basis vectors: [(a e_i + b e_j) M (c e_i +
    d e_j)^t*] expands into the four "cross terms" [M i i], [M i j], [M j
    i], [M j j], each weighted by the appropriate product of coefficients
    (conjugating the *right*-hand coefficients, as the sesquilinear form
    demands). This is the key reusable step of [psd_offdiag_sq]: it lets
    a single concrete choice of [(a,b,c,d)] (namely [a=c=M j j],
    [b=d=-M i j], see [psd_offdiag_sq]'s proof) expand the specific vector
    [v] used there without repeating this (nontrivial) distributivity
    argument by hand. *)
Lemma delta_bilinear (n : nat) (M : 'M[C]_n) (i j : 'I_n) (a b c d : C) :
  (((a *: (delta_mx ord0 i : 'rV[C]_n)) + (b *: (delta_mx ord0 j : 'rV[C]_n))) *m M *m
   ((c *: (delta_mx ord0 i : 'rV[C]_n)) + (d *: (delta_mx ord0 j : 'rV[C]_n)))^t*) ord0 ord0 =
  a * conjC c * M i i + b * conjC c * M j i + (a * conjC d * M i j + b * conjC d * M j j).
Proof.
rewrite mulmxDl trmxC_add !trmxC_scale !mulmxDr !mulmxDl -!scalemxAl -!scalemxAr.
rewrite !delta_cross_mx !mxE !eqxx !mulr1n.
by rewrite !mulrA.
Qed.

(** A diagonal entry of a Hermitian matrix is self-conjugate ("real"). *)
Lemma mx_diag_conjC (n : nat) (M : 'M[C]_n) (i : 'I_n) :
  M \is hermsymmx -> conjC (M i i) = M i i.
Proof. by rewrite herm_eq => /eqP HM; rewrite {2}HM !mxE. Qed.

(** A diagonal entry of a PSD matrix is nonnegative: [psdmx M] tested at
    the standard basis row vector [delta_mx ord0 i]. *)
Lemma mx_diag_ge0 (n : nat) (M : 'M[C]_n) (i : 'I_n) :
  psdmx M -> 0 <= M i i.
Proof. move=> Mpsd; have := Mpsd (delta_mx ord0 i : 'rV[C]_n). by rewrite delta_cross. Qed.

(** If a diagonal entry of a PSD Hermitian matrix vanishes, the whole
    corresponding row vanishes -- [psd_quad_zero_row] applied at the
    standard basis vector [e_i]. Used by [psd_offdiag_sq] to handle the
    degenerate case [M j j = 0] of the Cauchy-Schwarz argument. *)
Lemma mx_diag0_row0 (n : nat) (M : 'M[C]_n) (i : 'I_n) :
  psdmx M -> M \is hermsymmx -> M i i = 0 -> forall k, M i k = 0.
Proof.
move=> Mpsd Mherm Hii k.
have H0 : ((delta_mx ord0 i : 'rV[C]_n) *m M *m (delta_mx ord0 i : 'rV[C]_n)^t*) ord0 ord0 = 0.
  by rewrite delta_cross.
have := psd_quad_zero_row Mpsd Mherm H0.
move=> /matrixP /(_ ord0 k).
by rewrite delta_mul mxE.
Qed.

(** Hermitian symmetry, spelled out entrywise: [M j i] is the conjugate of
    [M i j]. *)
Lemma mx_herm_sym (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  M \is hermsymmx -> M j i = conjC (M i j).
Proof. by rewrite herm_eq => /eqP HM; rewrite {1}HM !mxE. Qed.

(** The scalar polynomial identity underlying [psd_offdiag_sq]'s
    Cauchy-Schwarz argument: expanding [(a e_i - e e_j) M (a e_i - e
    e_j)^t*] (via [delta_bilinear], with [a := M j j] real and [e := M i
    j], [f := conjC e]) collapses to [a * (a * m - e * f)]. Proved by
    hand, as elsewhere in this file: no [ring] tactic is available for
    [C]. *)
Lemma offdiag_identity (a m e f : C) :
  a * a * m + (- e) * a * f + (a * (- f) * e + (- e) * (- f) * a) =
  a * (a * m - e * f).
Proof.
have E1 : (- e) * a * f = - (a * (e * f)).
  by rewrite mulNr [e * a]mulrC mulNr mulrA.
have E2 : a * (- f) * e = - (a * (e * f)).
  by rewrite mulrN mulNr -mulrA [f * e]mulrC.
have E3 : (- e) * (- f) * a = a * (e * f).
  by rewrite mulrNN [_ * a]mulrC mulrA.
by rewrite E1 E2 E3 addNr addr0 mulrBr -mulrA.
Qed.

(** The Cauchy-Schwarz-type bound: for [M] PSD Hermitian, [M i j * conjC
    (M i j) <= M i i * M j j] (i.e. [|M i j|^2 <= M i i * M j j]). The
    argument: test [psdmx M] at [v := M j j *: e_i - M i j *: e_j]. If
    [M j j = 0], [mx_diag0_row0] forces [M i j = 0] too, and the
    inequality is trivial ([0 <= 0]). Otherwise [M j j > 0], and
    expanding [(v M v^t* ) ord0 ord0 >= 0] via [delta_bilinear] and
    [offdiag_identity] gives exactly [0 <= M j j * (M j j * M i i - M i j
    * conjC (M i j))]; dividing by the positive [M j j] ([pmulr_rge0])
    gives the claim. *)
Lemma psd_offdiag_sq (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  psdmx M -> M \is hermsymmx -> M i j * conjC (M i j) <= M i i * M j j.
Proof.
move=> Mpsd Mherm.
have HMji : M j i = conjC (M i j) := mx_herm_sym i j Mherm.
have Hjj_c : conjC (M j j) = M j j := mx_diag_conjC j Mherm.
have Hjj_ge0 : 0 <= M j j := mx_diag_ge0 j Mpsd.
have Hii_ge0 : 0 <= M i i := mx_diag_ge0 i Mpsd.
case: (eqVneq (M j j) 0) => [Hjj0 | Hjj0].
  have Hrow0 : M j i = 0 := mx_diag0_row0 Mpsd Mherm Hjj0 i.
  move: HMji; rewrite Hrow0 => /esym/eqP; rewrite conjC_eq0 => /eqP ->.
  by rewrite conjC0 mulr0 Hjj0 mulr0.
have Hjj_gt0 : 0 < M j j by rewrite lt0r Hjj0 Hjj_ge0.
pose v := (M j j) *: (delta_mx ord0 i : 'rV[C]_n) - (M i j) *: (delta_mx ord0 j : 'rV[C]_n).
have Hv0 : 0 <= (v *m M *m v^t*) ord0 ord0 := Mpsd v.
have HQ : (v *m M *m v^t*) ord0 ord0 =
    M j j * (M j j * M i i - M i j * conjC (M i j)).
  rewrite /v.
  have -> : M j j *: (delta_mx ord0 i : 'rV[C]_n) - M i j *: (delta_mx ord0 j : 'rV[C]_n)
    = (M j j) *: (delta_mx ord0 i : 'rV[C]_n) + (- M i j) *: (delta_mx ord0 j : 'rV[C]_n).
    by rewrite scaleNr.
  rewrite (delta_bilinear M i j (M j j) (- M i j) (M j j) (- M i j)).
  rewrite Hjj_c conjC_opp HMji.
  exact: offdiag_identity.
rewrite HQ in Hv0.
move: Hv0; rewrite (pmulr_rge0 _ Hjj_gt0) subr_ge0 => H.
by rewrite [M i i * M j j]mulrC.
Qed.

(** Every diagonal entry of a PSD matrix of trace [1] is at most [1]:
    split the trace as [M i i] plus the (nonnegative) sum of the other
    diagonal entries. *)
Lemma mx_diag_le1 (n : nat) (M : 'M[C]_n) (i : 'I_n) :
  psdmx M -> \tr M = 1 -> M i i <= 1.
Proof.
move=> Mpsd Mtr1.
have Hsplit : \tr M = M i i + \sum_(k < n | k != i) M k k.
  by rewrite /mxtrace (bigD1 i).
have Hrest_ge0 : 0 <= \sum_(k < n | k != i) M k k.
  by apply: sumr_ge0 => k _; exact: mx_diag_ge0.
have Hle : M i i <= \tr M.
  by rewrite Hsplit lerDl.
by rewrite -Mtr1.
Qed.

(** Every entry of a PSD Hermitian matrix of trace [1] has modulus at
    most [1]: the diagonal case is [mx_diag_le1] plus [ger0_norm]; the
    general case combines [psd_offdiag_sq] with [mx_diag_le1] (giving
    [|M i j|^2 <= M i i * M j j <= 1]) and the monotonicity of squaring on
    nonnegative reals ([ler_pXn2r]) to conclude [|M i j| <= 1]. This
    covers the diagonal case too (there, [psd_offdiag_sq] degenerates to
    the trivial [M i i * conjC (M i i) <= M i i * M i i]), so no case
    split on [i = j] is needed. *)
Lemma mx_entry_le1 (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  psdmx M -> M \is hermsymmx -> \tr M = 1 -> `|M i j| <= 1.
Proof.
move=> Mpsd Mherm Mtr1.
have Hii1 := mx_diag_le1 i Mpsd Mtr1.
have Hjj1 := mx_diag_le1 j Mpsd Mtr1.
have Hii0 := mx_diag_ge0 i Mpsd.
have Hjj0 := mx_diag_ge0 j Mpsd.
have Hsq : M i j * conjC (M i j) <= M i i * M j j := psd_offdiag_sq i j Mpsd Mherm.
have Hprod1 : M i i * M j j <= 1 by rewrite -[1]mulr1; exact: ler_pM.
have Hsq1 : M i j * conjC (M i j) <= 1 := le_trans Hsq Hprod1.
have Hnorm_sq : `|M i j| ^+ 2 <= 1 by rewrite sqr_normc; exact: Hsq1.
have H1 : (1:C) ^+ 2 = 1 by rewrite expr1n.
rewrite -H1 in Hnorm_sq.
have Hnn : `|M i j| \is Num.nneg by rewrite qualifE; exact: normr_ge0.
have H1nn : (1:C) \is Num.nneg by rewrite qualifE; exact: ler01.
by move: Hnorm_sq; rewrite (ler_pXn2r (n := 2) isT Hnn H1nn).
Qed.

(** Restated for a density operator directly: this is the boundedness
    fact §5.4 of the compactness handoff needs -- combined in
    [Compactness.v] with [mx_norm_le_numField] to give [mx_norm tau <=
    1] for any density operator [tau]. *)
Lemma is_density_entry_le1 (n : nat) (M : 'M[C]_n) (i j : 'I_n) :
  is_density M -> `|M i j| <= 1.
Proof.
move=> [Mherm [Mpsd Mtr1]].
exact: mx_entry_le1 Mpsd Mherm Mtr1.
Qed.

(** Conjugation by any matrix [W] (not necessarily square or unitary)
    preserves positive semidefiniteness: the quadratic form of [W *m M *m
    W^t*] at [v] is that of [M] at [v *m W]. Generalizes
    [SymAsym.flip_psd_conj] (there, [W] is the square, self-adjoint,
    involutive [flipmx d]) to an arbitrary [W]. *)
Lemma psd_conj (n k : nat) (M : 'M[C]_n) (W : 'M[C]_(k, n)) :
  psdmx M -> psdmx (W *m M *m W^t*).
Proof.
move=> Mpsd v.
have -> : v *m (W *m M *m W^t*) *m v^t* = (v *m W) *m M *m (v *m W)^t*.
  by rewrite trmxC_mul !mulmxA.
exact: Mpsd.
Qed.

(** The trace of a PSD matrix is nonnegative: a sum of nonnegative diagonal
    entries ([mx_diag_ge0]). *)
Lemma mxtrace_psd_ge0 (n : nat) (M : 'M[C]_n) : psdmx M -> 0 <= \tr M.
Proof.
move=> Mpsd; rewrite /mxtrace; apply: sumr_ge0 => i _; exact: mx_diag_ge0.
Qed.

(** The "outer product" [u^t* *m u] of any row vector with itself is PSD:
    its quadratic form at [v] is the squared norm [rv_selfdot_ge0] of
    [v *m u^t*]. This is the rank-1 building block
    [QuantumOptimalTransport.T_diag_zero]'s witness coupling sums over an
    eigenbasis. *)
Lemma rv_outer_psd (n : nat) (u : 'rV[C]_n) : psdmx (u^t* *m u).
Proof.
move=> v.
have -> : v *m (u^t* *m u) *m v^t* = (v *m u^t*) *m (v *m u^t*)^t*.
  by rewrite trmxC_mul trmxCK !mulmxA.
exact: rv_selfdot_ge0.
Qed.

(** [psdmx] is closed under scaling by a nonnegative scalar. *)
Lemma psd_scale (n : nat) (c : C) (M : 'M[C]_n) :
  0 <= c -> psdmx M -> psdmx (c *: M).
Proof.
move=> c_ge0 Mpsd v.
rewrite -scalemxAr -scalemxAl mxE.
by apply: mulr_ge0 => //; exact: Mpsd.
Qed.

(** ... and under finite sums: both are needed to assemble a mixture
    [\sum_i c_i *: M_i] of PSD matrices (with [c_i >= 0]) into a PSD
    matrix, as [QuantumOptimalTransport.T_diag_zero]'s witness coupling
    does over an eigenbasis of a density operator. *)
Lemma psd_sum (n k : nat) (F : 'I_k -> 'M[C]_n) :
  (forall i, psdmx (F i)) -> psdmx (\sum_i F i).
Proof.
move=> HF v.
rewrite mulmx_sumr mulmx_suml.
rewrite summxE.
apply: sumr_ge0 => i _; exact: HF.
Qed.

(** Scaling a Hermitian matrix by a real scalar preserves Hermitian
    symmetry. *)
Lemma herm_scale_real (n : nat) (c : C) (M : 'M[C]_n) :
  conjC c = c -> M \is hermsymmx -> (c *: M) \is hermsymmx.
Proof.
move=> c_real Mherm.
rewrite herm_eq trmxC_scale c_real.
by move: Mherm; rewrite herm_eq => /eqP <-.
Qed.

(** Hermitian symmetry is preserved by finite sums, mirroring
    [trmxC_add]'s binary case via [big_ind2]. *)
Lemma herm_sum (n k : nat) (F : 'I_k -> 'M[C]_n) :
  (forall i, F i \is hermsymmx) -> \sum_i F i \is hermsymmx.
Proof.
move=> HF.
rewrite herm_eq.
have -> : (\sum_i F i)^t* = \sum_i (F i)^t*.
  elim/big_ind2: _ => //.
  by rewrite trmx0 map_mx0.
  by move=> x1 x2 y1 y2 <- <-; rewrite trmxC_add.
apply/eqP; apply: eq_bigr => i _.
by move: (HF i); rewrite herm_eq => /eqP <-.
Qed.

(** Expanding a conjugated diagonal matrix [A^t* *m diag_mx sp *m A] as a
    sum of rank-1 terms, one per row of [A]: this is the spectral theorem's
    [A = P^t* *m diag_mx sp *m P] (mathcomp's [orthomx_spectralP]) rewritten
    as the more familiar "[rho = sum_i lambda_i |v_i><v_i|]", with [row i A]
    playing the role of the bra [<v_i|] ([mathcomp.algebra.spectral]'s [P]
    is built from row vectors, per [row_diag_mx]/[schmidt]). Used by
    [QuantumOptimalTransport.T_diag_zero] to turn a density operator's
    spectral decomposition into a sum of witnesses [diag_kron_ptraceR]/
    [diag_kron_ptraceL] already know the marginals of. *)
Lemma spectral_sum_eq (n : nat) (A : 'M[C]_n) (sp : 'rV[C]_n) :
  A^t* *m diag_mx sp *m A = \sum_i sp ord0 i *: ((row i A)^t* *m row i A).
Proof.
apply/matrixP => p q.
rewrite summxE.
transitivity (\sum_(i < n) (A^t* *m diag_mx sp) p i * A i q).
  by rewrite !mxE.
under eq_bigr => i _ do rewrite mul_mx_diag.
under eq_bigr => i _ do rewrite mxE.
under eq_bigr => i _ do rewrite mxE.
under eq_bigr => i _ do rewrite mxE.
under [RHS]eq_bigr => k _ do rewrite mxE.
under [RHS]eq_bigr => k _ do rewrite mxE big_ord1 mxE mxE mxE.
under [RHS]eq_bigr => k _ do rewrite mxE.
apply: eq_bigr => i _.
by rewrite [conjC (A i p) * sp ord0 i]mulrC -mulrA.
Qed.

(** Every row of a unitary matrix is a unit vector. *)
Lemma row_unitary_norm1 (n : nat) (P : 'M[C]_n) (i : 'I_n) :
  P \is unitarymx -> (row i P *m (row i P)^t*) ord0 ord0 = 1.
Proof.
move=> /unitarymxP HP.
have -> : (row i P *m (row i P)^t*) ord0 ord0 = (P *m P^t*) i i.
  rewrite !mxE; apply: eq_bigr => k _.
  by rewrite !mxE.
by rewrite HP mxE eqxx.
Qed.

(** ** The trace of a product of two PSD matrices is nonnegative

    A generalization of [SymAsym.Re_tr_Pasym_ge0] from the specific
    idempotent projector [Pasym d] to an arbitrary PSD matrix: nonnegativity
    of [Tr[A B]] for PSD [A], [B] has nothing to do with the flip or with
    idempotence at all. [Re_tr_Pasym_ge0]'s proof is the special-case
    "idempotency trick" -- [\tr (tau *m Pasym d) = \tr (Pasym d *m tau *m
    Pasym d)] by cyclicity and [Pasym_idem], and the right-hand side is a
    trace of a PSD matrix ([psd_conj]) -- which only works because [Pasym d]
    is a projector. The general case instead diagonalizes [A] via the
    spectral theorem, exactly as
    [QuantumOptimalTransport.T_diag_zero]'s witness construction diagonalizes
    a density operator: writing [A = P^t* *m diag_mx sp *m P] with [P]
    unitary and [sp] the (necessarily nonnegative, since [A] is PSD)
    spectrum, cyclicity turns [Tr[A B]] into [Tr[diag_mx sp *m (P *m B *m
    P^t* )]], a sum [sp_i * (P *m B *m P^t* )_{ii}] of products of
    nonnegative terms ([sp_i] from [A]'s positivity, the diagonal entries of
    [P *m B *m P^t* ] from [B]'s positivity, via [psd_conj] and
    [row_diag_entry]). *)

(** The trace of [diag_mx sp *m Q] is a sum of the pairwise products of
    [sp]'s entries with [Q]'s diagonal entries, so it is nonnegative whenever
    both are. The elementary arithmetic core of [psd_trace_mul_ge0]. *)
Lemma trace_mul_diag_ge0 (n : nat) (sp : 'rV[C]_n) (Q : 'M[C]_n) :
  (forall i, 0 <= sp ord0 i) -> (forall i, 0 <= Q i i) ->
  0 <= \tr (diag_mx sp *m Q).
Proof.
move=> Hsp HQ.
rewrite /mxtrace.
under eq_bigr => i _ do rewrite mul_diag_mx mxE.
apply: sumr_ge0 => i _.
exact: mulr_ge0 (Hsp i) (HQ i).
Qed.

Lemma psd_trace_mul_ge0 (n : nat) (A B : 'M[C]_n) :
  psdmx A -> A \is hermsymmx -> psdmx B -> 0 <= \tr (A *m B).
Proof.
move=> Apsd Aherm Bpsd.
have Hnorm : A \is normalmx := hermitian_normalmx Aherm.
have HPunit : spectralmx A \is unitarymx := spectral_unitarymx A.
have HPinv : invmx (spectralmx A) = (spectralmx A)^t* := invmx_unitary HPunit.
have Hspec : A = (spectralmx A)^t* *m diag_mx (spectral_diag A) *m spectralmx A.
  by rewrite -HPinv; apply/orthomx_spectralP.
have HPP : spectralmx A *m (spectralmx A)^t* = 1%:M.
  by apply/eqP; move: HPunit; rewrite qualifE.
have HDeq : spectralmx A *m A *m (spectralmx A)^t* = diag_mx (spectral_diag A).
  rewrite {2}Hspec mulmxA mulmxA HPP mul1mx -mulmxA HPP mulmx1.
  by [].
have HDpsd : psdmx (diag_mx (spectral_diag A)).
  by rewrite -HDeq; exact: psd_conj.
have Hspnn : forall i : 'I_n, 0 <= spectral_diag A ord0 i.
  move=> i; have H := mx_diag_ge0 i HDpsd.
  by move: H; rewrite mxE eqxx mulr1n.
pose P := spectralmx A.
pose Q := P *m B *m P^t*.
have HQdiag : forall i, 0 <= Q i i.
  move=> i; rewrite -row_diag_entry; exact: Bpsd.
have Htr : \tr (A *m B) = \tr (diag_mx (spectral_diag A) *m Q).
  have -> : A *m B = (spectralmx A)^t* *m (diag_mx (spectral_diag A) *m spectralmx A *m B).
    by rewrite {1}Hspec !mulmxA.
  rewrite mxtrace_mulC.
  congr (\tr _).
  rewrite /Q !mulmxA.
  by [].
rewrite Htr.
apply: trace_mul_diag_ge0 => //.
Qed.

(** Restated with [complex.Re], matching the shape [T]/[Tc]'s objective
    actually needs (the trace is already real here, but that fact is not
    separately recorded -- [lecE] gives both at once). *)
Lemma Re_psd_trace_mul_ge0 (n : nat) (A B : 'M[C]_n) :
  psdmx A -> A \is hermsymmx -> psdmx B -> 0 <= complex.Re (\tr (A *m B)).
Proof.
move=> Apsd Aherm Bpsd.
have H := psd_trace_mul_ge0 Apsd Aherm Bpsd.
move: H; rewrite lecE => /andP[_ H].
by [].
Qed.
