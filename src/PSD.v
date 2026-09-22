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
