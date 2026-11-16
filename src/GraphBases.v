(** * Layered graphs over arbitrary vertex labels

    [LayeredGraphs.v] works in the coordinates given by the two bases
    [{|x_i>}] and [{|y_j>}] that label the vertices. This file makes the
    bases explicit: [X] and [Y] are the unitary matrices whose columns are
    the basis vectors, [|x_i> = col i X] and [|y_j> = col j Y], and the
    interpretation of a layer in [H_1 ⊗ H_2] is

      [|φ_λ> = \sum_ij λ_ij |x_i> ⊗ |y_j> = (X ⊗ Y) vec(Λ)].

    Everything in Sections 3-5 of the notes transfers along the unitary
    [X ⊗ Y]: Lemma 1 (the marginals, read in the basis labelling their own
    side), soundness and completeness. The file ends with Lemma 5 of
    Section 7.2, relabelling the source side in the target basis. *)

From QOT Require Export LayeredGraphs.
From QOT Require Export GraphOperations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** ** Local unitaries on a bipartite operator *)

Lemma kron_split12 (d : nat) (A B : 'M[C]_d) :
  A *t* B = (A *t* 1%:M) *m (1%:M *t* B).
Proof. by rewrite kron_mulmx mulmx1 mul1mx. Qed.

Lemma kron_split21 (d : nat) (A B : 'M[C]_d) :
  A *t* B = (1%:M *t* B) *m (A *t* 1%:M).
Proof. by rewrite kron_mulmx mulmx1 mul1mx. Qed.

Lemma ptraceR_kron_unitary2 (d : nat) (A U : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx ->
  ptraceR ((A *t* U) *m tau *m (A *t* U)^t*) = A *m ptraceR tau *m A^t*.
Proof.
move=> HU.
have -> : (A *t* U) *m tau *m (A *t* U)^t* =
    (A *t* 1%:M) *m ((1%:M *t* U) *m tau *m (1%:M *t* U)^t*) *m (A *t* 1%:M)^t*.
  by rewrite [A *t* U]kron_split12 trmxC_mul !mulmxA.
by rewrite ptraceR_kron1_conj ptraceR_kron1R_unitary.
Qed.

Lemma ptraceL_kron_unitary2 (d : nat) (U A : 'M[C]_d) (tau : 'M[C]_(d * d)) :
  U \is unitarymx ->
  ptraceL ((U *t* A) *m tau *m (U *t* A)^t*) = A *m ptraceL tau *m A^t*.
Proof.
move=> HU.
have -> : (U *t* A) *m tau *m (U *t* A)^t* =
    (1%:M *t* A) *m ((U *t* 1%:M) *m tau *m (U *t* 1%:M)^t*) *m (1%:M *t* A)^t*.
  by rewrite [U *t* A]kron_split21 trmxC_mul !mulmxA.
by rewrite ptraceL_kron1R_conj ptraceL_kron1_unitary.
Qed.

Lemma unitary_conj_density (n : nat) (U tau : 'M[C]_n) :
  U \is unitarymx -> is_density tau -> is_density (U *m tau *m U^t*).
Proof.
move=> HU [Hh [Hp Ht]]; split; [|split].
- exact: sesq_herm.
- exact: psd_conj.
- by rewrite unitary_conj_trace.
Qed.

(** [vec(A Λ) = (A ⊗ 1) vec(Λ)]: acting on the source side of a layer. *)
Lemma lket_mulmxl (d : nat) (A L : 'M[C]_d) :
  lket (A *m L) = (A *t* 1%:M) *m lket L.
Proof.
apply/matrixP => p q; rewrite ord1; case/mxvec_indexP: p => i j.
rewrite lketE kron1_mul_row mxE.
by apply: eq_bigr => a _; rewrite lketE.
Qed.

Section Bases.

Variable d : nat.
Variables X Y : 'M[C]_d.
Hypotheses (HX : X \is unitarymx) (HY : Y \is unitarymx).

Implicit Types (L : 'M[C]_d) (G : lgraph d).

Let HXY : X *t* Y \is unitarymx. Proof. exact: kron_unitary2. Qed.

(** ** Interpretation in the bases [X], [Y] *)

Definition bket L : 'cV[C]_(d * d) := (X *t* Y) *m lket L.

Definition blinterp L : 'M[C]_(d * d) := bket L *m (bket L)^t*.

Definition binterp G : 'M[C]_(d * d) := (X *t* Y) *m ginterp G *m (X *t* Y)^t*.

Definition bmargL G : 'M[C]_d := ptraceR (binterp G).
Definition bmargR G : 'M[C]_d := ptraceL (binterp G).

(** [G : ρ ⤳ σ] in the bases. *)
Definition btransports G (rho sigma : 'M[C]_d) : Prop :=
  [/\ is_lgraph G, bmargL G = rho & bmargR G = sigma].

Lemma blinterpE L : blinterp L = (X *t* Y) *m linterp L *m (X *t* Y)^t*.
Proof. by rewrite /blinterp /bket trmxC_mul !mulmxA. Qed.

(** Equation (20) in the bases: [⟦G⟧ = \sum_k |φ_k><φ_k|]. *)
Lemma binterp_sum G : binterp G = \sum_(L <- G) blinterp L.
Proof.
rewrite /binterp /ginterp mulmx_sumr mulmx_suml.
by apply: eq_bigr => L _; rewrite blinterpE.
Qed.

Lemma binterp_atom L : binterp (atom L) = blinterp L.
Proof. by rewrite binterp_sum big_seq1. Qed.

(** *** Lemma 1 in the bases

    The marginals are [X (\sum_k Λ Λ†) X†] and [Y (\sum_k Λ† Λ)^T Y†]:
    read as matrices in the basis labelling their own side they are the
    matrices of (23). *)
Lemma bmargL_mx G : bmargL G = X *m margL G *m X^t*.
Proof. by rewrite /bmargL /binterp ptraceR_kron_unitary2. Qed.

Lemma bmargR_mx G : bmargR G = Y *m margR G *m Y^t*.
Proof. by rewrite /bmargR /binterp ptraceL_kron_unitary2. Qed.

Lemma bmargL_basis G : X^t* *m bmargL G *m X = \sum_(L <- G) L *m L^t*.
Proof.
rewrite bmargL_mx !mulmxA unitary_trmxCV // mul1mx -mulmxA unitary_trmxCV //.
by rewrite mulmx1 margL_mx.
Qed.

Lemma bmargR_basis G : Y^t* *m bmargR G *m Y = (\sum_(L <- G) L^t* *m L)^T.
Proof.
rewrite bmargR_mx !mulmxA unitary_trmxCV // mul1mx -mulmxA unitary_trmxCV //.
by rewrite mulmx1 margR_mx.
Qed.

(** *** Theorem 1 (Soundness) in the bases *)
Theorem bgraph_soundness G :
  is_lgraph G -> QCouplings (bmargL G) (bmargR G) (binterp G).
Proof.
move=> HG; split=> //.
by apply: unitary_conj_density => //; exact: ginterp_density.
Qed.

(** *** Theorem 2 (Completeness) in the bases *)
Theorem bgraph_completeness (rho sigma : 'M[C]_d) (Gam : 'M[C]_(d * d)) :
  QCouplings rho sigma Gam ->
  exists G : lgraph d,
    [/\ binterp G = Gam, btransports G rho sigma,
        all (fun L => L != 0) G & (lg_K G <= d * d)%N].
Proof.
case=> Hdens [HR HL].
pose Gam' := (X *t* Y)^t* *m Gam *m (X *t* Y).
have HUU : (X *t* Y) *m (X *t* Y)^t* = 1%:M by apply/unitarymxP.
have Hdens' : is_density Gam'.
  have := unitary_conj_density (trmxC_unitary HXY) Hdens.
  by rewrite trmxCK.
have [HG Hinterp Hnz HK] := layers_of_density Hdens'.
have Hb : binterp (spec_graph Gam') = Gam.
  rewrite /binterp Hinterp /Gam' !mulmxA HUU mul1mx -mulmxA HUU.
  by rewrite mulmx1.
by exists (spec_graph Gam'); split=> //; split=> //; rewrite /bmargL /bmargR Hb.
Qed.

(** *** Corollary 1 (Equivalence) in the bases *)
Corollary bcouplings_are_graphs (rho sigma : 'M[C]_d) :
  QCouplings rho sigma =
  [set binterp G | G in
     [set G : lgraph d | btransports G rho sigma]].
Proof.
rewrite eqEsubset; split=> [Gam HGam | Gam [G [HG <- <-] <-]].
- have [G [Hinterp HG _ _]] := bgraph_completeness HGam.
  by exists G.
- exact: bgraph_soundness.
Qed.

End Bases.

(** ** Lemma 5 (Relabelling one side)

    Expanding the source labels in the target basis,
    [|x_i'> = \sum_i <y_i|x_i'> |y_i>], turns the amplitude matrix [Λ]
    into [Λ~] with [Λ~_ij = \sum_i' <y_i|x_i'> λ_i'j], equation (34). The
    inner products [<y_i|x_i'>] are the entries of [Y† X], so
    [Λ~ = Y† X Λ]. The same vector is then written with both sides
    labelled by the single basis [{|y_i>}], and the mass is unchanged. *)
Section Relabel.

Variable d : nat.
Variables X Y : 'M[C]_d.
Hypotheses (HX : X \is unitarymx) (HY : Y \is unitarymx).

Definition relabel (L : 'M[C]_d) : 'M[C]_d := Y^t* *m X *m L.

Lemma relabelE (L : 'M[C]_d) (i j : 'I_d) :
  relabel L i j = \sum_i' (Y^t* *m X) i i' * L i' j.
Proof. by rewrite mxE. Qed.

Lemma bket_relabel (L : 'M[C]_d) : bket X Y L = bket Y Y (relabel L).
Proof.
rewrite /bket /relabel lket_mulmxl mulmxA kron_mulmx mulmx1 !mulmxA.
by move/unitarymxP: HY => ->; rewrite mul1mx.
Qed.

Lemma blinterp_relabel (L : 'M[C]_d) :
  blinterp X Y L = blinterp Y Y (relabel L).
Proof. by rewrite /blinterp bket_relabel. Qed.

Lemma lmass_relabel (L : 'M[C]_d) : lmass (relabel L) = lmass L.
Proof.
have HU : Y^t* *m X \is unitarymx.
  by apply/unitarymxP; rewrite trmxC_mul trmxCK mulmxA -[_ *m X *m _]mulmxA;
     move/unitarymxP: HX => ->; rewrite mulmx1 unitary_trmxCV.
rewrite !lmass_trmx /relabel trmxC_mul mulmxA -[_ *m L *m _]mulmxA.
by rewrite unitary_conj_trace.
Qed.

(** In a common basis nothing is relabelled. *)
Lemma relabel_common (L : 'M[C]_d) : X = Y -> relabel L = L.
Proof. by move=> eqXY; rewrite /relabel eqXY unitary_trmxCV // mul1mx. Qed.

End Relabel.
