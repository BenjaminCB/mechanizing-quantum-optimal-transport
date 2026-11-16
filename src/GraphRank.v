(** * The number of layers and the rank of a coupling

    The count in Theorem 2 of "Quantum Couplings as Graphs" and the remark
    closing Section 5: the layered graph built from a coupling [Γ] has
    exactly [rank Γ <= d^2] layers, and no layered graph of [Γ] has fewer,
    since [⟦G⟧] is a sum of [K(G)] rank-one operators. The least number of
    layers in a layered graph of [Γ] is therefore [rank Γ], a property of
    the coupling and not of the layered graph. *)

From QOT Require Export LayeredGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** The rank of a diagonal matrix is the number of its non-zero diagonal
    entries: its row space is spanned by the corresponding standard basis
    vectors. *)
Lemma rank_diag_mx (n : nat) (sp : 'rV[C]_n) :
  \rank (diag_mx sp) = #|[pred k | sp ord0 k != 0]|.
Proof.
have eqD : (diag_mx sp == \sum_(k | sp ord0 k != 0) <<delta_mx (ord0 : 'I_1) k>>)%MS.
  apply/andP; split.
    apply/row_subP => i; rewrite row_diag_mx.
    have [->|nz] := eqVneq (sp ord0 i) 0; first by rewrite scale0r sub0mx.
    by apply: scalemx_sub; apply: (sumsmx_sup i) => //; rewrite genmxE.
  apply/sumsmx_subP => k nz; rewrite genmxE.
  have -> : delta_mx (ord0 : 'I_1) k = (sp ord0 k)^-1 *: row k (diag_mx sp).
    by rewrite row_diag_mx scalerA mulVf // scale1r.
  by apply: scalemx_sub; exact: row_sub.
rewrite (eqmx_rank eqD).
have /mxdirectP -> /= :=
  @mxdirect_delta C _ (fun k => sp ord0 k != 0) n id (fun _ _ _ _ => id).
under eq_bigr do rewrite mxrank_gen mxrank_delta.
by rewrite sum1_card.
Qed.

Section Rank.

Variable d : nat.

Implicit Types (L : 'M[C]_d) (G : lgraph d) (Gam : 'M[C]_(d * d)).

(** A layer denotes a rank-one operator (or zero). *)
Lemma rank_linterp L : (\rank (linterp L) <= (L != 0%R))%N.
Proof.
have [->|_] := eqVneq L 0; first by rewrite linterp0 mxrank0.
by apply: leq_trans (mxrankM_maxl _ _) _; exact: rank_leq_col.
Qed.

(** [rank ⟦G⟧ <= K(G)]. *)
Lemma rank_ginterp G : (\rank (ginterp G) <= lg_K G)%N.
Proof.
elim: G => [|L G IH]; first by rewrite ginterp_nil mxrank0.
rewrite ginterp_cons /lg_K /= -/(lg_K G).
by apply: leq_trans (mxrank_add _ _) _; rewrite leq_add // rank_linterp.
Qed.

(** The graph of Lemma 2 has one layer per non-zero eigenvalue. *)
Lemma spec_layer_eq0 Gam (k : 'I_(d * d)) :
  (spec_layer Gam k == 0) = (spectral_diag Gam ord0 k == 0).
Proof.
have vnz : ((row k (spectralmx Gam))^t*)^T != 0.
  apply/eqP => /(congr1 trmx); rewrite trmxK trmx0 => H0.
  have := row_unitary_norm1 k (spectral_unitarymx Gam).
  by rewrite H0 mulmx0 mxE => /eqP; rewrite eq_sym oner_eq0.
rewrite /spec_layer -(linear0 vec_mx) (can_eq vec_mxK) scaler_eq0 sqrtC_eq0.
by rewrite (negbTE vnz) orbF.
Qed.

Lemma lg_K_spec_graph Gam :
  lg_K (spec_graph Gam) = #|[pred k | spectral_diag Gam ord0 k != 0]|.
Proof.
rewrite /spec_graph lg_K_nonzero /lg_K count_map -sum1_count big_enum_cond /=.
rewrite -sum1_card; apply: eq_bigl => k.
by rewrite !inE /= spec_layer_eq0.
Qed.

Lemma rank_spectral Gam :
  Gam \is hermsymmx -> \rank Gam = \rank (diag_mx (spectral_diag Gam)).
Proof.
move=> Hherm; rewrite {1}(spectral_decomp Hherm).
rewrite mxrankMfree ?row_free_unit ?spectral_unit //.
have Hfull : row_full ((spectralmx Gam)^t*).
  by rewrite row_full_unit; exact/unitarymx_unit/trmxC_unitary/spectral_unitarymx.
exact: (eqmxMfull _ Hfull).1.
Qed.

(** [K(G) = rank Γ] for the layered graph of Lemma 2. *)
Theorem lg_K_rank Gam :
  Gam \is hermsymmx -> lg_K (spec_graph Gam) = \rank Gam.
Proof. by move=> /rank_spectral ->; rewrite rank_diag_mx lg_K_spec_graph. Qed.

(** Theorem 2 with its count: for every [Γ ∈ C(ρ, σ)] there is a layered
    graph [G] with [⟦G⟧ = Γ], [G : ρ ⤳ σ] and [K(G) = rank Γ <= d^2]. *)
Theorem graph_completeness_rank (rho sigma : 'M[C]_d) Gam :
  QCouplings rho sigma Gam ->
  exists G : lgraph d,
    [/\ ginterp G = Gam, transports G rho sigma,
        lg_K G = \rank Gam & (\rank Gam <= d * d)%N].
Proof.
case=> Hdens [HR HL]; have [Hherm _] := Hdens.
have [HG Hinterp Hnz HK] := layers_of_density Hdens.
exists (spec_graph Gam); split=> //; last exact: rank_leq_col.
- by split=> //; rewrite /margL /margR Hinterp.
- exact: lg_K_rank.
Qed.

(** The count is sharp: no layered graph of [Γ] has fewer than [rank Γ]
    layers. *)
Corollary lg_K_min G Gam : ginterp G = Gam -> (\rank Gam <= lg_K G)%N.
Proof. by move=> <-; exact: rank_ginterp. Qed.

End Rank.
