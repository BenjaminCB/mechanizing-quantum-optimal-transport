(** * Operations on layered graphs

    Section 6 of "Quantum Couplings as Graphs": Dirac graphs and the convex
    sum (Definition 7), the convex sum gives convex marginals (Lemma 3),
    splitting (Proposition 1) and the normal form of a layered graph as a
    convex combination of its own layers (Corollary 2).

    Probabilities are taken in [C], as everywhere else in this development
    (cf. [Cost.Tc_convex]): [0 <= p] in the order of [C] says that [p] is a
    nonnegative real. *)

From QOT Require Export LayeredGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Lemma sqrtC_normsq (p : C) : 0 <= p -> `|sqrtC p| ^+ 2 = p.
Proof. by move=> p_ge0; rewrite normCK conj_Creal ?sqrtC_real // -expr2 sqrtCK. Qed.

Section Operations.

Variable d : nat.

Implicit Types (L : 'M[C]_d) (G A B : lgraph d).

(** ** Building layered graphs up (Definition 7) *)

(** The Dirac graph [G^δ_p]: the single edge [e_p] at amplitude 1. *)
Definition dirac (i j : 'I_d) : lgraph d := atom (delta_mx i j).

(** Rescaling every layer of a graph by a common amplitude. *)
Definition gscale (c : C) G : lgraph d := [seq c *: L | L <- G].

(** The convex sum [G +_p G']: rescale every layer of [G] by [√p], every
    layer of [G'] by [√(1-p)], and put the layers side by side. *)
Definition csum (p : C) G G' : lgraph d :=
  gscale (sqrtC p) G ++ gscale (sqrtC (1 - p)) G'.

(** *** Scaling one layer, equation (28)

    Mass and interpretation are both quadratic in the amplitude, which is
    why the convex sum rescales by [√p] rather than by [p]. *)
Lemma lketZ (c : C) L : lket (c *: L) = c *: lket L.
Proof. by rewrite /lket !linearZ. Qed.

Lemma lmassZ (c : C) L : lmass (c *: L) = `|c| ^+ 2 * lmass L.
Proof.
rewrite /lmass mulr_sumr; apply: eq_bigr => i _.
rewrite mulr_sumr; apply: eq_bigr => j _.
by rewrite mxE normrM exprMn.
Qed.

Lemma linterpZ (c : C) L : linterp (c *: L) = `|c| ^+ 2 *: linterp L.
Proof.
by rewrite /linterp lketZ trmxC_scale -scalemxAl -scalemxAr scalerA normCK.
Qed.

Lemma gmass_scale (c : C) G : gmass (gscale c G) = `|c| ^+ 2 * gmass G.
Proof.
rewrite /gmass big_map mulr_sumr.
by apply: eq_bigr => L _; rewrite lmassZ.
Qed.

Lemma ginterp_scale (c : C) G : ginterp (gscale c G) = `|c| ^+ 2 *: ginterp G.
Proof.
rewrite /ginterp big_map scaler_sumr.
by apply: eq_bigr => L _; rewrite linterpZ.
Qed.

Lemma lmass_delta (i j : 'I_d) : lmass (delta_mx i j : 'M[C]_d) = 1.
Proof.
rewrite /lmass (bigD1 i) //= (bigD1 j) //= mxE !eqxx normr1 expr1n.
rewrite big1 ?addr0; last by move=> b nb; rewrite mxE eqxx (negbTE nb) normr0 expr0n.
rewrite big1 ?addr0 // => a na; rewrite big1 // => b _.
by rewrite mxE (negbTE na) normr0 expr0n.
Qed.

Lemma dirac_lgraph (i j : 'I_d) : is_lgraph (dirac i j).
Proof. by rewrite /is_lgraph gmass_atom lmass_delta. Qed.

(** *** Lemma 3 (The convex sum gives convex marginals) *)
Section ConvexSum.

Variables (p : C) (G G' : lgraph d).
Hypotheses (p_ge0 : 0 <= p) (p_le1 : p <= 1).

Let q_ge0 : 0 <= 1 - p. Proof. by rewrite subr_ge0. Qed.

Lemma gmass_csum : gmass (csum p G G') = p * gmass G + (1 - p) * gmass G'.
Proof. by rewrite gmass_cat !gmass_scale !sqrtC_normsq //. Qed.

Lemma csum_lgraph : is_lgraph G -> is_lgraph G' -> is_lgraph (csum p G G').
Proof.
rewrite /is_lgraph gmass_csum => -> ->.
by rewrite !mulr1 addrC subrK.
Qed.

Lemma ginterp_csum :
  ginterp (csum p G G') = p *: ginterp G + (1 - p) *: ginterp G'.
Proof. by rewrite ginterp_cat !ginterp_scale !sqrtC_normsq //. Qed.

Lemma margL_csum : margL (csum p G G') = p *: margL G + (1 - p) *: margL G'.
Proof. by rewrite /margL ginterp_csum ptraceRD !ptraceR_scale. Qed.

Lemma margR_csum : margR (csum p G G') = p *: margR G + (1 - p) *: margR G'.
Proof. by rewrite /margR ginterp_csum ptraceLD !ptraceL_scale. Qed.

Lemma lg_K_csum : (lg_K (csum p G G') <= lg_K G + lg_K G')%N.
Proof.
have Hsc (c : C) (H : lgraph d) : (lg_K (gscale c H) <= lg_K H)%N.
  rewrite /lg_K /gscale count_map; apply: sub_count => L /=.
  by apply: contraNneq => ->; rewrite scaler0.
by rewrite /lg_K /csum count_cat leq_add // Hsc.
Qed.

(** If [G : ρ ⤳ σ] and [G' : ρ' ⤳ σ'] then
    [G +_p G' : pρ + (1-p)ρ' ⤳ pσ + (1-p)σ']. *)
Lemma transports_csum (rho sigma rho' sigma' : 'M[C]_d) :
  transports G rho sigma -> transports G' rho' sigma' ->
  transports (csum p G G')
    (p *: rho + (1 - p) *: rho') (p *: sigma + (1 - p) *: sigma').
Proof.
case=> HG <- <- [HG' <- <-]; split; first exact: csum_lgraph.
- exact: margL_csum.
- exact: margR_csum.
Qed.

End ConvexSum.

(** ** Splitting (Section 6.3)

    [grestrict A] is the piece [G|_A] carried by a set [A] of layers: those
    layers rescaled back to total mass one, [{ λ / √m_A }]. *)
Definition grestrict A : lgraph d := gscale (sqrtC (gmass A))^-1 A.

Lemma normsq_sqrtCV (m : C) : 0 <= m -> `|(sqrtC m)^-1| ^+ 2 = m^-1.
Proof. by move=> m_ge0; rewrite normfV exprVn sqrtC_normsq. Qed.

Lemma gmass_gt0 A : all (fun L => L != 0) A -> A != [::] -> 0 < gmass A.
Proof.
case: A => // L A /= /andP[L_neq0 _] _.
rewrite gmass_cons; apply: ltr_wpDr; first exact: gmass_ge0.
by rewrite lt_def lmass_ge0 lmass_eq0 L_neq0.
Qed.

Lemma gmass_grestrict A : gmass A != 0 -> gmass (grestrict A) = 1.
Proof.
move=> mA_neq0.
by rewrite gmass_scale normsq_sqrtCV ?gmass_ge0 // mulVf.
Qed.

Lemma grestrict_lgraph A : gmass A != 0 -> is_lgraph (grestrict A).
Proof. exact: gmass_grestrict. Qed.

Lemma ginterp_grestrict A : ginterp (grestrict A) = (gmass A)^-1 *: ginterp A.
Proof. by rewrite ginterp_scale normsq_sqrtCV ?gmass_ge0. Qed.

Lemma ginterp_grestrictK A : gmass A != 0 ->
  gmass A *: ginterp (grestrict A) = ginterp A.
Proof. by move=> mA_neq0; rewrite ginterp_grestrict scalerA divff // scale1r. Qed.

Lemma size_grestrict A : size (grestrict A) = size A.
Proof. by rewrite size_map. Qed.

Lemma lg_K_grestrict A : gmass A != 0 -> lg_K (grestrict A) = lg_K A.
Proof.
move=> mA_neq0; rewrite /lg_K /grestrict /gscale count_map.
apply: eq_count => L /=; rewrite scaler_eq0 negb_or invr_eq0 sqrtC_eq0.
by rewrite mA_neq0.
Qed.

(** The convex sum puts the two pieces back, on the nose. *)
Lemma gscale_grestrictK A : gmass A != 0 ->
  gscale (sqrtC (gmass A)) (grestrict A) = A.
Proof.
move=> mA_neq0; rewrite /grestrict /gscale -map_comp -[RHS]map_id.
apply: eq_map => L /=.
by rewrite scalerA divff ?scale1r // sqrtC_eq0.
Qed.

Lemma csum_grestrict A B :
  gmass A != 0 -> gmass B != 0 -> is_lgraph (A ++ B) ->
  csum (gmass A) (grestrict A) (grestrict B) = A ++ B.
Proof.
move=> mA_neq0 mB_neq0; rewrite /is_lgraph gmass_cat => m1.
rewrite /csum; have -> : 1 - gmass A = gmass B by rewrite -m1 addrC addKr.
by rewrite !gscale_grestrictK.
Qed.

(** *** Proposition 1 (Splitting)

    Stated first for a graph already written as the layers [A] followed by
    the layers [B]; the version for an arbitrary set of layers selected by
    a predicate, [splitting_pred], follows since the order of the layers
    is immaterial. *)
Proposition splitting A B :
  is_lgraph (A ++ B) -> all (fun L => L != 0) (A ++ B) ->
  A != [::] -> B != [::] ->
  [/\ 0 < gmass A < 1, gmass B = 1 - gmass A,
      is_lgraph (grestrict A) /\ is_lgraph (grestrict B),
      csum (gmass A) (grestrict A) (grestrict B) = A ++ B &
      (lg_K (grestrict A) < lg_K (A ++ B))%N /\
      (lg_K (grestrict B) < lg_K (A ++ B))%N].
Proof.
move=> HG; rewrite all_cat => /andP[A_nz B_nz] A_ne B_ne.
have mA_gt0 := gmass_gt0 A_nz A_ne.
have mB_gt0 := gmass_gt0 B_nz B_ne.
have mA_neq0 : gmass A != 0 by rewrite gt_eqF.
have mB_neq0 : gmass B != 0 by rewrite gt_eqF.
have mB : gmass B = 1 - gmass A.
  by move: HG; rewrite /is_lgraph gmass_cat => <-; rewrite addrC addKr.
split=> //.
- by rewrite mA_gt0 /= -subr_gt0 -mB.
- by split; exact: grestrict_lgraph.
- exact: csum_grestrict.
- rewrite !lg_K_grestrict // /lg_K count_cat.
  move: A_nz B_nz; rewrite !all_count => /eqP -> /eqP ->.
  split; first by rewrite -{1}[size A]addn0 ltn_add2l lt0n size_eq0.
  by rewrite -{1}[size B]add0n ltn_add2r lt0n size_eq0.
Qed.

(** Equation (29): interpretation and marginals of the two pieces. *)
Lemma ginterp_split A B :
  gmass A != 0 -> gmass B != 0 ->
  ginterp (A ++ B) =
  gmass A *: ginterp (grestrict A) + gmass B *: ginterp (grestrict B).
Proof. by move=> mA mB; rewrite ginterp_cat !ginterp_grestrictK. Qed.

Lemma margL_split A B :
  gmass A != 0 -> gmass B != 0 ->
  margL (A ++ B) = gmass A *: margL (grestrict A) + gmass B *: margL (grestrict B).
Proof. by move=> mA mB; rewrite /margL ginterp_split // ptraceRD !ptraceR_scale. Qed.

Lemma margR_split A B :
  gmass A != 0 -> gmass B != 0 ->
  margR (A ++ B) = gmass A *: margR (grestrict A) + gmass B *: margR (grestrict B).
Proof. by move=> mA mB; rewrite /margR ginterp_split // ptraceLD !ptraceL_scale. Qed.

(** Splitting along an arbitrary nonempty proper set of layers, picked out
    by a predicate [P]: [A] is the layers satisfying [P] and [B = K \ A]
    the others. The convex sum recovers [G] up to the order of the
    layers, hence with the same interpretation and marginals. *)
Proposition splitting_pred (P : pred 'M[C]_d) G :
  let A := [seq L <- G | P L] in
  let B := [seq L <- G | ~~ P L] in
  is_lgraph G -> all (fun L => L != 0) G -> has P G -> ~~ all P G ->
  [/\ 0 < gmass A < 1, gmass B = 1 - gmass A,
      is_lgraph (grestrict A) /\ is_lgraph (grestrict B),
      perm_eq (csum (gmass A) (grestrict A) (grestrict B)) G &
      (lg_K (grestrict A) < lg_K G)%N /\ (lg_K (grestrict B) < lg_K G)%N].
Proof.
move=> A B HG G_nz hasP nallP.
have permG : perm_eq (A ++ B) G by rewrite perm_filterC.
have HAB : is_lgraph (A ++ B) by rewrite /is_lgraph (gmass_perm permG).
have AB_nz : all (fun L => L != 0) (A ++ B) by rewrite (perm_all _ permG).
have A_ne : A != [::] by rewrite -has_filter.
have B_ne : B != [::] by rewrite -has_filter has_predC.
have [Hm HmB Hlg Hcsum [HKA HKB]] := splitting HAB AB_nz A_ne B_ne.
have HK : lg_K (A ++ B) = lg_K G by rewrite /lg_K; apply/permP.
by split=> //; rewrite -?HK // Hcsum.
Qed.

(** In particular every layered graph with at least two layers peels off
    one layer: [G = G_φ̂ +_m G|_rest], with [G_φ̂] an atom. *)
Corollary peel L B :
  is_lgraph (L :: B) -> all (fun L => L != 0) (L :: B) -> B != [::] ->
  csum (lmass L) (grestrict (atom L)) (grestrict B) = L :: B.
Proof.
move=> HG G_nz B_ne.
have [] := @splitting (atom L) B HG G_nz isT B_ne.
by rewrite gmass_atom.
Qed.

(** ** Corollary 2 (Every layered graph is a convex combination of its own
    layers)

    [normalize L] is the unit vector [φ̂ = φ / ||φ||] of a layer, and
    [atom (normalize L)] the atom [G_φ̂]. The notes iterate [peel]; since
    [m_k ⟦G_φ̂_k⟧ = ⟦λ^(k)⟧] holds layer by layer (also for a zero layer,
    where both sides vanish), the three identities are checked termwise
    here. *)
Definition normalize L : 'M[C]_d := (sqrtC (lmass L))^-1 *: L.

Lemma grestrict_atom L : grestrict (atom L) = atom (normalize L).
Proof. by rewrite /grestrict /gscale /= gmass_atom. Qed.

Lemma lmass_normalize L : L != 0 -> lmass (normalize L) = 1.
Proof.
move=> L_neq0.
by rewrite lmassZ normsq_sqrtCV ?lmass_ge0 // mulVf // lmass_eq0.
Qed.

Lemma normalize_lgraph L : L != 0 -> is_lgraph (atom (normalize L)).
Proof. by move=> L_neq0; rewrite /is_lgraph gmass_atom lmass_normalize. Qed.

Lemma linterp_normalizeK L : lmass L *: linterp (normalize L) = linterp L.
Proof.
have [->|L_neq0] := eqVneq L 0; first by rewrite lmass0 scale0r linterp0.
rewrite linterpZ normsq_sqrtCV ?lmass_ge0 // scalerA divff ?scale1r //.
by rewrite lmass_eq0.
Qed.

Corollary ginterp_atoms G :
  ginterp G = \sum_(L <- G) lmass L *: ginterp (atom (normalize L)).
Proof.
by apply: eq_bigr => L _; rewrite ginterp_atom linterp_normalizeK.
Qed.

Corollary margL_atoms G :
  margL G = \sum_(L <- G) lmass L *: margL (atom (normalize L)).
Proof.
rewrite /margL {1}ginterp_atoms (big_morph _ (@ptraceRD d) (@ptraceR0 d)).
by apply: eq_bigr => L _; rewrite ptraceR_scale.
Qed.

Corollary margR_atoms G :
  margR G = \sum_(L <- G) lmass L *: margR (atom (normalize L)).
Proof.
rewrite /margR {1}ginterp_atoms (big_morph _ (@ptraceLD d) (@ptraceL0 d)).
by apply: eq_bigr => L _; rewrite ptraceL_scale.
Qed.

End Operations.
