module
public import TFIMCKG.FieldCutShortSlabParameters
public import TFIMCKG.OrderedPeierlsSelection
public import TFIMCKG.SpinCutGeometry
public import TFIMCKG.CriticalQuantumShell
public import TFIMCKG.OrderedFKDisjointTrials
/-! A Peierls all-closed estimate in the original FK law. Spatial coarse
events are not independent; extract separated supports and use finite energy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem fieldSlabCoarseCells_disjoint {V E H : Type*} (M m : ℕ) (s d : E → V) {e f : E}
    (hef : e≠f) (hss : s e≠s f) (hsd : s e≠d f) (hds : d e≠s f) (hdd : d e≠d f) :
    Disjoint (fieldSlabCoarseCells (H:=H) M m s d e) (fieldSlabCoarseCells M m s d f) := by
  have a := fieldSlabRod_disjoint (E:=E) (H:=H) M m hss
  have b := fieldSlabRod_disjoint (E:=E) (H:=H) M m hds
  have c := fieldSlabRod_disjoint (E:=E) (H:=H) M m hsd
  have d₀ := fieldSlabRod_disjoint (E:=E) (H:=H) M m hdd
  have e₁ := (fieldSlabRodBridge_disjoint (H:=H) M m (s f) e).symm
  have e₂ := (fieldSlabRodBridge_disjoint (H:=H) M m (d f) e).symm
  have e₃ := fieldSlabRodBridge_disjoint (H:=H) M m (s e) f
  have e₄ := fieldSlabRodBridge_disjoint (H:=H) M m (d e) f
  have e₅ := fieldSlabBridge_disjoint (V:=V) (H:=H) M m hef
  simp only [fieldSlabCoarseCells, Finset.disjoint_union_left,Finset.disjoint_union_right]
  tauto

theorem orderedFKEventMass_true_partition {G A : Type*} [Fintype G] [Fintype A]
    (s d : A → G) (W : A → ℝ) :
    orderedFKEventMass s d W (fun _=>True) = fkFreePartition s d W := by
  simp [orderedFKEventMass,fkFreePartition]

theorem orderedFK_all_closed_conflicts {G A E : Type*} [Fintype G] [Fintype A]
    (s d : A → G) (W : A → ℝ) (hW : ∀ e, 0≤W e)
    (C : E → Finset A) (B : E → (A → Bool) → Prop) (N : E → Finset E) (H : ℕ)
    (hself : ∀ e, e∈N e) (hsym : ∀ e f, e∈N f ↔ f∈N e) (hN : ∀ e, (N e).card≤H)
    (hD : ∀ e f, e≠f → f∉N e → Disjoint (C e) (C f))
    (hS : ∀ e, orderedFKEventSupport (C e) (B e))
    (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1)
    (hT : ∀ e, orderedFKUniformTrial s d W (C e) (B e) (1-q^H)) (F : Finset E) :
    orderedFKEventMass s d W (fun w=> ∀ e ∈ F, ¬B e w) ≤ q^F.card * fkFreePartition s d W := by
  obtain ⟨T,hTF,hTT,hcard⟩ := orderedGreedy_conflict_free N H hself hsym hN F
  have hh : 1-q^H≤1 := sub_le_self _ (pow_nonneg hq0 _)
  have hx := orderedFKDisjointTrials_none_le s d W (fun _=>True) T C B (fun _=>1-q^H)
    (fun _ _ _ _ _ _=>Iff.rfl)
    (fun e he f hf hfne => hD e f hfne (hTT e he f hf hfne))
    (fun e _=>hS e) (fun _ _=>hh) (fun e _=>hT e)
  simp only [true_and,sub_sub_cancel,Finset.prod_const,orderedFKEventMass_true_partition] at hx
  calc
    _ ≤ orderedFKEventMass s d W (fun w=>∀ e∈T, ¬B e w) :=
      orderedFKEventMass_mono s d W hW (fun w h e he=>h e (hTF he))
    _ ≤ (q^H)^T.card * fkFreePartition s d W := hx
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [←pow_mul]; exact pow_le_pow_of_le_one hq0 hq1 hcard)
      (fkFreePartition_pos s d W hW).le


def fieldSlabBondConflicts {L : ℕ} (e : SpinSpatialBond L .free) :
    Finset (SpinSpatialBond L .free) :=
  Finset.univ.filter (fun f=> (e.1 ∩ f.1).Nonempty)

theorem fieldSlabBondConflicts_card {L : ℕ} (e : SpinSpatialBond L .free) :
    (fieldSlabBondConflicts e).card ≤ 8 := by
  let s := spinSpatialSrc e
  let d := spinSpatialDst e
  let D (x : Site L) := (bonds L .free).filter (fun f=>x∈f)
  let F : SpinSpatialBond L .free ↪ Finset (Site L) := ⟨Subtype.val,Subtype.val_injective⟩
  have hS : (fieldSlabBondConflicts e).map F ⊆ D s ∪ D d := by
    intro f hf
    obtain ⟨f,hf₀,rfl⟩ := Finset.mem_map.mp hf
    unfold fieldSlabBondConflicts at hf₀
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hf₀).2
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_inter.mp hz
    rw [fkSpatialEdgePair_unordered] at hz₁
    rcases Finset.mem_insert.mp hz₁ with h | h
    · subst z
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨f.2,hz₂⟩)
    · have h := Finset.mem_singleton.mp h
      subst z
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨f.2,hz₂⟩)
  rw [← Finset.card_map F]
  exact (Finset.card_le_card hS).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_tfim_bonds_at_site_le_four .free s) (card_tfim_bonds_at_site_le_four .free d)))

theorem fieldSlabPeierls_all_closed (L M m : ℕ) (K g v q : ℝ) (hm : m≤M+1)
    (hK : 0≤K) (hg : 0<g) (hv : 0≤v) (hq0 : 0≤q) (hq1 : q≤1)
    (hRate : let δ := (m:ℝ)/((M:ℝ)+1)
      1-q^8≤(1-Real.exp (-(K*δ)))*(Real.exp (-2*g*δ)*Real.exp (-2*g*δ)))
    (F : Finset (SpinSpatialBond L .free)) :
    let s := spinSpatialSrc (L:=L) (b:=.free)
    let d := spinSpatialDst (L:=L) (b:=.free)
    let src := ghostTrotterSrc (n:=M) s (id : Site L → Site L)
    let dst := ghostTrotterDst (H:=Site L) (n:=M) d
    let W := ghostTrotterStrength M (V:=Site L) (fun _ : SpinSpatialBond L .free=>K) g (fun _ : Site L=>v)
    orderedFKEventMass src dst W (fun w=> ∀ e ∈ F, ¬fieldSlabCoarseGood m s d e w) ≤
      q^F.card * fkFreePartition src dst W := by
  intro s d src dst W
  have hW : ∀ e, 0≤ W e := fieldSlabGhostCoupling_nonneg M _ _ g hg (fun _=>hK) (fun _=>hv)
  refine orderedFK_all_closed_conflicts src dst W hW
    (fieldSlabCoarseCells M m s d) (fieldSlabCoarseGood m s d) fieldSlabBondConflicts 8
    ?_ ?_ fieldSlabBondConflicts_card ?_ (fieldSlabCoarse_support M m s d) q hq0 hq1 ?_ F
  · intro e
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,s e, Finset.mem_inter.mpr ⟨?_,?_⟩⟩ <;>
      rw [fkSpatialEdgePair_unordered] <;> exact Finset.mem_insert_self _ _
  · intro e f
    simp only [fieldSlabBondConflicts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.inter_comm]
  · intro e f hne hN
    have noCommon (x : Site L) (he : x∈e.1) (hf : x∈f.1) : False :=
      hN (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨he,hf⟩⟩)
    have ends (e : SpinSpatialBond L .free) : s e ∈ e.1 ∧ d e ∈ e.1 := by
      rw [fkSpatialEdgePair_unordered]
      exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact fieldSlabCoarseCells_disjoint M m s d hne
      (fun h=>noCommon _ (ends e).1 (h ▸ (ends f).1))
      (fun h=>noCommon _ (ends e).1 (h ▸ (ends f).2))
      (fun h=>noCommon _ (ends e).2 (h ▸ (ends f).1))
      (fun h=>noCommon _ (ends e).2 (h ▸ (ends f).2))
  · intro e A hA
    have hne : s e≠d e := (fkSpatialEdge_ends e).choose_spec.choose_spec.1
    have hT := fieldSlabCoarse_trial M m hm s d id (fun _=>K) (fun _=>v) g hg
      (fun _=>hK) (fun _=>hv) e hne A hA
    exact (mul_le_mul_of_nonneg_right hRate (orderedFKEventMass_nonneg src dst W hW A)).trans hT

end TFIMCKG
