module
public import TFIMCKG.OrderedAnnulusAmbientContact
public import TFIMCKG.OrderedAnnulusPhysicalAttachment

/-! The long-contact attachment estimate survives passing to the
single ambient graph with arbitrarily many extra variables.
Actual embedded supports preserve same-color disjointness. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulusAmbientAttachments_failure_le {N H cx cy j M w d R D : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j)
    (hR : 2*R < 2*j) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (A : (OrderedAnnulusRectEdge N H M → Bool) → Prop)
    (I : Finset (Fin (2*(4*j)))) (S : Fin (2*(4*j)) → Finset (OrderedSquareMeshEdge j M))
    (B : Fin (2*(4*j)) → (OrderedAnnulusRectEdge N H M → Bool) → Prop)
    (len : Fin (2*(4*j)) → ℕ)
    (hLen : ∀ i, len i+w+d ≤ R)
    (hBound : ∀ i ∈ I, len i ≤ D)
    (hFoot : ∀ i, S i ⊆ orderedAnnulusFootprintEdges j M w i.val (len i) d)
    (b₀ ζ : ℝ) (hb₀ : 0 ≤ b₀) (hζ : 0 ≤ ζ)
    (v : Fin (2*(4*j)) → ℝ) (hv₀ : ∀ i ∈ I, 0 ≤ v i) :
    let C := fun i => (S i).map (orderedAnnulusAmbientBonds M fit)
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc N H)
    let t := graphFKDst (M:=M) (@orderedRectBondDst N H)
    let k := graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g
    (∀ i ∈ I, ∀ e ∈ C i, orderedFKDoesNotRead A e) →
    (∀ i ∈ I, orderedFKEventSupport (C i) (B i)) →
    (∀ i ∈ I, (b₀*Real.exp (-ζ*(D:ℝ)))*v i ≤ 1) →
    (∀ i ∈ I, orderedFKUniformTrial s t k (C i) (B i) (b₀*v i*Real.exp (-ζ*(len i:ℝ)))) →
    orderedFKEventMass s t k (fun ω => A ω ∧ ∀ i ∈ I, ¬B i ω) ≤
    Real.exp (-(b₀*Real.exp (-ζ*(D:ℝ)))*((∑ i ∈ I,v i)/((2*(2*(2*R)+1):ℕ):ℝ))) *
      orderedFKEventMass s t k A := by
  dsimp only
  intro hA hS hP hTrial
  let e := orderedAnnulusAmbientBonds M fit
  let C := fun i => (S i).map e
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc N H)
  let t := graphFKDst (M:=M) (@orderedRectBondDst N H)
  let k := graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g
  let κ := b₀*Real.exp (-ζ*(D:ℝ))
  have hKall := graphFKCoupling_nonneg (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M
    (fun _ => K) g hg (fun _ => hK)
  have hOverlap (i q : Fin (2*(4*j))) (hiq : i.val<q.val)
      (hh : ∃ f,f ∈ C i ∧ f ∈ C q) :
      q.val-i.val ≤ 2*(2*R) ∨ 2*(4*j)-(q.val-i.val) ≤ 2*(2*R) := by
    obtain ⟨f,hf,hf'⟩ := hh
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hf
    obtain ⟨b,hb,he'⟩ := Finset.mem_map.mp hf'
    have hab := e.injective (he.trans he'.symm)
    have hfS : a ∈ S q := hab.symm ▸ hb
    have hk := q.isLt
    have h := orderedAnnulusFootprint_overlap_distance hiq (by omega) hR
      (hLen i) (hLen q) ⟨a,hFoot i ha,hFoot q hfS⟩
    omega
  apply orderedAnnulusAttachments_failure_le s t k hKall (by omega : 2*(2*R)<4*j)
    A I C B hOverlap κ (mul_nonneg hb₀ (Real.exp_pos _).le) v hA hS hP
  intro i hi
  apply orderedFKUniformTrial_lower_rate _ _ _ hKall _ _ _ (hTrial i hi)
  have hL : (len i:ℝ) ≤ (D:ℝ) := by exact_mod_cast hBound i hi
  have hExp : Real.exp (-ζ*(D:ℝ)) ≤ Real.exp (-ζ*(len i:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr hζ))
  unfold κ
  rw [mul_comm _ (v i),← mul_assoc]
  rw [mul_comm (v i) b₀]
  exact mul_le_mul_of_nonneg_left hExp (mul_nonneg hb₀ (hv₀ i hi))

end TFIMCKG
