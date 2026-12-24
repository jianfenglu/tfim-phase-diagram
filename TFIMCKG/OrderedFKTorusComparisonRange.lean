module
public import TFIMCKG.OrderedFKTorusComparisonChart
public import TFIMCKG.OrderedFKUnorderedChartPaths

/-! The translated square is induced: exactly the mesh edges whose
two endpoints are inside the square appear in the registered chart. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedTorusCompareEdge_range {r L : ℕ} [NeZero L] (h : 2*r+3≤L)
    (M : ℕ) (o : Site L) (p : FKTrotterEdge L M .periodic) :
    p∈Set.range (orderedTorusCompareEdge h M o) ↔
      fkTrotterSrc p∈Set.range (orderedTorusCompareVertex h M o) ∧
      fkTrotterDst p∈Set.range (orderedTorusCompareVertex h M o) := by
  let v := simonTorusInnerVertex h M
  let e := simonTorusInnerEdge h M
  let φ := Equiv.prodCongr (criticalSiteTranslate o) (Equiv.refl (Fin (M+1)))
  let ψ := Equiv.sumCongr
    (Equiv.prodCongr (criticalBondTranslate o) (Equiv.refl (Fin (M+1)))) φ
  let v' := orderedTorusCompareVertex h M o
  let e' := orderedTorusCompareEdge h M o
  constructor
  · rintro ⟨z,rfl⟩
    rcases orderedTorusCompare_incidence h M o z with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨⟨_,hs⟩,⟨_,hd⟩⟩
    · exact ⟨⟨_,hd⟩,⟨_,hs⟩⟩
  · intro hP
    obtain ⟨p₀,rfl⟩ := ψ.surjective p
    have hₒ : (φ (fkTrotterSrc p₀)=fkTrotterSrc (ψ p₀)∧φ (fkTrotterDst p₀)=fkTrotterDst (ψ p₀))∨
      (φ (fkTrotterSrc p₀)=fkTrotterDst (ψ p₀)∧φ (fkTrotterDst p₀)=fkTrotterSrc (ψ p₀)) := by
      rcases p₀ with ⟨b,t⟩|⟨x,t⟩
      · rcases criticalBondTranslate_incidence o b with ⟨hs,hd⟩|⟨hs,hd⟩
        · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
        · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hP
    have hx' : v' x=φ (v x) := rfl
    have hy' : v' y=φ (v y) := rfl
    have hLocal : fkTrotterSrc p₀∈Set.range v∧fkTrotterDst p₀∈Set.range v := by
      rcases hₒ with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact ⟨⟨x,φ.injective (hx'.symm.trans (hx.trans hs.symm))⟩,
          ⟨y,φ.injective (hy'.symm.trans (hy.trans hd.symm))⟩⟩
      · exact ⟨⟨y,φ.injective (hy'.symm.trans (hy.trans hs.symm))⟩,
          ⟨x,φ.injective (hx'.symm.trans (hx.trans hd.symm))⟩⟩
    obtain ⟨z,hz⟩ := (simonTorusInnerEdge_range h M p₀).mpr hLocal
    exact ⟨z,congrArg ψ hz⟩

theorem orderedTorusCompare_intrinsic_local {r L : ℕ} [NeZero L] (h : 2*r+3≤L)
    (M : ℕ) (o : Site L) (w : FKTrotterEdge L M .periodic→Bool)
    (x y : FKTrotterVertex (2*r+1) M) :
    let e := orderedTorusCompareEdge h M o
    let v := orderedTorusCompareVertex h M o
    fkIntrinsicConnected fkTrotterSrc fkTrotterDst (w∘e) x y ↔
      fkIntrinsicConnected fkTrotterSrc fkTrotterDst
        (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈Set.range v) w) (v x) (v y) := by
  intro e v
  apply orderedIntrinsicConnected_embedding_unordered v e fkTrotterSrc fkTrotterDst
    fkTrotterSrc fkTrotterDst _ _ (orderedTorusCompare_incidence h M o) _ _ x y
  · intro z
    have hFit := (orderedTorusCompareEdge_range h M o (e z)).mp ⟨z,rfl⟩
    change fkTrotterSrc (e z)∈Set.range v ∧ fkTrotterDst (e z)∈Set.range v at hFit
    simp [orderedAnnulusRegionMask,Function.comp_def]
    exact fun _=>by simpa using hFit
  · intro z hz _
    have hf : fkTrotterSrc z∈Set.range v ∧ fkTrotterDst z∈Set.range v := by
      simp [orderedAnnulusRegionMask] at hz
      simpa using hz.2
    exact (orderedTorusCompareEdge_range h M o z).mpr hf

end TFIMCKG
