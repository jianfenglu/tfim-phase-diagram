module
public import TFIMCKG.OrderedFKUnorderedChartPaths
public import TFIMCKG.OrderedDyadicPhysicalArms

/-! Exact short-arm and annular uniqueness tests in a registered
comparison square. Both the radial prefix and the full local
connection use the same ambient bond configuration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V W E F : Type*} [Fintype V] [Fintype E]

structure OrderedFKRadialChart (V W E F : Type*) (s d : E→V) (S D : F→W) where
  vertex : V↪W
  edge : E↪F
  localRadius : V→ℕ
  globalRadius : W→ℕ
  radius_eq : ∀ x,globalRadius (vertex x)=localRadius x
  incidence : OrderedFKSameUndirected (vertex∘s) (vertex∘d) (S∘edge) (D∘edge)
  induced : ∀ e, S e∈Set.range vertex → D e∈Set.range vertex → e∈Set.range edge

theorem orderedFKChart_radialArm_iff (s d : E→V) (S D : F→W)
    (C : OrderedFKRadialChart V W E F s d S D) (w : F→Bool)
    (j : ℕ) (hFit : ∀ z,C.globalRadius z≤j→z∈Set.range C.vertex) (x : V) :
    orderedFKRadialArm s d C.localRadius (w∘C.edge) x j ↔
      orderedFKRadialArm S D C.globalRadius w (C.vertex x) j := by
  have hI (u v : V) := orderedIntrinsicConnected_masked_chart C.vertex C.edge s d S D w
    (fun z=>C.localRadius z≤j) (fun z=>C.globalRadius z≤j) C.incidence
    (fun z=>by rw [C.radius_eq])
    (fun e hs hd=>C.induced e (hFit _ hs) (hFit _ hd)) u v
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact ⟨C.vertex y,(C.radius_eq y).trans hy,(hI x y).mp hxy⟩
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨y,rfl⟩ := hFit y hy.le
    rw [C.radius_eq] at hy
    exact ⟨y,hy,(hI x y).mpr hxy⟩

theorem orderedFKChart_radialTwoArmFailure_iff (s d : E→V) (S D : F→W)
    (C : OrderedFKRadialChart V W E F s d S D) (w : F→Bool)
    (j : ℕ) (hFit : ∀ z,C.globalRadius z≤j→z∈Set.range C.vertex)
    (hConn : ∀ x y,fkIntrinsicConnected s d (w∘C.edge) x y ↔
      fkIntrinsicConnected S D (orderedAnnulusRegionMask S D (·∈Set.range C.vertex) w)
        (C.vertex x) (C.vertex y)) :
    orderedFKRadialTwoArmFailure s d C.localRadius (w∘C.edge) j ↔
      orderedFKRadialTwoArmFailure S D C.globalRadius
        (orderedAnnulusRegionMask S D (·∈Set.range C.vertex) w) j := by
  let a := orderedAnnulusRegionMask S D (·∈Set.range C.vertex) w
  have hA : a ∘ C.edge=w ∘ C.edge := by
    funext e
    have he : S (C.edge e)∈Set.range C.vertex ∧ D (C.edge e)∈Set.range C.vertex := by
      rcases C.incidence e with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact ⟨⟨s e,hs⟩,⟨d e,hd⟩⟩
      · exact ⟨⟨d e,hd⟩,⟨s e,hs⟩⟩
    simp [a,Function.comp_def,orderedAnnulusRegionMask]
    exact fun _=>by simpa using he
  have hRad (x : V) := orderedFKChart_radialArm_iff s d S D C a j hFit x
  simp_rw [hA] at hRad
  constructor
  · rintro ⟨x,y,hx,hy,ha,hb,hn⟩
    refine ⟨C.vertex x,C.vertex y,by simpa only [C.radius_eq] using hx,
      by simpa only [C.radius_eq] using hy,(hRad x).mp ha,(hRad y).mp hb,?_⟩
    exact fun h=>hn ((hConn x y).mpr h)
  · rintro ⟨x,y,hx,hy,ha,hb,hn⟩
    obtain ⟨x,rfl⟩ := hFit x (hx.trans (Nat.div_le_self _ _))
    obtain ⟨y,rfl⟩ := hFit y (hy.trans (Nat.div_le_self _ _))
    rw [C.radius_eq] at hx hy
    exact ⟨x,y,hx,hy,(hRad x).mpr ha,(hRad y).mpr hb,fun h=>hn ((hConn x y).mp h)⟩

end TFIMCKG
