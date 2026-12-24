module
public import TFIMCKG.OrderedDyadicPhysicalArms
public import TFIMCKG.OrderedFKFaceFiniteExterior
public import TFIMCKG.OrderedAnnulusOuterFaceBound

/-! Actual outgoing rectangle in Section 3.6. A bottom window of
length floor(s/8) starts at the center x, and its north row is
spatial distance at least 2s. The rectangle itself needs a collar
of radius 2 A s, not the shorter target B_(2s). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology Interval

abbrev orderedDyadicFaceDepth (A s : ℕ) : ℕ := 2*A*s
abbrev orderedDyadicFaceWidth (A s : ℕ) : ℕ := 2*orderedDyadicFaceDepth A s

def orderedDyadicFaceSource (A s : ℕ) :
    OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s) → Prop :=
  (· ∈ orderedRectBottomSources (orderedRectFaceInterval (orderedDyadicFaceDepth A s) (s/8)))

def orderedDyadicFaceTarget (A s : ℕ) :
    OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s) → Prop :=
  (· ∈ orderedRectRowBand (2*s) 0 (orderedDyadicFaceWidth A s+1))

theorem orderedDyadicFaceSource_coord (A s : ℕ) (x)
    (hx : orderedDyadicFaceSource A s x) :
    x.2.val=0 ∧ orderedDyadicFaceDepth A s≤x.1.val ∧ x.1.val<orderedDyadicFaceDepth A s+s/8 := by
  unfold orderedDyadicFaceSource orderedRectBottomSources at hx
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
  rw [← he]
  exact ⟨rfl,(Finset.mem_filter.mp hi).2⟩

theorem orderedDyadic_outgoingFace_chart (A B s M : ℕ) (hFit : orderedDyadicFaceDepth A s≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) :
    let N := orderedDyadicFaceWidth A s
    let H := orderedDyadicFaceDepth A s
    let hx : (B-H)+N≤2*B := by
      have hN : N=2*H := rfl
      have hH : H≤B := hFit
      omega
    let hy : B+H≤2*B := by omega
    let e := orderedRectTranslateMeshBonds M hx hy
    let Src := graphFKSrc (@orderedRectBondSrc (2*B) (2*B))
    let Dst := graphFKDst (@orderedRectBondDst (2*B) (2*B))
    let R := fun z : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusSiteRadius (B,B) z.1
    orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst (orderedDyadicFaceSource A s)
      (orderedDyadicFaceTarget A s) (w∘e) →
    orderedFKRadialLongFace Src Dst R w s := by
  intro N H hx hy e Src Dst R hFace
  rw [orderedMeshFaceArmAsCross_iff_seam] at hFace
  obtain ⟨x,hxS,_,y,hyT,hXY⟩ := hFace
  let v := orderedRectTranslateMeshSites M hx hy
  have hS := orderedDyadicFaceSource_coord A s x hxS
  have hT : y.1.2.val=2*s := (Finset.mem_filter.mp hyT).2.1
  have hxR : R (v (x,0))≤s/4 := by
    unfold R v orderedRectTranslateMeshSites orderedRectTranslateSites orderedAnnulusSiteRadius
    change max (max ((B-H+x.1.val)-B) (B-(B-H+x.1.val)))
      (max ((B+x.2.val)-B) (B-(B+x.2.val)))≤s/4
    change x.2.val=0 ∧ H≤x.1.val ∧ x.1.val<H+s/8 at hS
    omega
  have hyR : 2*s≤R (v y) := by
    unfold R v orderedRectTranslateMeshSites orderedRectTranslateSites orderedAnnulusSiteRadius
    exact (show 2*s≤B+y.1.2.val-B by omega).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨v (x,0),v y,hxR,hyR,orderedIntrinsicConnected_map_forward v e
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) Src Dst
    (w∘e) w (orderedRectTranslateMesh_incidence M hx hy)
    (fun _ he => he) hXY⟩

theorem orderedDyadic_outgoingFace_eventually_free
    (r : ℕ) (K g u m : ℝ) (hu : 0≤u) (huK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k∈Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t)≤(2*m^2*(K-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧ ∀ s≥16,
      ∀ᶠ M : ℕ in atTop,
        orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst
          (fun _ => K) g (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) M ≤
          C * Real.exp (-c*(s:ℝ)) := by
  obtain ⟨A,c,C,hA,hc,hF⟩ := orderedFKRectFreeFace_exponential r K g u m hu huK hg hm hmag hI
  let C' := max 1 C+1
  have hC' : 0<C' := by unfold C'; linarith only [le_max_left (1:ℝ) C]
  refine ⟨A,c/16,C',hA,by positivity,hC',?_⟩
  intro s hs
  let N := orderedDyadicFaceWidth A s
  let H := orderedDyadicFaceDepth A s
  let I : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H) := ⊤
  letI : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H) := I
  let S : MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) := S
  have hAT : A*(2*s)=H := by unfold H; ring
  have hNH : H+H=N := by unfold N H; ring
  have hOut := hF N H (2*s) (s/8) H I S (by omega) (by omega)
    hAT.le (by omega) hAT.le
  have hA8 : (s:ℝ)≤16*((s/8:ℕ):ℝ) := by exact_mod_cast (show s≤16*(s/8) by omega)
  have hExp : Real.exp (-c*((s/8:ℕ):ℝ))≤Real.exp (-(c/16)*(s:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hA8 hc.le]
  have hC : C < C' := by unfold C'; linarith only [le_max_right (1:ℝ) C]
  have hStrict : orderedCircleFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _=>K)
      (fun _=>hu.trans huK.le) g hg.le (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) <
        C' * Real.exp (-(c/16)*(s:ℝ)) :=
    hOut.trans_lt ((mul_lt_mul_of_pos_right hC (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left hExp hC'.le))
  exact ((tendsto_order.mp (orderedMeshFaceArmFailure_tendsto orderedRectBondSrc orderedRectBondDst
    (fun _=>K) (fun _=>hu.trans huK.le) g hg
    (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s))).2 _ hStrict).mono (fun _ h=>h.le)

end TFIMCKG
