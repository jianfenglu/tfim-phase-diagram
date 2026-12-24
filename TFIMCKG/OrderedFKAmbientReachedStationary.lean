module
public import TFIMCKG.OrderedFKAmbientFreeStationary
public import TFIMCKG.OrderedFKAmbientRationalRod

/-! Translation of actual intrinsic reached and unbounded events.
Path covariance follows by transporting each finite spatial witness
into a genuine displaced fitting square, never by translating a
finite wall law as if it were invariant. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology

private theorem orderedIntrinsicConnected_shift_map {V W E F : Type}
    (ev : V→W) (ee : E→F) (s d : E→V) (s' d' : F→W)
    (a : E→Bool) (b : F→Bool)
    (hInc : ∀ e,(ev (s e)=s' (ee e) ∧ ev (d e)=d' (ee e)) ∨
      (ev (s e)=d' (ee e) ∧ ev (d e)=s' (ee e)))
    (hOpen : ∀ e,a e=true → b (ee e)=true)
    {x y : V} (h : fkIntrinsicConnected s d a x y) :
    fkIntrinsicConnected s' d' b (ev x) (ev y) := by
  induction h with
  | refl x => exact Relation.EqvGen.refl _
  | rel x y h =>
    obtain ⟨e,ho,rfl,rfl⟩ := h
    rcases hInc e with he|he
    · exact Relation.EqvGen.rel _ _ ⟨ee e,hOpen e ho,he.1.symm,he.2.symm⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨ee e,hOpen e ho,he.2.symm,he.1.symm⟩)
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem orderedFKAmbientDyadicGraphConnected_shift_embedding {r R dx dy : ℕ}
    (fit : OrderedDisplacedSquareFit r R dx dy) (c : ℤ×ℤ)
    (hc : orderedDisplacedSquareCenter r R dx dy=c)
    (C : OrderedFKAmbientDyadicCode) (n : ℕ) (x y : Site (2*r+1)) (t u : ℝ) :
    let M := orderedFKDyadicMeshSize n
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag r) (orderedFKAmbientCodeShift c C)) n)
      (x,halfOpenCircleCell M t) (y,halfOpenCircleCell M u) →
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
      (orderedFKCenteredSiteEmbedding fit x,halfOpenCircleCell M t)
      (orderedFKCenteredSiteEmbedding fit y,halfOpenCircleCell M u) := by
  let M := orderedFKDyadicMeshSize n
  let v := orderedFKCenteredSiteEmbedding fit
  let e := orderedFKCenteredBondEmbedding fit
  let tEmb := Function.Embedding.refl (Fin (M+1))
  let ep : GraphFKVertex (Site (2*r+1)) M↪GraphFKVertex (Site (2*R+1)) M := v.prodMap tEmb
  let ef : GraphFKEdge (Site (2*r+1)) (OrderedRectBond (2*r) (2*r)) M↪
      GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M := (e.prodMap tEmb).sumMap ep
  have hInc (z : GraphFKEdge (Site (2*r+1)) (OrderedRectBond (2*r) (2*r)) M) :
      (ep (graphFKSrc orderedRectBondSrc z)=graphFKSrc orderedRectBondSrc (ef z) ∧
        ep (graphFKDst orderedRectBondDst z)=graphFKDst orderedRectBondDst (ef z)) ∨
      (ep (graphFKSrc orderedRectBondSrc z)=graphFKDst orderedRectBondDst (ef z) ∧
        ep (graphFKDst orderedRectBondDst z)=graphFKSrc orderedRectBondSrc (ef z)) := by
    rcases z with ⟨z,j⟩|⟨z,j⟩
    · rcases orderedFKCenteredEmbedding_incidence fit z with he|he
      · exact .inl ⟨congrArg (fun a=>(a,j)) he.1,congrArg (fun a=>(a,j)) he.2⟩
      · exact .inr ⟨congrArg (fun a=>(a,j)) he.1,congrArg (fun a=>(a,j)) he.2⟩
    · exact .inl ⟨rfl,rfl⟩
  have hTag (z : OrderedRectBond (2*r) (2*r)⊕Site (2*r+1)) :
      orderedFKCenteredTag R (e.sumMap v z)=orderedFKAmbientTagShift c (orderedFKCenteredTag r z) :=
    orderedFKDisplacedEmbedding_tagShift fit c hc z
  have hOpen (z : GraphFKEdge (Site (2*r+1)) (OrderedRectBond (2*r) (2*r)) M) :
      orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag r) (orderedFKAmbientCodeShift c C)) n z =
        orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n (ef z) := by
    rcases z with ⟨q,j⟩|⟨q,j⟩
    · change C (orderedFKAmbientTagShift c (orderedFKCenteredTag r (.inl q)),n,j.val)=C (orderedFKCenteredTag R (.inl (e q)),n,j.val)
      rw [←hTag (.inl q)]
      rfl
    · change C (orderedFKAmbientTagShift c (orderedFKCenteredTag r (.inr q)),n,j.val)=C (orderedFKCenteredTag R (.inr (v q)),n,j.val)
      rw [←hTag (.inr q)]
      rfl
  dsimp only
  intro h
  exact orderedIntrinsicConnected_shift_map ep ef _ _ _ _ _ _ hInc
    (fun z hz=>(hOpen z).symm.trans hz) h

def orderedFKPointShift (c : ℤ×ℤ) (p : OrderedContinuumFKPoint) : OrderedContinuumFKPoint :=
  (p.1+c,p.2)

theorem orderedFKPointShift_neg (c : ℤ×ℤ) (p : OrderedContinuumFKPoint) :
    orderedFKPointShift (-c) (orderedFKPointShift c p)=p := by
  apply Prod.ext
  · simp only [orderedFKPointShift,add_neg_cancel_right]
  · rfl

theorem orderedFKAmbientReached_shift_forward (c : ℤ×ℤ) (C : OrderedFKAmbientDyadicCode)
    (p q : OrderedContinuumFKPoint)
    (h : orderedFKAmbientCodeShift c C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q) :
    C∈orderedContinuumFKReached orderedFKAmbientInsideConnection (orderedFKPointShift c p)
      (orderedFKPointShift c q) := by
  obtain ⟨r,x,y,hx,hy,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨dx,dy,fit,hc⟩ := orderedFKDisplacedFit_shift r c
  let ev := orderedFKCenteredSiteEmbedding fit
  have hphys (u : Site (2*r+1)) :
      orderedCenteredPhysicalSite (r+orderedFKShiftMargin c) (ev u)=orderedCenteredPhysicalSite r u+c := by
    rw [show ev u=orderedDisplacedDLRVertexEquiv fit (.inl u) from rfl,
      orderedDisplacedDLR_innerPhysical fit u,hc]
  refine Set.mem_iUnion.mpr ⟨_,ev x,ev y,?_,?_,?_⟩
  · rw [hphys,hx]; rfl
  · rw [hphys,hy]; rfl
  unfold orderedFKDyadicCodeEventuallyConnected at h ⊢
  filter_upwards [h] with n hn
  exact orderedFKAmbientDyadicGraphConnected_shift_embedding fit c hc C n x y p.2.val q.2.val hn

theorem orderedFKAmbientReached_shift (c : ℤ×ℤ) (C : OrderedFKAmbientDyadicCode)
    (p q : OrderedContinuumFKPoint) :
    orderedFKAmbientCodeShift c C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q ↔
    C∈orderedContinuumFKReached orderedFKAmbientInsideConnection (orderedFKPointShift c p)
      (orderedFKPointShift c q) := by
  refine ⟨orderedFKAmbientReached_shift_forward c C p q,?_⟩
  intro h
  have he : orderedFKAmbientCodeShift (-c) (orderedFKAmbientCodeShift c C)=C := by
    simpa only [neg_neg] using orderedFKAmbientCodeShift_neg (-c) C
  rw [←he] at h
  simpa only [orderedFKPointShift_neg] using
    orderedFKAmbientReached_shift_forward (-c) (orderedFKAmbientCodeShift c C)
      (orderedFKPointShift c p) (orderedFKPointShift c q) h

private def orderedFKPointRadius (p : OrderedContinuumFKPoint) : ℕ :=
  max p.1.1.natAbs p.1.2.natAbs

private theorem orderedFKPointRadius_shift_buffer (c : ℤ×ℤ) (p : OrderedContinuumFKPoint) :
    orderedFKPointRadius p≤orderedFKPointRadius (orderedFKPointShift c p)+orderedFKShiftMargin c := by
  let a := orderedFKShiftMargin c
  let q := orderedFKPointShift c p
  have h1 : p.1.1.natAbs≤q.1.1.natAbs+c.1.natAbs := by
    change p.1.1.natAbs≤(p.1.1+c.1).natAbs+c.1.natAbs
    simpa only [Int.natAbs_neg,add_neg_cancel_right] using Int.natAbs_add_le (p.1.1+c.1) (-c.1)
  have h2 : p.1.2.natAbs≤q.1.2.natAbs+c.2.natAbs := by
    change p.1.2.natAbs≤(p.1.2+c.2).natAbs+c.2.natAbs
    simpa only [Int.natAbs_neg,add_neg_cancel_right] using Int.natAbs_add_le (p.1.2+c.2) (-c.2)
  change max p.1.1.natAbs p.1.2.natAbs≤max q.1.1.natAbs q.1.2.natAbs+a
  have ha1 : c.1.natAbs≤a := (le_max_left _ _).trans (Nat.le_succ _)
  have ha2 : c.2.natAbs≤a := (le_max_right _ _).trans (Nat.le_succ _)
  exact max_le (h1.trans (Nat.add_le_add (le_max_left _ _) ha1))
    (h2.trans (Nat.add_le_add (le_max_right _ _) ha2))

private theorem orderedFKAmbientUnbounded_shift_forward (c : ℤ×ℤ) (C : OrderedFKAmbientDyadicCode)
    (p : OrderedContinuumFKPoint)
    (h : orderedFKAmbientCodeShift c C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p) :
    C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedFKPointShift c p) := by
  intro n
  obtain ⟨q,hq,hC⟩ := h (n+orderedFKShiftMargin c)
  refine ⟨orderedFKPointShift c q,?_,orderedFKAmbientReached_shift_forward c C p q hC⟩
  change n+orderedFKShiftMargin c<orderedFKPointRadius q at hq
  change n<orderedFKPointRadius (orderedFKPointShift c q)
  have hR := orderedFKPointRadius_shift_buffer c q
  omega

theorem orderedFKAmbientUnbounded_shift_preimage (c : ℤ×ℤ) (p : OrderedContinuumFKPoint) :
    orderedFKAmbientCodeShift c ⁻¹' orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p =
      orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedFKPointShift c p) := by
  ext C
  change orderedFKAmbientCodeShift c C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p ↔
    C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedFKPointShift c p)
  refine ⟨orderedFKAmbientUnbounded_shift_forward c C p,?_⟩
  intro h
  have he : orderedFKAmbientCodeShift (-c) (orderedFKAmbientCodeShift c C)=C := by
    simpa only [neg_neg] using orderedFKAmbientCodeShift_neg (-c) C
  rw [←he] at h
  simpa only [orderedFKPointShift_neg] using
    orderedFKAmbientUnbounded_shift_forward (-c) (orderedFKAmbientCodeShift c C)
      (orderedFKPointShift c p) h

theorem orderedFKAmbientFree_unbounded_spatial_stationarity
    (c : ℤ×ℤ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (p : OrderedContinuumFKPoint) :
    (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedFKPointShift c p)) =
    (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p) := by
  let ν : Measure OrderedFKAmbientDyadicCode := μ
  let T := orderedFKAmbientCodeShift c
  let A := orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p
  have hT : Measurable T := orderedFKAmbientCodeShift_measurable c
  have hInv : ν.map T=ν := orderedFKAmbientFreeLimit_map_codeShift c K g hK hg μ hμ
  have hA : NullMeasurableSet A (ν.map T) := by
    rw [hInv]
    exact orderedContinuumFKUnbounded_nullMeasurable orderedFKAmbientInsideConnection
      (fun R p j=>orderedFKAmbientInsideConnection_measurable R p _) ν
      ((orderedFKAmbientSameSiteRational_ae ν hSupp).mono
        (fun C h=>⟨orderedFKAmbientReached_equivalence C,h⟩)) p
  have hE := Measure.map_apply₀ hT.aemeasurable hA
  rw [hInv,orderedFKAmbientUnbounded_shift_preimage c p] at hE
  exact congrArg ENNReal.toReal hE.symm

theorem orderedFKAmbientFree_unbounded_axial_stationarity
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) (r : ℕ) :
    (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam r)) =
    (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)) := by
  have he : orderedFKPointShift ((r:ℤ),0) (orderedContinuumFKSeam 0)=orderedContinuumFKSeam r := by
    apply Prod.ext
    · simp [orderedFKPointShift,orderedContinuumFKSeam]
    · rfl
  rw [←he]
  exact orderedFKAmbientFree_unbounded_spatial_stationarity ((r:ℤ),0) K g hK hg μ hμ hSupp _

end TFIMCKG
