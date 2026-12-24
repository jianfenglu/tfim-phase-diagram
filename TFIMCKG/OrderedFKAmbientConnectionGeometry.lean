module
public import TFIMCKG.OrderedFKDyadicLocalConnectivity
public import TFIMCKG.OrderedFKAmbientFreeDyadicLimit
public import TFIMCKG.OrderedInfiniteFreeAxialFloor

/-! The fixed spatial witnesses are literal centered square graphs,
not abstract supports. Applying the time-preserving inclusion to an
open edge preserves its unordered incidence and its ambient tag
for either orientation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

private theorem orderedIntrinsicConnected_map_unordered {V W E F : Type}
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

theorem orderedFKCenteredSiteEmbedding_physical {r R dx dy : ℕ}
    (fit : OrderedDisplacedSquareFit r R dx dy) (hc : orderedDisplacedSquareCenter r R dx dy=0)
    (x : Site (2*r+1)) :
    orderedCenteredPhysicalSite R (orderedFKCenteredSiteEmbedding fit x)=orderedCenteredPhysicalSite r x := by
  rw [show orderedFKCenteredSiteEmbedding fit x=orderedDisplacedDLRVertexEquiv fit (.inl x) from rfl,
    orderedDisplacedDLR_innerPhysical fit x,hc,add_zero]

theorem orderedFKAmbientDyadicGraphConnected_embedding {r R dx dy : ℕ}
    (fit : OrderedDisplacedSquareFit r R dx dy) (hc : orderedDisplacedSquareCenter r R dx dy=0)
    (C : OrderedFKAmbientDyadicCode) (n : ℕ) (x y : Site (2*r+1)) (t u : ℝ) :
    let M := orderedFKDyadicMeshSize n
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag r) C) n)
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
      orderedFKCenteredTag R (e.sumMap v z)=orderedFKCenteredTag r z :=
    orderedFKCenteredEmbedding_tag fit hc z
  have hOpen (z : GraphFKEdge (Site (2*r+1)) (OrderedRectBond (2*r) (2*r)) M) :
      orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag r) C) n z =
        orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n (ef z) := by
    rcases z with ⟨q,j⟩|⟨q,j⟩
    · change C (orderedFKCenteredTag r (.inl q),n,j.val)=C (orderedFKCenteredTag R (.inl (e q)),n,j.val)
      rw [←hTag (.inl q)]
      rfl
    · change C (orderedFKCenteredTag r (.inr q),n,j.val)=C (orderedFKCenteredTag R (.inr (v q)),n,j.val)
      rw [←hTag (.inr q)]
      rfl
  dsimp only
  intro h
  exact orderedIntrinsicConnected_map_unordered ep ef _ _ _ _ _ _ hInc
    (fun z hz=>(hOpen z).symm.trans hz) h

def orderedFKAmbientInsideConnection (R : ℕ) (p q : OrderedContinuumFKPoint) :
    Set OrderedFKAmbientDyadicCode :=
  {C | ∃ x y : Site (2*R+1),
    orderedCenteredPhysicalSite R x=p.1 ∧ orderedCenteredPhysicalSite R y=q.1 ∧
    orderedFKDyadicCodeEventuallyConnected orderedRectBondSrc orderedRectBondDst
      (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) x y p.2.val q.2.val}

theorem orderedFKAmbientInsideConnection_measurable (R : ℕ) (p q : OrderedContinuumFKPoint) :
    MeasurableSet (orderedFKAmbientInsideConnection R p q) := by
  let F := fun C : OrderedFKAmbientDyadicCode=>orderedFKDyadicRestrict (orderedFKCenteredTag R) C
  have hF : Measurable F := Measurable.of_eval fun z=>measurable_pi_apply (orderedFKCenteredTag R z.1,z.2)
  have he : orderedFKAmbientInsideConnection R p q =
      ⋃ x : Site (2*R+1),⋃ y : Site (2*R+1),
      if orderedCenteredPhysicalSite R x=p.1 ∧ orderedCenteredPhysicalSite R y=q.1
      then F ⁻¹' {D | orderedFKDyadicCodeEventuallyConnected orderedRectBondSrc orderedRectBondDst
        D x y p.2.val q.2.val} else ∅ := by
    ext C
    simp only [orderedFKAmbientInsideConnection,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      exact ⟨x,y,by simpa [hx,hy,F] using h⟩
    · rintro ⟨x,y,h⟩
      by_cases hxy : orderedCenteredPhysicalSite R x=p.1 ∧ orderedCenteredPhysicalSite R y=q.1
      · exact ⟨x,y,hxy.1,hxy.2,by simpa [F,hxy] using h⟩
      · simp [hxy] at h
  rw [he]
  refine MeasurableSet.iUnion fun x=>MeasurableSet.iUnion fun y=>?_
  split
  · exact hF (orderedFKDyadicCodeEventuallyConnected_measurable
      orderedRectBondSrc orderedRectBondDst x y p.2.val q.2.val)
  · exact MeasurableSet.empty

theorem orderedFKAmbientInsideConnection_increasingCode (R : ℕ) (p q : OrderedContinuumFKPoint)
    {C D : OrderedFKAmbientDyadicCode} (h : C≤D) :
    C∈orderedFKAmbientInsideConnection R p q → D∈orderedFKAmbientInsideConnection R p q := by
  rintro ⟨x,y,hx,hy,hxy⟩
  exact ⟨x,y,hx,hy,orderedFKDyadicCodeEventuallyConnected_mono orderedRectBondSrc orderedRectBondDst
    (fun z=>h (orderedFKCenteredTag R z.1,z.2)) x y p.2.val q.2.val hxy⟩

theorem orderedFKAmbientInsideConnection_mono_window (p q : OrderedContinuumFKPoint) :
    Monotone (fun R=>orderedFKAmbientInsideConnection R p q) := by
  intro r R h C hC
  rcases eq_or_lt_of_le h with he|hlt
  · subst R
    exact hC
  obtain ⟨dx,dy,fit,hc⟩ := orderedFKCenteredFit r R hlt
  obtain ⟨x,y,hx,hy,hxy⟩ := hC
  let v := orderedFKCenteredSiteEmbedding fit
  refine ⟨v x,v y,(orderedFKCenteredSiteEmbedding_physical fit hc x).trans hx,
    (orderedFKCenteredSiteEmbedding_physical fit hc y).trans hy,?_⟩
  exact hxy.mono (fun n hn=>orderedFKAmbientDyadicGraphConnected_embedding fit hc C n x y p.2.val q.2.val hn)

theorem orderedFKAmbientInsideConnection_eq_registered (R : ℕ) (p q : OrderedContinuumFKPoint)
    (x y : Site (2*R+1)) (hx : orderedCenteredPhysicalSite R x=p.1)
    (hy : orderedCenteredPhysicalSite R y=q.1) :
    orderedFKAmbientInsideConnection R p q = {C |
      orderedFKDyadicCodeEventuallyConnected orderedRectBondSrc orderedRectBondDst
        (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) x y p.2.val q.2.val} := by
  ext C
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    obtain rfl := orderedCenteredPhysicalSite_inj R (hu.trans hx.symm)
    obtain rfl := orderedCenteredPhysicalSite_inj R (hv.trans hy.symm)
    exact h
  · intro h
    exact ⟨x,y,hx,hy,h⟩

theorem orderedFKAmbientPoint_eventually_fits (p : OrderedContinuumFKPoint) :
    ∀ᶠ R : ℕ in atTop,∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=p.1 := by
  let r := max p.1.1.natAbs p.1.2.natAbs
  filter_upwards [eventually_ge_atTop r] with R hR
  change p.1∈Set.range (orderedCenteredPhysicalSite R)
  rw [orderedCenteredPhysicalSite_range R]
  have hx : p.1.1.natAbs≤R := (le_max_left _ _).trans hR
  have hy : p.1.2.natAbs≤R := (le_max_right _ _).trans hR
  rcases h : p.1 with ⟨x,y⟩
  change p.1.1.natAbs≤R at hx
  change p.1.2.natAbs≤R at hy
  rw [h] at hx hy
  change -(R:ℤ)≤x ∧ x≤R ∧ -(R:ℤ)≤y ∧ y≤R
  omega

theorem orderedFKAmbientInsideConnection_symm (R : ℕ) (p q : OrderedContinuumFKPoint) :
    orderedFKAmbientInsideConnection R p q=orderedFKAmbientInsideConnection R q p := by
  ext C
  constructor <;> rintro ⟨x,y,hx,hy,hxy⟩ <;>
    exact ⟨y,x,hy,hx,hxy.mono (fun _ h=>Relation.EqvGen.symm _ _ h)⟩

theorem orderedFKAmbientInsideConnection_trans (R : ℕ) (p q u : OrderedContinuumFKPoint)
    (C : OrderedFKAmbientDyadicCode)
    (hpq : C∈orderedFKAmbientInsideConnection R p q)
    (hqu : C∈orderedFKAmbientInsideConnection R q u) :
    C∈orderedFKAmbientInsideConnection R p u := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hpq
  obtain ⟨y',z,hy',hz,hyz⟩ := hqu
  obtain rfl := orderedCenteredPhysicalSite_inj R (hy'.trans hy.symm)
  exact ⟨x,z,hx,hz,(hxy.and hyz).mono (fun _ h=>Relation.EqvGen.trans _ _ _ h.1 h.2)⟩

/-- The infinite wiring relation is the union of finite spatial
witnesses. Its equivalence uses spatial exhaustion, not an assumption
of uniqueness of the infinite cluster. -/
theorem orderedFKAmbientReached_equivalence (C : OrderedFKAmbientDyadicCode) :
    Equivalence (fun p q=>C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q) := by
  constructor
  · intro p
    obtain ⟨R,x,hx⟩ := (orderedFKAmbientPoint_eventually_fits p).exists
    exact Set.mem_iUnion.mpr ⟨R,x,x,hx,hx,Eventually.of_forall fun _=>Relation.EqvGen.refl _⟩
  · intro p q h
    obtain ⟨R,hR⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨R,by rw [←orderedFKAmbientInsideConnection_symm R p q]; exact hR⟩
  · intro p q u hpq hqu
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hpq
    obtain ⟨R,hR⟩ := Set.mem_iUnion.mp hqu
    refine Set.mem_iUnion.mpr ⟨max r R,orderedFKAmbientInsideConnection_trans _ p q u C ?_ ?_⟩
    · exact orderedFKAmbientInsideConnection_mono_window p q (le_max_left _ _) hr
    · exact orderedFKAmbientInsideConnection_mono_window q u (le_max_right _ _) hR

end TFIMCKG
