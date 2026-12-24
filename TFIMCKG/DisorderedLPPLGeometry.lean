module
public import TFIMCKG.DisorderedOpenBallChart
public import TFIMCKG.DisorderedObservationPhysicalSplit
/-! Separate literal no-A–C adjacency, observation-collar radius,
and safe exploration geometry. These follow from physical distance,
not from the statistical comparison input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {N : ℕ}

theorem disorderedTouched_has_point {b : Boundary} {A : Finset (Site N)}
    {e : Finset (Site N)} (he : e∈disorderedTouchedBonds b A) : ∃ z∈A,z∈e := by
  have hn := (Finset.mem_filter.mp he).2
  by_contra! h
  apply hn
  apply Finset.disjoint_left.mpr
  intro z hz hA
  exact h z hA hz

theorem disorderedObservation_noAC_of_distance (b : Boundary) (U : Finset (Site N))
    (P : Finset U) (r : ℕ) (hr : 2≤r)
    (hFar : ∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance b a c) :
    ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U := by
  intro e he c hc
  by_contra hnot
  obtain ⟨a,ha,haE⟩ := disorderedTouched_has_point he
  have hE := disorderedEdge_distance_step b a e (Finset.mem_filter.mp he).1 a haE c hc
  rw [disorderedLatticeDistance_self] at hE
  have := hFar a ha c hnot
  omega

def disorderedObservationTrueCollar (b : Boundary) (U : Finset (Site N)) (P : Finset U) : Finset P :=
  Finset.univ.filter (fun y : P=>∃ e∈disorderedTouchedBonds b (disorderedObservationSites U P),y.1.1∈e)

theorem disorderedObservationTrueCollar_mem (b : Boundary) (U : Finset (Site N)) (P : Finset U)
    (e : Finset (Site N)) (he : e∈disorderedTouchedBonds b (disorderedObservationSites U P))
    (y : P) (hy : y.1.1∈e) : y∈disorderedObservationTrueCollar b U P :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨e,he,hy⟩⟩

theorem disorderedObservationTrueCollar_radius (b : Boundary) (U : Finset (Site N)) (P : Finset U)
    (a₀ : Site N) (d : ℕ)
    (hA : ∀ a∈disorderedObservationSites U P,disorderedLatticeDistance b a₀ a≤d)
    (x : U) (hx : x∈(disorderedObservationTrueCollar b U P).image Subtype.val) :
    disorderedLatticeDistance b a₀ x.1≤d+1 := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e,he,hY⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨a,hA',ha⟩ := disorderedTouched_has_point he
  exact (disorderedEdge_distance_step b a₀ e (Finset.mem_filter.mp he).1 a ha y.1.1 hY).trans
    (Nat.add_le_add_right (hA a hA') 1)

theorem disorderedSafeBall_from_distance (b : Boundary) (U : Finset (Site N))
    (a₀ : Site N) (r L : ℕ) (hr : 0<r)
    (hFar : ∀ z∉U,r≤disorderedLatticeDistance b a₀ z)
    (x : U) (hx : disorderedLatticeDistance b a₀ x.1+(L+1)≤r/3)
    (z : Site N) (hz : disorderedLatticeDistance b x.1 z≤L+1) : z∈U := by
  by_contra h
  have hTri := (disorderedLatticeDistance_triangle b a₀ x.1 z).trans
    ((Nat.add_le_add_left hz (disorderedLatticeDistance b a₀ x.1)).trans hx)
  have hn := hFar z h
  omega

def disorderedStoppingBall (b : Boundary) (U : Finset (Site N)) (a₀ : Site N) (r : ℕ) : Finset U :=
  Finset.univ.filter (fun a : U=>disorderedLatticeDistance b a₀ a.1≤r/3)

def disorderedStoppingBallCollar (b : Boundary) (U : Finset (Site N)) (a₀ : Site N)
    (r : ℕ) : Finset U :=
  Finset.univ.filter (fun a : U=>disorderedLatticeDistance b a₀ a.1=r/3+1)

theorem disorderedStoppingBall_mem (b : Boundary) (U : Finset (Site N)) (a₀ : Site N)
    (r : ℕ) (x : U) :
    x∈disorderedStoppingBall b U a₀ r ↔ disorderedLatticeDistance b a₀ x.1≤r/3 := by
  simp [disorderedStoppingBall]

theorem disorderedStoppingBall_sep (b : Boundary) (U : Finset (Site N)) (a₀ : Site N)
    (r : ℕ) (hr : 2≤r) (hFar : ∀ z∉U,r≤disorderedLatticeDistance b a₀ z) :
    ∀ e∈disorderedTouchedBonds b ((disorderedStoppingBall b U a₀ r).image Subtype.val),e⊆U := by
  intro e he y hy
  obtain ⟨x,hX,hxE⟩ := disorderedTouched_has_point he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hX
  have hRad := (disorderedStoppingBall_mem b U a₀ r a).1 ha
  have hNew := disorderedEdge_distance_step b a₀ e (Finset.mem_filter.mp he).1 a.1 hxE y hy
  by_contra h
  have hf := hFar y h
  omega

theorem disorderedStoppingBall_boundary (b : Boundary) (U : Finset (Site N)) (a₀ : Site N)
    (r : ℕ) :
    ∀ e∈disorderedTouchedBonds b ((disorderedStoppingBall b U a₀ r).image Subtype.val),
      ∀ y : U,y.1∈e → y∉disorderedStoppingBall b U a₀ r →
        y∈disorderedStoppingBallCollar b U a₀ r := by
  intro e he y hy hnot
  obtain ⟨x,hX,hxE⟩ := disorderedTouched_has_point he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hX
  have hRad := (disorderedStoppingBall_mem b U a₀ r a).1 ha
  have hNew := disorderedEdge_distance_step b a₀ e (Finset.mem_filter.mp he).1 a.1 hxE y.1 hy
  have hfar : ¬disorderedLatticeDistance b a₀ y.1≤r/3 :=
    fun h=>hnot ((disorderedStoppingBall_mem b U a₀ r y).2 h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

end TFIMCKG
