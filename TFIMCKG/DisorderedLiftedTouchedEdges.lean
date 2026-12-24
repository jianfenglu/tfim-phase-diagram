module
public import TFIMCKG.DisorderedOpenBallChart
public import TFIMCKG.DisorderedSafeSiteChart
/-! Lift the complete canonical edge ledger into one open square.
Injectivity is on actual unordered physical bonds, so the edge count
does not get multiplied by the two orientation conventions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {N : ℕ}

def disorderedBallChartTotal {b : Boundary} {x : Site N} {r : ℕ}
    (c : DisorderedOpenBallChart b x r) (z : Site N) : Site c.side :=
  if h : disorderedLatticeDistance b x z≤r then c.lift ⟨z,h⟩
  else c.lift (disorderedBallCenter b x r)

theorem disorderedBallChartTotal_injective_on {b : Boundary} {x : Site N} {r : ℕ}
    (c : DisorderedOpenBallChart b x r) {u v : Site N}
    (hu : disorderedLatticeDistance b x u≤r) (hv : disorderedLatticeDistance b x v≤r)
    (h : disorderedBallChartTotal c u=disorderedBallChartTotal c v) : u=v := by
  rw [disorderedBallChartTotal,dite_eq_left hu,disorderedBallChartTotal,dite_eq_left hv] at h
  exact congrArg Subtype.val (c.lift.injective h)

theorem disorderedBallChartTotal_center_distance {b : Boundary} {x : Site N} {r : ℕ}
    (c : DisorderedOpenBallChart b x r) {y : Site N}
    (hy : disorderedLatticeDistance b x y≤r) :
    disorderedLatticeDistance .free (disorderedBallChartTotal c x) (disorderedBallChartTotal c y)=
      disorderedLatticeDistance b x y := by
  have hX : disorderedLatticeDistance b x x≤r := by simp
  rw [disorderedBallChartTotal,dite_eq_left hX,disorderedBallChartTotal,dite_eq_left hy]
  exact c.distance_center ⟨y,hy⟩

theorem disorderedFree_touched_within {b : Boundary} (U : Finset (Site N))
    (x : U) (r : ℕ) (T : Finset U)
    (e : DisorderedTouchedIndex b U (disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T))
    (y : Site N) (hy : y∈e.1) : disorderedLatticeDistance b x.1 y≤r+1 := by
  obtain ⟨z,hz⟩ := disorderedTouched_has_free e
  have hR := ((disorderedLocalFreeSites_mem U (disorderedLatticeDistance b) x z.1 r T).1 z.2).1
  exact (disorderedEdge_distance_step b x.1 e.1 (Finset.mem_filter.mp e.2).1 z.1.1 hz y hy).trans
    (Nat.add_le_add_right hR 1)

def disorderedLiftTouchedBond {b : Boundary} (U : Finset (Site N)) (x : U) (r : ℕ)
    (T : Finset U) (c : DisorderedOpenBallChart b x.1 (r+1)) :
    DisorderedTouchedIndex b U (disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T)
      ↪SpinSpatialBond c.side .free where
  toFun e := ⟨e.1.image (disorderedBallChartTotal c),by
    let u := spinSpatialSrc (disorderedTouchedActual e)
    let v := spinSpatialDst (disorderedTouchedActual e)
    have hPair : e.1={u,v} := fkSpatialEdgePair_unordered (disorderedTouchedActual e)
    have hu : u∈e.1 := by rw [hPair];simp
    have hv : v∈e.1 := by rw [hPair];simp
    let a := disorderedBallChartTotal c u
    let d := disorderedBallChartTotal c v
    have ha : adjacent .free a d=true := by
      unfold a d
      rw [disorderedBallChartTotal,dite_eq_left (disorderedFree_touched_within U x r T e u hu),
        disorderedBallChartTotal,dite_eq_left (disorderedFree_touched_within U x r T e v hv),c.adjacent_iff]
      exact simonSpatial_adjacent_of_bond (disorderedTouchedActual e)
    rw [hPair,Finset.image_insert,Finset.image_singleton]
    exact Finset.mem_image.mpr ⟨(a,d),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩⟩
  inj' := by
    intro e f h
    have hImg : e.1.image (disorderedBallChartTotal c)=f.1.image (disorderedBallChartTotal c) :=
      congrArg Subtype.val h
    apply Subtype.ext
    ext z
    constructor
    · intro hz
      have hZ : disorderedBallChartTotal c z∈f.1.image (disorderedBallChartTotal c) :=
        hImg ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
      obtain ⟨y,hy,hY⟩ := Finset.mem_image.mp hZ
      have he := disorderedBallChartTotal_injective_on c
        (disorderedFree_touched_within U x r T f y hy) (disorderedFree_touched_within U x r T e z hz) hY
      exact he ▸ hy
    · intro hz
      have hZ : disorderedBallChartTotal c z∈e.1.image (disorderedBallChartTotal c) :=
        hImg.symm ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
      obtain ⟨y,hy,hY⟩ := Finset.mem_image.mp hZ
      have he := disorderedBallChartTotal_injective_on c
        (disorderedFree_touched_within U x r T e y hy) (disorderedFree_touched_within U x r T f z hz) hY
      exact he ▸ hy

theorem disorderedLiftTouchedBond_mem {b : Boundary} (U : Finset (Site N)) (x : U) (r : ℕ)
    (T : Finset U) (c : DisorderedOpenBallChart b x.1 (r+1))
    (e : DisorderedTouchedIndex b U (disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T))
    (y : Site N) (hy : y∈e.1) :
    disorderedBallChartTotal c y∈(disorderedLiftTouchedBond U x r T c e).1 :=
  Finset.mem_image.mpr ⟨y,hy,rfl⟩

end TFIMCKG
