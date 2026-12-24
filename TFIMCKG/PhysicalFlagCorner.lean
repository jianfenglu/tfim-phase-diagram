module
public import TFIMCKG.PhysicalFlagTracking

/-! # The physical Chebyshev corner of the dilated cell sweep
The original vacuum projection, its reflection, the unitary product and the
positive square of the undilated physical sweep are identified here. This
specializes the two-reflection algebra without introducing a new sampler.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace
open Polynomial Polynomial.Chebyshev
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

def cellFlagEmbed : TFIMCellHilbert L →L[ℂ] CellFlagHilbert I L :=
  LinearMap.toContinuousLinearMap
    { toFun := cellFlagVacuum
      map_add' := by intro a b; ext1 t; change (if _ then a+b else 0) = (if _ then a else 0)+(if _ then b else 0); split_ifs <;> simp
      map_smul' := by intro c v; ext1 t; change (if _ then c • v else 0) = c • (if _ then v else 0); split_ifs <;> simp }

def cellFlagRead : CellFlagHilbert I L →L[ℂ] TFIMCellHilbert L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v (fun _ => false)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def cellFlagProject : CellFlagOp I L := cellFlagEmbed.comp cellFlagRead

theorem cellFlagRead_embed (v : TFIMCellHilbert L) :
    cellFlagRead (I:=I) (cellFlagEmbed v) = v := by
  change (if (fun _ : I => false) = (fun _ => false) then v else 0)=v
  simp

theorem cellFlagEmbed_adjoint : (cellFlagEmbed (I:=I) (L:=L)).adjoint = cellFlagRead := by
  apply ContinuousLinearMap.ext; intro v
  apply ext_inner_left ℂ; intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact cellFlagVacuum_inner w v

theorem cellFlagRead_adjoint : (cellFlagRead (I:=I) (L:=L)).adjoint = cellFlagEmbed := by
  rw [← cellFlagEmbed_adjoint,ContinuousLinearMap.adjoint_adjoint]

theorem cellFlagProject_square : cellFlagProject (I:=I) (L:=L)*cellFlagProject=cellFlagProject := by
  apply ContinuousLinearMap.ext; intro v
  change cellFlagEmbed (cellFlagRead (I:=I) (cellFlagEmbed (cellFlagRead v))) = _
  rw [cellFlagRead_embed]; rfl

theorem cellFlagReflect_univ_eq : cellFlagReflect (L:=L) (Finset.univ : Finset I) = 2*cellFlagProject - 1 := by
  apply ContinuousLinearMap.ext; intro v; ext1 t
  by_cases ht : t=(fun _ : I => false)
  · subst t
    have hp : cellFlagProject (I:=I) v (fun _ => false) = v (fun _ => false) := cellFlagRead_embed (I:=I) (cellFlagRead v)
    rw [two_mul]
    change (if ∀ i∈(Finset.univ : Finset I), false=false then v (fun _ => false) else -v (fun _ => false)) = (cellFlagProject (I:=I) v (fun _ => false) + cellFlagProject v (fun _ => false)) - v (fun _ => false)
    rw [hp]; simp
  · have h : ¬∀i∈(Finset.univ : Finset I), t i=false := fun h => ht (funext (fun i => h i (Finset.mem_univ _)))
    have hp : cellFlagProject v t = 0 := by change (if t=(fun _ => false) then _ else 0)=0; simp [ht]
    rw [two_mul]
    change (if _ then v t else -v t) = (cellFlagProject v t + cellFlagProject v t) - v t
    rw [hp,ite_eq_right h]; simp

/-- Lift a physical operator to the vacuum corner, using zero on its complement. -/
def cellFlagCorner (A : TFIMCellOp L) : CellFlagOp I L :=
  cellFlagEmbed.comp (A.comp cellFlagRead)

theorem cellFlagCorner_mul (A B : TFIMCellOp L) : cellFlagCorner (I:=I) (A*B)=cellFlagCorner A * cellFlagCorner B := by
  apply ContinuousLinearMap.ext; intro v
  change cellFlagEmbed (A (B (cellFlagRead v))) = cellFlagEmbed (A (cellFlagRead (I:=I) (cellFlagEmbed (B (cellFlagRead v)))))
  rw [cellFlagRead_embed]

theorem cellFlagCorner_star (A : TFIMCellOp L) : cellFlagCorner (I:=I) (star A)=star (cellFlagCorner A) := by
  simp only [cellFlagCorner,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    cellFlagEmbed_adjoint,cellFlagRead_adjoint,ContinuousLinearMap.comp_assoc]

theorem cellFlagProject_star : star (cellFlagProject (I:=I) (L:=L)) = cellFlagProject := by
  simp [cellFlagProject,ContinuousLinearMap.star_eq_adjoint,cellFlagEmbed_adjoint,cellFlagRead_adjoint]

theorem cellFlagWord_corner (q : I → TFIMCellOp L) (l : List I) (hl : l.Nodup) :
    cellFlagProject * (l.map (fun j => cellFlagGate j (q j))).prod * cellFlagProject = cellFlagCorner (l.map q).prod := by
  apply ContinuousLinearMap.ext; intro v
  exact congrArg (cellFlagEmbed (I:=I)) (cellFlagWord_vacuum_compress q l hl (cellFlagRead v))

/-- The compressed squared flag sweep is *exactly* the lifted positive
physical square T* T, not merely an auxiliary spectral proxy. -/
theorem cellFlagWord_positive_corner (q : I → TFIMCellOp L) (l : List I) (hl : l.Nodup) :
    let P := cellFlagProject (I:=I) (L:=L)
    let U := (l.map (fun j => cellFlagGate j (q j))).prod
    let T := (l.map q).prod
    P * star U * P * U * P = cellFlagCorner (star T*T) := by
  let P := cellFlagProject (I:=I) (L:=L)
  let U := (l.map (fun j => cellFlagGate j (q j))).prod
  let T := (l.map q).prod
  have h1 : P*U*P=cellFlagCorner T := cellFlagWord_corner q l hl
  have h2 : star (P*U*P)=P*star U*P := by rw [star_mul,star_mul,cellFlagProject_star]; exact (mul_assoc ..).symm
  change P * star U * P * U * P = _
  rw [cellFlagCorner_mul,cellFlagCorner_star,← h1,h2]
  calc
    _ = P * star U * (P*P) * U * P := by rw [cellFlagProject_square]
    _ = _ := by simp only [mul_assoc]

/-- Two-reflection compression (all n) in the actual register. -/
theorem cellFlagWord_chebyshev (q : I → TFIMCellOp L) (l : List I) (hl : l.Nodup)
    (hp : ∀j, 0≤q j) (hn : ∀j, ‖q j‖≤1) (n : ℕ) :
    let P := cellFlagProject (I:=I) (L:=L)
    let R := cellFlagReflect (L:=L) (Finset.univ : Finset I)
    let U := (l.map (fun j => cellFlagGate j (q j))).prod
    let T := (l.map q).prod
    P * (R * star U * R * U)^n * P =
      P * aeval (2*cellFlagCorner (star T*T)-P) (Polynomial.Chebyshev.T ℤ (n:ℤ)) * P := by
  let U := (l.map (fun j => cellFlagGate j (q j))).prod
  have hu : U ∈ unitary (CellFlagOp I L) := by
    apply Submonoid.list_prod_mem; intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact cellFlagGate_unitary j _ (hp j) (hn j)
  change _ = _
  rw [cellFlagReflect_univ_eq]
  exact (chebyshev_compression_of_flag_sweep _ U (star U) cellFlagProject_square hu.2 hu.1 n).trans
    (by rw [cellFlagWord_positive_corner q l hl])

end TFIMCKG
