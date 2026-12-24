module
public import TFIMCKG.DisorderedLatticeCollar
public import TFIMCKG.DisorderedPinnedGridInfluence
/-! Continuous-time collar strength is preserved on the fine mesh:
every exterior spatial bond is counted at all N times with weight J/N,
and the exterior diamond has at most 4(L+1) sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedCollar_edge_card_le {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (out : E→S) (hDegree : ∀ z : S,(Finset.univ.filter (fun e : E=>out e=z)).card ≤ 4) :
    Fintype.card E ≤ 4*Fintype.card S := by
  have he (e : E) : (∑ z : S,if out e=z then (1:ℕ) else 0)=1 := by simp
  calc
    Fintype.card E = ∑ e : E, ∑ z : S,if out e=z then (1:ℕ) else 0 := by simp [he]
    _ = ∑ z : S,(Finset.univ.filter (fun e : E=>out e=z)).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [←Finset.sum_filter]
      simp
    _ ≤ ∑ _ : S,4 := Finset.sum_le_sum (fun z _=>hDegree z)
    _ = _ := by simp [Nat.mul_comm]

theorem disorderedCollar_fine_budget {E : Type*} [Fintype E] (N M L : ℕ)
    (hN : 0<N) (hE : Fintype.card E≤16*(L+1))
    (J B : ℝ) (hJ : 0≤J) (hB : 0≤B)
    (R : Fin M→Fin N×E→ℝ) (hR : ∀ τ i,R τ i≤B) :
    4*(∑ τ,∑ i : Fin N × E,(J/(N:ℝ))*R τ i) ≤
      64*J*(M:ℝ)*(1+L)*B := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hE' : (Fintype.card E:ℝ)≤16*((L:ℝ)+1) := by exact_mod_cast hE
  calc
    _ ≤ 4*(∑ _ : Fin M,∑ _ : Fin N × E,(J/(N:ℝ))*B) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro τ _
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hR τ i) (by positivity))
    _ = 4*(M:ℝ)*(Fintype.card E:ℝ)*J*B := by
      simp [Fintype.card_prod,Nat.cast_mul]
      field_simp
    _ ≤ _ := by
      calc
        _ ≤ 4*(M:ℝ)*(16*((L:ℝ)+1))*J*B := by gcongr
        _ = _ := by ring

end TFIMCKG
