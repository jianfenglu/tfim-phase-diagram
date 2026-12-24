module
public import TFIMCKG.ExteriorWordGradient

/-! A controlled approximation of the full ordered word by the
frequency-truncated factors; no factor is reordered. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_approximate_word (V : List (Matrix n n ℂ × Matrix n n ℂ))
    {ε : ℝ} (hε : 0≤ε) (hV : ∀ A∈V,‖A.1‖≤1 ∧ ‖A.1-A.2‖≤ε) :
    ‖(V.map Prod.fst).prod-(V.map Prod.snd).prod‖≤
      (V.length:ℝ)*ε*(1+ε)^V.length := by
  induction V with
  | nil => simp
  | cons A V ih =>
    let L := (V.map Prod.fst).prod
    let R := (V.map Prod.snd).prod
    let c := 1+ε
    have hc : 1≤c := by dsimp [c];linarith
    have hA := hV A (by simp)
    have hV' (B : Matrix n n ℂ × Matrix n n ℂ) (hB : B∈V) := hV B (List.mem_cons_of_mem _ hB)
    have hR : ‖R‖≤c^V.length := by
      have hnorm : ∀ X∈V.map Prod.snd,‖X‖≤c := by
        intro X hX
        obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hX
        obtain ⟨h₁,h₂⟩ := hV' B hB
        calc
          ‖B.2‖=‖B.1+(B.2-B.1)‖ := by congr 1;abel
          _≤‖B.1‖+‖B.2-B.1‖ := norm_add_le _ _
          _≤c := by rw [norm_sub_rev]; exact add_le_add h₁ h₂
      simpa only [List.length_map] using exterior_word_prod_norm (V.map Prod.snd) hc hnorm
    have hI := ih hV'
    have he : A.1*L-A.2*R=A.1*(L-R)+(A.1-A.2)*R := by noncomm_ring
    change ‖A.1*L-A.2*R‖ ≤ (((V.length+1:ℕ):ℝ))*ε*c^(V.length+1)
    rw [he]
    apply (norm_add_le _ _).trans
    have hL : ‖A.1*(L-R)‖≤(V.length:ℝ)*ε*c^V.length :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hA.1 (norm_nonneg _)).trans (by rw [one_mul];exact hI))
    have hR' : ‖(A.1-A.2)*R‖≤ε*c^V.length :=
      (norm_mul_le _ _).trans (mul_le_mul hA.2 hR (norm_nonneg _) hε)
    calc
      _≤(V.length:ℝ)*ε*c^V.length+ε*c^V.length := add_le_add hL hR'
      _=(((V.length+1:ℕ):ℝ))*ε*c^V.length := by push_cast;ring
      _≤_ := by
        rw [pow_succ]
        have hpow : c^V.length≤c^V.length*c :=
          le_mul_of_one_le_right (pow_nonneg (by linarith : 0≤c) _) hc
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

end TFIMCKG
