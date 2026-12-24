module
public import TFIMCKG.RegionalPauliTwirl
import all TFIMCKG.RegionalPauliTwirl

/-! Exact finite Pauli strings with multiplicities. The norm budget is the
maximum ORIGINAL word commutator, not a sum of generator errors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n g : Type*} [Fintype n] [DecidableEq n]

/-- Every choice of generators, in a fixed order, counted with its
multiplicity. Choosing X and Z gives the Pauli strings up to phase. -/
def exteriorLRPauliWords (u : g→Matrix n n ℂ) : List g→List (Matrix n n ℂ)
  | [] => [1]
  | k::l => exteriorLRPauliWords u l ++ (exteriorLRPauliWords u l).map (fun V=>V*u k)

theorem exterior_lr_pauliWords_length (u : g→Matrix n n ℂ) (l : List g) :
    (exteriorLRPauliWords u l).length=2^l.length := by
  induction l with
  | nil => simp [exteriorLRPauliWords]
  | cons k l ih =>
    simp only [exteriorLRPauliWords,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem exterior_lr_pauliWords_unitary (u : g→Matrix n n ℂ) (l : List g)
    (hU : ∀k∈l,u k∈unitary (Matrix n n ℂ)) :
    ∀V∈exteriorLRPauliWords u l,V∈unitary (Matrix n n ℂ) := by
  induction l with
  | nil =>
    intro V hV
    have he : V=1 := by simpa [exteriorLRPauliWords] using hV
    rw [he]
    exact (unitary _).one_mem
  | cons k l ih =>
    intro V hV
    have htail (j : g) (hj : j∈l) := hU j (List.mem_cons_of_mem _ hj)
    change V∈exteriorLRPauliWords u l ++ (exteriorLRPauliWords u l).map (fun V=>V*u k) at hV
    rcases List.mem_append.mp hV with hV|hV
    · exact ih htail V hV
    · obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hV
      exact (unitary _).mul_mem (ih htail W hW) (hU k (List.mem_cons_self ..))

def exteriorLRPauliTwirl (u : g→Matrix n n ℂ) (A : Matrix n n ℂ) : List g→Matrix n n ℂ
  | [] => A
  | k::l => (1/2:ℂ) • (exteriorLRPauliTwirl u A l+u k*exteriorLRPauliTwirl u A l*u k)

theorem exterior_lr_pauli_twirl_commutes (u : g→Matrix n n ℂ) (A : Matrix n n ℂ)
    (l : List g) (hU : ∀k,u k*u k=1)
    (hComm : ∀i j,Commute (u i) (u j) ∨ u i*u j=-(u j*u i)) :
    ∀k∈l,Commute (exteriorLRPauliTwirl u A l) (u k) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact qtw_comm_self _ _ (hU _)
    · exact qtw_preserve _ _ _ (ih k hk) (hComm j k)

private theorem exterior_lr_list_conj_sum (L : List (Matrix n n ℂ)) (U : Matrix n n ℂ) :
    (L.map (fun B=>U*B*U)).sum=U*L.sum*U := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih,Matrix.mul_add,Matrix.add_mul]

theorem exterior_lr_pauli_twirl_exact_sum (u : g→Matrix n n ℂ) (A : Matrix n n ℂ)
    (l : List g) (hU : ∀k,(u k).IsHermitian) :
    ((2:ℝ)^l.length) • exteriorLRPauliTwirl u A l=
      ((exteriorLRPauliWords u l).map (fun V=>Vᴴ*A*V)).sum := by
  induction l with
  | nil => simp [exteriorLRPauliWords,exteriorLRPauliTwirl]
  | cons k l ih =>
    simp only [exteriorLRPauliWords,List.map_append,List.sum_append,List.map_map,List.length_cons,pow_succ]
    have he : ((exteriorLRPauliWords u l).map ((fun V=>Vᴴ*A*V) ∘
        (fun V=>V*u k))).sum =
        u k*(((exteriorLRPauliWords u l).map (fun V=>Vᴴ*A*V)).sum)*u k := by
      rw [←exterior_lr_list_conj_sum,List.map_map]
      congr 1
      apply List.map_congr_left
      intro V _
      simp only [Function.comp_apply,Matrix.conjTranspose_mul,(hU k).eq]
      noncomm_ring
    rw [he,←ih,Matrix.mul_smul,Matrix.smul_mul]
    change ((2:ℝ)^l.length*2) • qtw (u k) (exteriorLRPauliTwirl u A l)=_
    rw [←smul_add,mul_smul]
    congr 1
    unfold qtw
    have half : (1/2:ℂ)=((1/2:ℝ):ℂ) := by norm_num
    ext a b
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    norm_num [div_eq_mul_inv] <;> ring

private theorem exterior_lr_list_sum_sub_const (L : List (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (L.map (fun D=>A-D)).sum=(L.length:ℝ) • A-L.sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_smul,one_smul,ih]
    abel

private theorem exterior_lr_list_norm_sum (L : List (Matrix n n ℂ)) (ε : ℝ)
    (h : ∀B∈L,‖B‖≤ε) : ‖L.sum‖≤(L.length:ℝ)*ε := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have ha := h a (List.mem_cons_self ..)
    have hh := ih (fun B hB=>h B (List.mem_cons_of_mem _ hB))
    exact (norm_add_le ..).trans (by linarith only [ha,hh])

theorem exterior_lr_pauli_twirl_norm_error (u : g→Matrix n n ℂ) (A : Matrix n n ℂ)
    (l : List g) (hU : ∀k,(u k).IsHermitian) (ε : ℝ)
    (hErr : ∀V∈exteriorLRPauliWords u l,‖A-Vᴴ*A*V‖≤ε) :
    ‖A-exteriorLRPauliTwirl u A l‖≤ε := by
  let L := (exteriorLRPauliWords u l).map (fun V=>Vᴴ*A*V)
  have hl : (L.length:ℝ)=(2:ℝ)^l.length := by
    simp only [L,List.length_map]
    rw [exterior_lr_pauliWords_length]
    push_cast
    rfl
  have he : (L.map (A-·)).sum=((2:ℝ)^l.length) • (A-exteriorLRPauliTwirl u A l) := by
    rw [exterior_lr_list_sum_sub_const,hl, ←exterior_lr_pauli_twirl_exact_sum u A l hU,smul_sub]
  have h := exterior_lr_list_norm_sum (L.map (A-·)) ε (by
    intro B hB
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hC
    exact hErr V hV)
  rw [he,List.length_map,hl,norm_smul,Real.norm_of_nonneg (by positivity)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end TFIMCKG
