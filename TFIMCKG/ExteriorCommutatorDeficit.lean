module
public import TFIMCKG.ExteriorCommutatorTwirl
public import TFIMCKG.ExteriorEntropyVariance

/-! Static part of Theorem 4.1: a small weighted commutator of log r+Q
with every interior contraction bounds the actual same-exterior relative
entropy deficit, uniformly in the exterior dimension and state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

theorem faithful_transport_second_moment (r : FaithfulDensityMatrix n) {T : Matrix n n ℂ}
    (hT : T.IsHermitian) (P : Matrix n n ℂ) :
    ((Pᴴ*r.matrix*P)*(T*T)).trace.re=cutHSNorm ((T*Pᴴ)*CFC.sqrt r.matrix)^2 := by
  let Y := CFC.sqrt r.matrix
  have hY : Yᴴ=Y := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg r.matrix)).isHermitian.eq
  have hYY : Y*Y=r.matrix := CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg
  have hleft : ((Pᴴ*r.matrix*P)*(T*T)).trace=(r.matrix*(P*(T*T)*Pᴴ)).trace := calc
    _=(Pᴴ*(r.matrix*P*(T*T))).trace := by congr 1;noncomm_ring
    _=((r.matrix*P*(T*T))*Pᴴ).trace := Matrix.trace_mul_comm .. 
    _=_ := by congr 1;noncomm_ring
  change _=cutHSNorm (T*Pᴴ*Y)^2
  rw [hleft,cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq (T*Pᴴ*Y)),
    ←trace_conjTranspose_mul_eq_gaussianHSNormSq,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hY,hT.eq,Matrix.conjTranspose_conjTranspose,
    show (Y*(P*T))*(T*Pᴴ*Y)=Y*(P*(T*T)*Pᴴ)*Y by noncomm_ring,Matrix.trace_mul_cycle,hYY]

theorem gibbs_deficit_le_interior_commutator (r τ : FaithfulDensityMatrix (i×o))
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    (hm : exteriorPartialTrace τ.matrix=exteriorPartialTrace r.matrix) {b : ℝ} (hb : 0≤b)
    (hc : ∀X : Matrix i i ℂ, ‖X‖≤1 → let L := matrixLog r.matrix r.posDef+Q
      cutHSNorm ((L*physicalIdleEmbedding X-physicalIdleEmbedding X*L)*CFC.sqrt r.matrix)≤b) :
    umegakiEntropy r (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (1+(Fintype.card i:ℝ))*(2*(Fintype.card i:ℝ)^2*b) := by
  let L := matrixLog r.matrix r.posDef+Q
  let d := (Fintype.card i:ℝ)
  have hd : 1≤d := by dsimp only [d];exact_mod_cast Fintype.card_pos (α:=i)
  have hdpos : 0<d := zero_lt_one.trans_le hd
  let Y := CFC.sqrt r.matrix
  let T := L-exteriorAverage L
  let c := 2*d*b
  have hc₀ : 0≤c := by dsimp only [c];positivity
  let V := d⁻¹ • exteriorPartialTrace L
  have hL : L.IsHermitian := (matrixLog_isHermitian ..).add hQ
  have hT : T.IsHermitian := by
    apply hL.sub
    have hp : (exteriorPartialTrace L)ᴴ=exteriorPartialTrace L := by
      unfold exteriorPartialTrace
      rw [Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (hL.submatrix (j,·)).eq
    change (d⁻¹ • ((1:Matrix i i ℂ)⊗ₖexteriorPartialTrace L))ᴴ=_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hp]
    rfl
  have hV : L=T+(1:Matrix i i ℂ)⊗ₖV := by dsimp only [T,V,exteriorAverage,d];rw [Matrix.kronecker_smul,sub_add_cancel]
  have ht (X : Matrix i i ℂ) (hX : ‖X‖≤1) : cutHSNorm ((T*physicalIdleEmbedding X)*Y)≤c :=
    exteriorAverage_weighted_error L Y hc X hX
  have ht1 := ht 1 (by simp)
  rw [map_one,mul_one] at ht1
  have hr : (r.matrix*(T*T)).trace.re≤c^2 := by
    have hx := faithful_transport_second_moment r hT 1
    simp only [Matrix.conjTranspose_one,one_mul,mul_one] at hx
    exact hx.trans_le (pow_le_pow_left₀ (cutHSNorm_nonneg _) ht1 2)
  let P := exteriorUnit (i:=i) (o:=o)
  have hstar (j k:i) : (P j k)ᴴ=physicalIdleEmbedding (Matrix.single k j (1:ℂ)) := by
    change star (physicalIdleEmbedding (Matrix.single j k (1:ℂ)))=_
    rw [←map_star];simp [Matrix.star_eq_conjTranspose]
  have hs (j k : i) : (((P j k)ᴴ*r.matrix*P j k)*(T*T)).trace.re≤c^2 := by
    rw [faithful_transport_second_moment r hT,hstar]
    exact pow_le_pow_left₀ (cutHSNorm_nonneg _) (ht _ (interior_matrix_unit_norm_le ..)) 2
  have hsr : ((exteriorReference r).matrix*(T*T)).trace.re≤d*c^2 := by
    change ((d⁻¹ • ((1:Matrix i i ℂ)⊗ₖexteriorPartialTrace r.matrix))*(T*T)).trace.re≤_
    rw [←exteriorGram_eq_partial,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    simp only [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hs j k))
    apply (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hdpos).le).trans
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change d⁻¹*(d*(d*c^2))≤d*c^2
    rw [←mul_assoc d⁻¹,inv_mul_cancel₀ hdpos.ne',one_mul]
  have hcd : c≤d*c := le_mul_of_one_le_left hc₀ hd
  have hdc : d*c^2≤(d*c)^2 := by
    have hd2 : d≤d*d := by simpa using mul_le_mul_of_nonneg_left hd hdpos.le
    calc
      d*c^2≤(d*d)*c^2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg c)
      _=(d*c)^2 := by ring
  have h := gibbs_deficit_le_exterior_variance r τ hQ hm V T hT hV (mul_nonneg hdpos.le hc₀)
    (hr.trans (pow_le_pow_left₀ hc₀ hcd 2)) (hsr.trans hdc)
  convert h using 1
  dsimp only [d,c];ring

end TFIMCKG
