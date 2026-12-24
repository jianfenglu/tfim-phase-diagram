module
public import TFIMCKG.CriticalFKImaginaryTime
public import Mathlib.Topology.Sequences
/-! A macroscopic zero-field BG envelope controls every time slice of a
sufficiently fine fixed-volume Trotter mesh. The proof is compactness in
physical imaginary time, not a hidden uniform-in-volume Trotter rate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped Topology Matrix Matrix.Norms.Operator Classical

private theorem disorderedApproxTime_le (u : ℝ) (hu : u≤1) (n : ℕ) :
    criticalRightMeshTime (n+1) u ≤ n+1 := by
  have hceil : ⌈((n+1 : ℕ) : ℝ) * u⌉₊ ≤ n+1 :=
    Nat.ceil_le.2 (mul_le_of_le_one_right (by positivity) hu)
  unfold criticalRightMeshTime
  omega

theorem disorderedFKMeshCorrelation_subseq (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (x y : Site L) (N : ℕ→ℕ) (hN : StrictMono N) (j : ∀ k,Fin (N k+1))
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ht : Tendsto (fun k => ((j k).val:ℝ)*((N k:ℝ)+1)⁻¹) atTop (𝓝 u)) :
    Tendsto (fun k=>fkCriticalMeshCorrelation L (N k) b K g x y (j k))
      atTop (𝓝 (tfimCriticalTraceCorrelation L b K g x y u)) := by
  let ext (n : ℕ) : ℕ :=
    if h : ∃ k,N k=n then (j h.choose).val else criticalRightMeshTime (n+1) u
  have hExt (k : ℕ) : ext (N k)=(j k).val := by
    have h : ∃ i,N i=N k := ⟨k,rfl⟩
    unfold ext
    rw [dite_eq_left h, hN.injective h.choose_spec]
  have hBound (n : ℕ) : ext n≤n+1 := by
    unfold ext
    split
    · rename_i hn
      exact (j hn.choose).isLt.le.trans_eq (congrArg (fun k=>k+1) hn.choose_spec)
    · exact disorderedApproxTime_le u hu.2 n
  have hExtLim : Tendsto (fun n=>((ext n):ℝ)*((n:ℝ)+1)⁻¹) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop] at ht ⊢
    have hf := criticalRightMeshTime_tendsto hu.1
    rw [Metric.tendsto_atTop] at hf
    intro ε hε
    obtain ⟨k,hk⟩ := ht ε hε
    obtain ⟨n,hn⟩ := hf ε hε
    refine ⟨max (N k) n,fun r hr=>?_⟩
    by_cases he : ∃ i,N i=r
    · have hi : k≤he.choose := hN.le_iff_le.mp ((le_max_left _ _).trans (by simpa [he.choose_spec] using hr))
      have hh := hk he.choose hi
      simpa only [ext,dite_eq_left he,he.choose_spec] using hh
    · simpa only [ext,dite_eq_right he] using hn r ((le_max_right _ _).trans hr)
  have ht' := tfimTrotter_twoInsertionTrace_tendsto L b K g (pauliZ x) (pauliZ y)
    ext u hBound hExtLim
  apply (ht'.comp hN.tendsto_atTop).congr
  intro k
  rw [Function.comp_apply,hExt,fkCriticalMeshCorrelation_eq_trace L _ b K g hg]

theorem disorderedBG_eventual_finite_mesh (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (x y : Site L) (B : ℝ)
    (hBG : ∀ u ∈ Set.Icc (0:ℝ) 1,tfimCriticalTraceCorrelation L b K g x y u≤B)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (n+1),fkCriticalMeshCorrelation L n b K g x y j≤B+ε := by
  by_contra! h
  obtain ⟨N,hN,hNbad⟩ := extraction_of_frequently_atTop h
  choose j hj using hNbad
  let τ (k : ℕ) : ℝ := ((j k).val:ℝ)*((N k:ℝ)+1)⁻¹
  have hτ (k) : τ k ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · dsimp [τ]; positivity
    · dsimp [τ]
      rw [←div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast (j k).isLt.le
  obtain ⟨u,hu,φ,hφ,hT⟩ := isCompact_Icc.isSeqCompact hτ
  let jφ (k : ℕ) : Fin ((N ∘ φ) k+1) := j (φ k)
  have hf := disorderedFKMeshCorrelation_subseq L b K g hg x y (N ∘ φ) (hN.comp hφ)
    jφ u hu hT
  have hEventually := hf.eventually_lt_const (show tfimCriticalTraceCorrelation L b K g x y u < B+ε by
    linarith [hBG u hu])
  obtain ⟨k,hk⟩ := hEventually.exists
  exact (not_lt_of_ge (hj (φ k)).le) hk

end TFIMCKG
