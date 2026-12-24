module
public import TFIMCKG.DisorderedSafeSiteUniformMesh
/-! Transfer the physical pinned-path estimate to the exact mesh size
M+1 used by the original Gibbs transfer. No cast of a complex Gibbs
law or change of mesh is made: only the presentation of its cardinal
parameter changes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E P S : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype P] [Fintype S]

def DisorderedPinnedComparison (x : V) (src dst : E→V) (pin : P→V) (collar : S→V)
    (K g bound : ℝ) (N : ℕ) : Prop :=
  ∀ (_ : NeZero N),
    let J : E→ℝ := fun _=>K/(N:ℝ)
    let δ := g/(N:ℝ)
    ∀ (fixed : Fin N→P→Bool) (o₁ o₂ : Fin N→S→Bool)
      (F : (Fin N→Bool)→ℝ),(∀ a,|F a|≤1) →
      let H (o : Fin N→S→Bool) (i : Fin N×V) :=
        disorderedSignedSpatialField pin (K/(N:ℝ)) fixed i+
        disorderedSignedSpatialField collar (K/(N:ℝ)) o i
      |disorderedLawMean (disorderedSpinNormalized
        (disorderedPhysicalTrotterWeight src dst J δ (H o₁))) (fun s=>F (fun j=>s (j,x)))-
       disorderedLawMean (disorderedSpinNormalized
        (disorderedPhysicalTrotterWeight src dst J δ (H o₂))) (fun s=>F (fun j=>s (j,x)))|≤bound

theorem disorderedPinnedComparison_originalMesh (x : V) (src dst : E→V)
    (pin : P→V) (collar : S→V) (K g bound : ℝ) (N M : ℕ) (hn : M+1=N)
    (hN : DisorderedPinnedComparison x src dst pin collar K g bound N) :
    let t := ((M:ℝ)+1)⁻¹
    ∀ (fixed : Fin (M+1)→P→Bool) (o₁ o₂ : Fin (M+1)→S→Bool)
      (F : (Fin (M+1)→Bool)→ℝ),(∀ a,|F a|≤1) →
      let H (o : Fin (M+1)→S→Bool) (i : Fin (M+1)×V) :=
        disorderedSignedSpatialField pin (t*K) fixed i+
        disorderedSignedSpatialField collar (t*K) o i
      |disorderedLawMean (disorderedSpinNormalized
        (disorderedPhysicalTrotterWeight src dst (fun _=>t*K) (t*g) (H o₁)))
        (fun s=>F (fun j=>s (j,x)))-
       disorderedLawMean (disorderedSpinNormalized
        (disorderedPhysicalTrotterWeight src dst (fun _=>t*K) (t*g) (H o₂)))
        (fun s=>F (fun j=>s (j,x)))|≤bound := by
  intro t fixed o₁ o₂ F hF H
  have hM : DisorderedPinnedComparison x src dst pin collar K g bound (M+1) :=
    hn.symm ▸ hN
  have hh := hM inferInstance fixed o₁ o₂ F hF
  have hK : K/((M+1 : ℕ):ℝ)=t*K := by simp [t,div_eq_mul_inv,mul_comm]
  have hg : g/((M+1 : ℕ):ℝ)=t*g := by simp [t,div_eq_mul_inv,mul_comm]
  simpa only [hK,hg] using hh

variable [Nonempty V]
variable {m : ℕ} [NeZero m]
private local instance (n : ℕ) : NeZero (m*(n+1)) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

set_option maxHeartbeats 500000 in
theorem disorderedPinnedComparison_eventually (L R : ℕ) (b : Boundary) (x : V)
    (src dst : E→V) (pin : P→V) (collar : S→V)
    (a : V↪Site R) (e : E↪{z // z∈bonds R b})
    (he : ∀ z,
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1))
    (hS : Fintype.card S≤16*(L+1))
    (hDegree : (Finset.univ.filter (fun b : E=>(src b=x ∧ dst b≠x)∨(dst b=x ∧ src b≠x))).card+
      (Finset.univ.filter (fun p : P=>pin p=x)).card+
      (Finset.univ.filter (fun s : S=>collar s=x)).card≤4)
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hM : m=disorderedGridChoice L ξ)
    (hBG : ∀ z : S, ∀ u∈Set.Icc (0:ℝ) 1,
      tfimCriticalTraceCorrelation R b K g (a x) (a (collar z)) u≤C*Real.exp (-(L:ℝ)/ξ))
    (hDSS : ∀ n : ℕ,
      DisorderedDSSInput (disorderedTrotterSource (N:=m*(n+1)) src) (disorderedTrotterTarget dst)
        (disorderedTrotterCoupling (fun _=>K/((m:ℝ)*(n+1))) (g/((m:ℝ)*(n+1))))) :
    ∃ N₀ : ℕ, ∀ n : ℕ,N₀≤m*(n+1) →
      DisorderedPinnedComparison x src dst pin collar K g
        ((2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*
          Real.exp (-(L:ℝ)/(3*ξ))) (m*(n+1)) := by
  obtain ⟨N₀,hN₀⟩ := disorderedPhysicalPinnedPath_eventual L R b x src dst pin collar
    a e he hS hDegree K g C ξ hK hg hC hξ hM hBG
  refine ⟨N₀,?_⟩
  intro n hn
  unfold DisorderedPinnedComparison
  intro nz J δ fixed o₁ o₂ F hF H
  have h := hN₀ n hn (hDSS n) fixed o₁ o₂ F hF
  dsimp only at h
  dsimp [J,δ,H]
  push_cast
  exact h

end TFIMCKG
