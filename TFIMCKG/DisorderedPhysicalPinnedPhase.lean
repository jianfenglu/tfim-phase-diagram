module
public import TFIMCKG.DisorderedPhysicalPathDecay
public import TFIMCKG.DisorderedPhysicalPinBudget
public import TFIMCKG.DisorderedBGAnyMesh
/-! Final fixed-volume mesh theorem for Supplement Lemma 2.3. Only
the two named static external statements are assumed: a longitudinal
covariance comparison (DSS) and the enclosing free-box BG envelope.
Pinned and exterior signs may vary arbitrarily along imaginary time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E P S : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype P] [Fintype S]
variable {m : ℕ} [NeZero m]
private local instance (n : ℕ) : NeZero (m*(n+1)) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

set_option maxHeartbeats 500000 in
theorem disorderedPhysicalPinnedPath_eventual (L R : ℕ) (b : Boundary) (x : V)
    (src dst : E→V) (pinnedSite : P→V) (collarSite : S→V)
    (a : V↪Site R) (e : E↪{z // z∈bonds R b})
    (he : ∀ z,
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1))
    (hS : Fintype.card S≤16*(L+1))
    (hDegree : (Finset.univ.filter (fun b : E=>(src b=x ∧ dst b≠x)∨(dst b=x ∧ src b≠x))).card+
      (Finset.univ.filter (fun p : P=>pinnedSite p=x)).card+
      (Finset.univ.filter (fun s : S=>collarSite s=x)).card≤4)
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hM : m=disorderedGridChoice L ξ)
    (hBG : ∀ z : S, ∀ u∈Set.Icc (0:ℝ) 1,
      tfimCriticalTraceCorrelation R b K g (a x) (a (collarSite z)) u≤C*Real.exp (-(L:ℝ)/ξ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀≤m*(n+1) →
      let N := m*(n+1)
      let δ := g/((m:ℝ)*(n+1))
      let q := K/((m:ℝ)*(n+1))
      let J : E→ℝ := fun _=>q
      DisorderedDSSInput (disorderedTrotterSource (N:=N) src) (disorderedTrotterTarget dst)
        (disorderedTrotterCoupling J δ) →
      ∀ (fixed : Fin N→P→Bool) (outer₁ outer₂ : Fin N→S→Bool)
        (F : (Fin N→Bool)→ℝ), (∀ v,|F v|≤1) →
        let H (outer : Fin N→S→Bool) (i : Fin N×V) :=
          disorderedSignedSpatialField pinnedSite q fixed i+disorderedSignedSpatialField collarSite q outer i
        |disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst J δ (H outer₁)))
          (F ∘ disorderedCenterProject x) -
         disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst J δ (H outer₂)))
          (F ∘ disorderedCenterProject x)| ≤
        (2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*Real.exp (-(L:ℝ)/(3*ξ)) := by
  let B₀ := C*Real.exp (-(L:ℝ)/ξ)
  have hB₀ : 0<B₀ := mul_pos hC (Real.exp_pos _)
  obtain ⟨N₀,hN₀⟩ := disorderedBG_all_large_mesh R b K g hK hg src dst a e he x collarSite B₀ hBG B₀ hB₀
  refine ⟨N₀,?_⟩
  intro n hn N δ q J hDSS fixed out₁ out₂ F hF H
  let Y (z : Fin N×S) := (z.1,collarSite z.2)
  let hp := disorderedSignedSpatialField pinnedSite q fixed
  have hm : 0<(m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hq : 0≤q := by dsimp [q]; positivity
  have hb (outer : Fin N→S→Bool) (i : Fin N×V) :=
    disorderedSignedSpatialField_bracket collarSite q hq outer hp i
  have hfield (outer : Fin N→S→Bool) (env) (t : Fin N) :
      |disorderedCenterLocalField x env src dst J (H outer) t|≤K*4/((m:ℝ)*(n+1)) := by
    have hh := disorderedCenterSignedField_four x env src dst pinnedSite collarSite q hq fixed outer t hDegree
    dsimp only [q] at hh
    exact hh.trans_eq (by ring)
  have hCorr (τ : Fin m) (i : Fin N×S) :
      disorderedIsingZeroTwoPoint (disorderedTrotterSource (N:=N) src) (disorderedTrotterTarget dst)
        (disorderedTrotterCoupling J δ) (disorderedTimeIndex τ (0:Fin (n+1)),x) (Y i)≤
          (2*C)*Real.exp (-(L:ℝ)/ξ) := by
    have hh := hN₀ N hn i.2 (disorderedTimeIndex τ (0:Fin (n+1))) i.1
    dsimp only [N] at hh
    push_cast at hh
    exact hh.trans_eq (by dsimp [B₀]; ring)
  exact disorderedPhysicalWholePath_exponential n hM x src dst J (fun _=>hq) K g (2*C)
    hK hg (by positivity) hξ hS hp Y (H out₁) (H out₂)
    (fun i=>(hb out₁ i).1) (fun i=>(hb out₂ i).1) (fun i=>(hb out₁ i).2)
    (fun i=>(hb out₂ i).2) (hfield out₁) (hfield out₂) hDSS hCorr F hF
end TFIMCKG
