module
public import TFIMCKG.OrderedFKDyadicNativeConnectivity
public import TFIMCKG.OrderedFKDyadicExactLocalLimit

/-! Fixed-window finite graph connectivity factors through the exact
physical decoded local mark-time sets. Thus simultaneous monotone
stabilization of just the finitely many tags of a graph stabilizes all
of its finite-window intrinsic connectivity tests. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical

variable {Γ V E : Type}

theorem orderedFKDyadicCode_cell_eq_of_marksets_eq
    (isDeath : Γ→Bool) (C D : OrderedFKDyadicIndex Γ→Bool)
    (hC : OrderedFKDyadicConsistent isDeath C) (hD : OrderedFKDyadicConsistent isDeath D)
    (a : Γ)
    (eC : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (eD : ∀ n k,∀ᶠ m in atTop,D∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (hmark : orderedFKDecodedTimes isDeath C a=orderedFKDecodedTimes isDeath D a)
    (n i : ℕ) (hi : i<2^n) : C (a,n,i)=D (a,n,i) := by
  have H₁ := orderedFKCodeOccupied_iff_decoded isDeath C hC a eC n i hi
  have H₂ := orderedFKCodeOccupied_iff_decoded isDeath D hD a eD n i hi
  rw [hmark] at H₁
  have h := H₁.trans H₂.symm
  change (C (a,n,i)= !isDeath a ↔ D (a,n,i)= !isDeath a) at h
  generalize isDeath a = b at h
  generalize C (a,n,i) = c at h ⊢
  generalize D (a,n,i) = d at h ⊢
  cases b <;> cases c <;> cases d <;> simp_all

def orderedFKDyadicRestrict (f : E⊕V→Γ) (C : OrderedFKDyadicIndex Γ→Bool) :
    OrderedFKDyadicIndex (E⊕V)→Bool :=
  fun z=>C (f z.1,z.2)

theorem orderedFKDyadicCodeMeshOpen_eq_of_window_marksets
    (isDeath : Γ→Bool) (C D : OrderedFKDyadicIndex Γ→Bool)
    (hC : OrderedFKDyadicConsistent isDeath C) (hD : OrderedFKDyadicConsistent isDeath D)
    (f : E⊕V→Γ)
    (eC : ∀ a n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (eD : ∀ a n k,∀ᶠ m in atTop,D∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (hmark : ∀ a,orderedFKDecodedTimes isDeath C (f a)=orderedFKDecodedTimes isDeath D (f a))
    (n : ℕ) :
    orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n=
      orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f D) n := by
  have hbit (a : E⊕V) (j : Fin (orderedFKDyadicMeshSize n+1)) :
      C (f a,n,j.val)=D (f a,n,j.val) :=
    orderedFKDyadicCode_cell_eq_of_marksets_eq isDeath C D hC hD (f a)
      (eC a) (eD a) (hmark a) n j.val (by rw [←orderedFKDyadicMeshSize_succ]; exact j.isLt)
  funext e
  rcases e with ⟨a,j⟩|⟨a,j⟩
  · exact hbit (.inl a) j
  · exact hbit (.inr a) j

theorem orderedFKDyadicCodeEventuallyConnected_stable_of_window_marksets
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hCk : ∀ k,OrderedFKDyadicConsistent isDeath (Ck k))
    (hC : OrderedFKDyadicConsistent isDeath C) (f : E⊕V→Γ)
    (eCk : ∀ i a n k,∀ᶠ m in atTop,Ck i∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (eC : ∀ a n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (hSet : ∀ᶠ k in atTop,∀ a,
      orderedFKDecodedTimes isDeath (Ck k) (f a)=orderedFKDecodedTimes isDeath C (f a))
    (src dst : E→V) :
    ∀ᶠ k in atTop,∀ (x y : V) (t u : ℝ),
      orderedFKDyadicCodeEventuallyConnected src dst (orderedFKDyadicRestrict f (Ck k)) x y t u ↔
      orderedFKDyadicCodeEventuallyConnected src dst (orderedFKDyadicRestrict f C) x y t u := by
  filter_upwards [hSet] with k hk x y t u
  have he (n : ℕ) := orderedFKDyadicCodeMeshOpen_eq_of_window_marksets isDeath (Ck k) C
    (hCk k) hC f (eCk k) eC hk n
  unfold orderedFKDyadicCodeEventuallyConnected
  simp_rw [he]

end TFIMCKG
