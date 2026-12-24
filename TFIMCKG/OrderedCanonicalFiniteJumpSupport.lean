module
public import TFIMCKG.OrderedCanonicalUnitLeftRepresentative
public import TFIMCKG.OrderedRectActualSignedDLR
public import Mathlib.Topology.Separation.Hausdorff

/-! The actual downstream support predicate is two-sided local constancy
off a finite set of real times. Bounded rational variation controls any
finite collection of bad real times, because disjoint neighborhoods of
bad times carry disjoint differing rational pairs. The representative is
constant outside [0,1], not periodically repeated over the real line. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set Function
open scoped Classical NNReal NNRat Topology

private theorem orderedLeftLocal_bad_has_rationalMismatch
    (w : OrderedSingleRationalRod) (f : ℝ→Bool) (hLeft : OrderedWorldlineLeftRegular f)
    (hRead : ∀ q : OrderedWorldlineRationalTime,f (q.val:ℝ)=w q)
    {a b t : ℝ} (ha : 0≤a) (hb : b≤1) (hat : a<t) (htb : t<b)
    (hBad : ¬((fun u=>f u) =ᶠ[𝓝 t] fun _=>f t)) :
    ∃ p q : OrderedWorldlineRationalTime,p.val≤q.val ∧
      (p.val:ℝ)∈Ioo a b ∧ (q.val:ℝ)∈Ioo a b ∧ w p≠w q := by
  by_contra hNo
  have hPair (p q : OrderedWorldlineRationalTime) (hp : (p.val:ℝ)∈Ioo a b)
      (hq : (q.val:ℝ)∈Ioo a b) : w p=w q := by
    by_contra hne
    apply hNo
    rcases le_total p.val q.val with hpq|hqp
    · exact ⟨p,q,hpq,hp,hq,hne⟩
    · exact ⟨q,p,hqp,hq,hp,Ne.symm hne⟩
  have hNearRat (u : ℝ) (hu : u∈Ioo a b) :
      ∃ q : OrderedWorldlineRationalTime,(q.val:ℝ)∈Ioo a b ∧ f u=w q := by
    have hu₀ : 0<u := ha.trans_lt hu.1
    have hu₁ : u≤1 := hu.2.le.trans hb
    obtain ⟨k,hk,hLocal⟩ := hLeft ⟨u,⟨hu₀.le,hu₁⟩⟩ hu₀
    have hk₀ : 0≤max a k := ha.trans (le_max_left _ _)
    obtain ⟨q,hq,hqu⟩ := orderedWorldline_exists_rational_between hu₁ hk₀ (max_lt hu.1 hk)
    have hqa := (le_max_left a k).trans_lt hq
    have hqk := (le_max_right a k).trans_lt hq
    exact ⟨q,⟨hqa,hqu.trans hu.2⟩,(hLocal (q.val:ℝ) hqk hqu.le).symm.trans (hRead q)⟩
  obtain ⟨r,hr,hrt⟩ := hNearRat t ⟨hat,htb⟩
  apply hBad
  filter_upwards [Ioo_mem_nhds hat htb] with u hu
  obtain ⟨q,hq,hqu⟩ := hNearRat u hu
  exact hqu.trans ((hPair q r hq hr).trans hrt.symm)

private theorem orderedLeftLocal_interiorBad_finite
    (w : OrderedSingleRationalRod) (f : ℝ→Bool)
    (hVar : orderedRationalVariationBounded w) (hLeft : OrderedWorldlineLeftRegular f)
    (hRead : ∀ q : OrderedWorldlineRationalTime,f (q.val:ℝ)=w q) :
    {t : ℝ | t∈Ioo (0:ℝ) 1 ∧ ¬((fun u=>f u) =ᶠ[𝓝 t] fun _=>f t)}.Finite := by
  obtain ⟨B,hB⟩ := hVar
  let D := {t : ℝ | t∈Ioo (0:ℝ) 1 ∧ ¬((fun u=>f u) =ᶠ[𝓝 t] fun _=>f t)}
  by_contra hDF
  have hInf : D.Infinite := hDF
  let n := B+1
  let E := hInf.natEmbedding D
  let e (i : Fin n) : ℝ := (E i.val).val
  have he : Injective e := by
    intro i j h
    exact Fin.ext (E.injective (Subtype.ext h))
  have hD (i : Fin n) : e i∈D := (E i.val).property
  let T : Finset ℝ := Finset.univ.image e
  have hT (i : Fin n) : e i∈(T:Set ℝ) := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨U,hU,hsep⟩ := T.finite_toSet.t2_separation
  have hBox (i : Fin n) :
      ∃ a b : ℝ,0≤a ∧ b≤1 ∧ a<e i ∧ e i<b ∧ Ioo a b⊆U (e i) := by
    have hN : U (e i)∩Ioo (0:ℝ) 1∈𝓝 (e i) :=
      ((hU (e i)).2.inter isOpen_Ioo).mem_nhds ⟨(hU (e i)).1,(hD i).1⟩
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
    refine ⟨max 0 a,min 1 b,le_max_left ..,min_le_left ..,
      max_lt (hD i).1.1 ha,lt_min (hD i).1.2 hb,?_⟩
    intro y hy
    exact (hs ⟨(le_max_right 0 a).trans_lt hy.1,hy.2.trans_le (min_le_right 1 b)⟩).1
  choose a b ha hb hai hib hsub using hBox
  have hP (i : Fin n) : ∃ p q : OrderedWorldlineRationalTime,
      p.val≤q.val ∧ (p.val:ℝ)∈Ioo (a i) (b i) ∧
      (q.val:ℝ)∈Ioo (a i) (b i) ∧ w p≠w q :=
    orderedLeftLocal_bad_has_rationalMismatch w f hLeft hRead (ha i) (hb i)
      (hai i) (hib i) (hD i).2
  choose p q hpq hp hq hne using hP
  have hInside (i : Fin n) : Ico ((p i).val:ℝ) ((q i).val:ℝ)⊆U (e i) := by
    intro y hy
    exact hsub i ⟨(hp i).1.trans_le hy.1,hy.2.trans (hq i).2⟩
  have hDis : Pairwise fun i j => Disjoint (Ico ((p i).val:ℝ) ((q i).val:ℝ))
      (Ico ((p j).val:ℝ) ((q j).val:ℝ)) := by
    intro i j hij
    have hh : Disjoint (U (e i)) (U (e j)) :=
      hsep (hT i) (hT j) (fun h=>hij (he h))
    exact (hh.mono_left (hInside i)).mono_right (hInside j)
  let F : OrderedRationalFlipFamily := ⟨n,p,q,hpq,hDis⟩
  have hCount : orderedRationalFlipCount F w=n := by
    have hAll : (Finset.univ.filter (fun i : Fin n=>w (p i)≠w (q i)))=Finset.univ :=
      Finset.filter_true_of_mem (fun i _=>hne i)
    change ((Finset.univ.filter (fun i : Fin n=>w (p i)≠w (q i))).card)=n
    rw [hAll]
    simp
  have hFinal := hB F
  rw [hCount] at hFinal
  change B+1≤B at hFinal
  omega

theorem orderedCanonicalUnitLeftPath_finiteJump (X : OrderedGlobalRationalPath) (z : ℤ×ℤ)
    (hVar : orderedRationalVariationBounded (orderedGlobalRationalRod z X))
    (hRead : ∀ q : OrderedWorldlineRationalTime,
      orderedCanonicalUnitLeftPath X z (q.val:ℝ)=X (z,q)) :
    OrderedFiniteJump (fun t=>spin (orderedCanonicalUnitLeftPath X z t)) := by
  let w := orderedGlobalRationalRod z X
  let f := orderedCanonicalUnitLeftPath X z
  let D := {t : ℝ | t∈Ioo (0:ℝ) 1 ∧ ¬((fun u=>f u) =ᶠ[𝓝 t] fun _=>f t)}
  have hF : D.Finite := orderedLeftLocal_interiorBad_finite w f hVar
    (orderedCanonicalUnitLeftPath_leftRegular X z hVar) hRead
  let S := insert (0:ℝ) (insert 1 hF.toFinset)
  refine ⟨S,?_⟩
  intro t ht
  have ht₀ : t≠0 := fun h=>ht (by simp [S,h])
  have ht₁ : t≠1 := fun h=>ht (by simp [S,h])
  have hDC : t∉D := fun h=>ht (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simpa using h)))
  have hE : (fun u=>f u) =ᶠ[𝓝 t] fun _=>f t := by
    by_cases hLo : t<0
    · filter_upwards [Iio_mem_nhds hLo] with u hu
      have hu' : u∉Icc (0:ℝ) 1 := fun h=>not_le_of_gt hu h.1
      have ht' : t∉Icc (0:ℝ) 1 := fun h=>not_le_of_gt hLo h.1
      simp [f,orderedCanonicalUnitLeftPath,hu',ht']
    by_cases hHi : 1<t
    · filter_upwards [Ioi_mem_nhds hHi] with u hu
      have hu' : u∉Icc (0:ℝ) 1 := fun h=>not_le_of_gt hu h.2
      have ht' : t∉Icc (0:ℝ) 1 := fun h=>not_le_of_gt hHi h.2
      simp [f,orderedCanonicalUnitLeftPath,hu',ht']
    have hIn : t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne (le_of_not_gt hLo) (Ne.symm ht₀),
      lt_of_le_of_ne (le_of_not_gt hHi) ht₁⟩
    by_contra hh
    exact hDC ⟨hIn,hh⟩
  filter_upwards [hE] with u hu
  exact congrArg spin hu

theorem orderedLimit_canonicalUnitLeftPath_support (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    orderedPhysicalWorldlineSupport μ orderedCanonicalUnitLeftPath := by
  intro z
  filter_upwards [orderedLimit_rationalVariation_ae z wall pad g K μ hConv,
    orderedLimit_canonicalUnitLeftPath_recovers_rationals_ae z wall pad g K μ hConv] with X hV hR
  exact orderedCanonicalUnitLeftPath_finiteJump X z hV hR

theorem orderedLimit_canonicalUnitLeftPath_rationalMap (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    μ.map (fun X=>orderedWorldlineRationalRead (orderedCanonicalUnitLeftPath X))=μ := by
  have hEq : (fun X=>orderedWorldlineRationalRead (orderedCanonicalUnitLeftPath X))=ᵐ[μ] id := by
    filter_upwards [orderedLimit_canonicalUnitLeftPath_ae wall pad g K μ hConv] with X hX
    funext q
    exact (hX q.1).2.1 q.2
  rw [Measure.map_congr hEq,Measure.map_id]

end TFIMCKG
