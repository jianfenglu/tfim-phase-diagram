module
public import TFIMCKG.FiniteFKAssociation
import all TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! Finite ferromagnetic random-cluster change of coupling via a third
physical coupling.  Unlike a worst-case likelihood ratio, its cost is
uniform under refinement of the spatial time mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

private theorem wind_open_nonneg {a : ℝ} (ha : 0≤a) : 0≤1-Real.exp (-a) := by
  rw [sub_nonneg,←Real.exp_zero,Real.exp_le_exp]; linarith

private theorem wind_open_geom {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hgeom : b^2=a*c) : (1-Real.exp (-b))^2 ≤
       Real.exp (c-b)*((1-Real.exp (-a))*(1-Real.exp (-c))) := by
  have hb:=ha.trans_le hab
  have hc:=hb.trans_le hbc
  have h1:= convexOn_exp.secant_mono (a:=(0:ℝ)) (x:= -b) (y:= -a)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (neg_ne_zero.mpr hb.ne')
    (neg_ne_zero.mpr ha.ne') (neg_le_neg hab)
  rw [Real.exp_zero,sub_zero,sub_zero,div_neg,div_neg,←neg_div,←neg_div,neg_sub,neg_sub] at h1
  have h1':= (div_le_div_iff₀ hb ha).mp h1
  have h2:= convexOn_exp.secant_mono (a:=(0:ℝ)) (x:=b) (y:=c)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hb.ne' hc.ne' hbc
  rw [Real.exp_zero,sub_zero,sub_zero] at h2
  have h2':=mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hb hc).mp h2) (Real.exp_pos (-b)).le
  have he (u : ℝ) : Real.exp (-b)*(Real.exp u-1)=Real.exp (u-b)*(1-Real.exp (-u)) := by
    rw [mul_sub,mul_one,mul_sub,mul_one,←Real.exp_add,←Real.exp_add]
    congr 2 <;> ring
  rw [←mul_assoc,←mul_assoc,he,he,sub_self,Real.exp_zero,one_mul] at h2'
  have hh:=mul_le_mul h1' h2' (mul_nonneg (wind_open_nonneg hb.le) hc.le)
    (mul_nonneg (wind_open_nonneg ha.le) hb.le)
  apply le_of_mul_le_mul_left (a:=b^2) _ (sq_pos_of_pos hb)
  calc
    _ = ((1-Real.exp (-b))*a)*((1-Real.exp (-b))*c) := by rw [hgeom]; ring
    _ ≤ _ := hh
    _ = _ := by ring

private def windBit (j : ℝ) (x : Bool) : ℝ := if x then 1-Real.exp (-2*j) else Real.exp (-2*j)
private theorem windBit_nonneg {j : ℝ} (hj : 0≤j) (x : Bool) : 0≤windBit j x := by
  cases x
  · exact (Real.exp_pos _).le
  · simpa only [windBit,ite_true,neg_mul] using wind_open_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) hj)

private theorem windBit_geom {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c)
    (hgeom : b^2=a*c) (t : Bool) : (windBit b t)^2 ≤
      Real.exp (2*(c-b))*(windBit a t*windBit c t) := by
  cases t
  · simp only [windBit,Bool.false_eq_true,ite_false,pow_two,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  · simp only [windBit,ite_true]
    rcases ha.eq_or_lt with h|h
    · rw [←h,zero_mul] at hgeom
      have hb := (sq_eq_zero_iff).mp hgeom
      rw [hb];simp [←h]
    · have h0:=wind_open_geom (a:=2*a) (b:=2*b) (c:=2*c) (by positivity) (by linarith) (by linarith)
        (by nlinarith only [hgeom])
      simpa only [←neg_mul,mul_sub] using h0

variable {V E : Type*} [Fintype V] [Fintype E]

theorem window_fkMarginal_geometric (src dst : E→V) (P J Q : E→ℝ) (hP : ∀e,0≤P e)
    (hPJ : ∀e,P e≤J e) (hJQ : ∀e,J e≤Q e) (hgeom : ∀e,(J e)^2=P e*Q e) (a : E→Bool) :
    (fkFreeBondMarginal src dst J a)^2 ≤ Real.exp (∑ e,2*(Q e-J e)) *
      (fkFreeBondMarginal src dst P a * fkFreeBondMarginal src dst Q a) := by
  let k : ℝ := (2:ℝ)^Fintype.card (Quotient (fkClusterSetoid src dst a))
  simp only [fkFreeBondMarginal,fkFreeBondWeight_eq_two_pow_clusters]
  change (k*∏ e,windBit (J e) (a e))^2≤_*((k*∏ e,windBit (P e) (a e))*(k*∏ e,windBit (Q e) (a e)))
  have h:=Finset.prod_le_prod₀ (s:=(Finset.univ:Finset E)) (fun e _=>sq_nonneg (windBit (J e) (a e)))
    (fun e _=>windBit_geom (hP e) (hPJ e) (hJQ e) (hgeom e) (a e))
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_mul_distrib,←Real.exp_sum] at h
  have hk:=mul_le_mul_of_nonneg_left h (sq_nonneg k)
  calc
    _ = k^2*(∏ e,windBit (J e) (a e))^2 := mul_pow _ _ _
    _ ≤ _ := hk
    _ = _ := by ring

omit [Fintype V] in
private theorem wind_sum_spin (src dst : E→V) (J : E→ℝ) (s : V→Bool) :
    (∑ a : E→Bool,fkJointWeight src dst J a s) =
      ∏ e,if s (src e)=s (dst e) then 1 else Real.exp (-2*J e) := by
  simp_rw [fkJointWeight_product]
  let f (e : E) (o : Bool) : ℝ := if o then (if s (src e)=s (dst e) then 1-Real.exp (-2*J e) else 0) else Real.exp (-2*J e)
  change (∑ a : E→Bool, ∏ e,f e (a e))=_
  rw [show (∑ a : E→Bool,∏ e,f e (a e)) = ∏e,∑ o : Bool,f e o by
    simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ:Finset Bool) f]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he:s (src e)=s (dst e) <;> simp [f,he]

theorem window_fkPartition_seesaw (src dst : E→V) (P J : E→ℝ) (hPJ : ∀e,P e≤J e) :
    fkFreePartition src dst J ≤ fkFreePartition src dst P ∧
    fkFreePartition src dst P ≤ Real.exp (∑e,2*(J e-P e))*fkFreePartition src dst J := by
  simp only [fkFreePartition,fkFreeBondMarginal,Finset.sum_comm (s:=(Finset.univ:Finset (E→Bool))) (t:=(Finset.univ:Finset (V→Bool))),
    wind_sum_spin,Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
  constructor
  · apply Finset.sum_le_sum;intro s _
    apply Finset.prod_le_prod₀
    · intro e _; split <;> positivity
    · intro e _; by_cases he:s (src e)=s (dst e) <;> simp [he]; linarith [hPJ e]
  · apply Finset.sum_le_sum;intro s _
    apply Finset.prod_le_prod₀
    · intro e _; split <;> positivity
    · intro e _; by_cases he:s (src e)=s (dst e)
      · simp [he]; linarith [hPJ e]
      · simp only [he,ite_false,←Real.exp_add]; exact Real.exp_le_exp.mpr (by ring_nf; rfl)

/-- A quantitative reverse comparison for every event (or [0,1]-valued
observable), not just an increasing one. No pointwise likelihood ratio,
minimum probability or crossing-size prefactor enters. -/
theorem window_fkAverage_geometric (src dst : E→V) (P J Q : E→ℝ) (hP : ∀e,0≤P e)
    (hPJ : ∀e,P e≤J e) (hJQ : ∀e,J e≤Q e) (hgeom : ∀e,(J e)^2=P e*Q e)
    (f : (E→Bool)→ℝ) (hf : ∀w,0≤f w) (h1 : ∀w,f w≤1) :
    (fkFreeAverage src dst J f)^2 ≤ Real.exp (∑ e,2*(Q e-P e))*fkFreeAverage src dst P f := by
  let w (R : E→ℝ):=fkFreeBondMarginal src dst R
  let Z (R : E→ℝ):=fkFreePartition src dst R
  let U (R : E→ℝ):=∑ a,w R a*f a
  let G:=Real.exp (∑ e,2*(Q e-J e))
  let H:=Real.exp (∑ e,2*(J e-P e))
  have hJ (e:E):0≤J e := (hP e).trans (hPJ e)
  have hQ (e:E):0≤Q e := (hJ e).trans (hJQ e)
  have hp:=fkFreeBondMarginal_nonneg src dst P hP
  have hq:=fkFreeBondMarginal_nonneg src dst Q hQ
  have hZP : 0<Z P := fkFreePartition_pos src dst P hP
  have hZJ : 0<Z J := fkFreePartition_pos src dst J hJ
  have huP : 0≤U P := Finset.sum_nonneg (fun a _=>mul_nonneg (hp a) (hf a))
  have hG : 0<G := Real.exp_pos _
  have hH : 0<H := Real.exp_pos _
  have ha (a:E→Bool) : (w J a*f a)^2 ≤ (w P a*f a)*(G*(w Q a*f a)) := by
    rw [mul_pow]
    have hh:=mul_le_mul_of_nonneg_right (window_fkMarginal_geometric src dst P J Q hP hPJ hJQ hgeom a) (sq_nonneg (f a))
    change (w J a)^2 * (f a)^2≤_;exact hh.trans_eq (by dsimp [G,w]; ring)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (E→Bool))
    (fun a _ => mul_nonneg (hp a) (hf a)) (fun a _=>mul_nonneg hG.le (mul_nonneg (hq a) (hf a))) (fun a _=>ha a)
  rw [←Finset.mul_sum] at hc
  change (U J)^2≤U P*(G*U Q) at hc
  have huQ : U Q≤Z Q := Finset.sum_le_sum (fun a _=>by simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 a) (hq a))
  have hzQ : Z Q≤Z J := (window_fkPartition_seesaw src dst J Q hJQ).1
  have hzP : Z P≤H*Z J := (window_fkPartition_seesaw src dst P J hPJ).2
  have hprod : G*H=Real.exp (∑ e,2*(Q e-P e)) := by
    dsimp [G,H];rw [←Real.exp_add,←Finset.sum_add_distrib];congr 1;apply Finset.sum_congr rfl;intro i _;ring
  change (U J/Z J)^2≤_* (U P/Z P)
  rw [←hprod,div_pow,←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hZJ) hZP]
  calc
    _ ≤ (U P*(G*Z J))*(H*Z J) := mul_le_mul
      (hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huQ.trans hzQ) hG.le) huP))
      hzP hZP.le (by positivity)
    _ = _ := by ring

end TFIMCKG

