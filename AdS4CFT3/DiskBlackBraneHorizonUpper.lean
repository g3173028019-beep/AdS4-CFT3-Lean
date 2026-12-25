import AdS4CFT3.DiskBlackBraneProjection
import AdS4CFT3.DiskBlackBraneWall

/-!
# Matching upper horizon-density coefficient

At mass m=r⁹ the comparator changes from a thin UV wall to a cap at
ray a=(r−1)/r⁴. The cap is exactly constant bulk height and contributes
at most 1/(2a²); the wall contributes at most r⁵. Endpoint work
cancels because their heights agree. The leading upper coefficient
equals the projection lower coefficient, not just its exponent.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

private theorem cap_integral {a : ℝ} (ha : 0<a) (a1 : a≤1) :
    (∫ t in a..1, (1:ℝ)/t^3) = 1/(2*a^2)-1/2 := by
  have C : ContinuousOn (fun t:ℝ=> -1/(2*t^2)) (Icc a 1) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun t ht=>mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 (ha.trans_le ht.1).ne'))
  have D (t : ℝ) (ht : t∈Ioo a 1) : HasDerivAt (fun t:ℝ=> -1/(2*t^2)) (1/t^3) t := by
    apply ((hasDerivAt_const t (-1:ℝ)).fun_div (((hasDerivAt_id' t).fun_pow 2).const_mul 2)
      (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 (ha.trans ht.1).ne'))).congr_deriv
    field_simp [(ha.trans ht.1).ne'] <;> ring
  have I : IntervalIntegrable (fun t:ℝ=>1/t^3) volume a 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le a1]
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun t ht=>pow_ne_zero 3 (ha.trans_le ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a1 C D I]
  ring

/-- General wall/cap bound, before specializing the layer thickness. -/
theorem wall_cap_bound {c scale a : ℝ} (hc : 1<c) (sp : 0<scale) (a0 : 0<a) (a1 : a<1)
    (ac : a≤1/c) (sa : scale*a≤1) (X : scale^3*a^3≤1-1/c)
    {u p : ℝ→ℝ} (s : Extremal (scale^3) u p) :
    excessArea (scale^3) u p ≤ (c^2+c*scale^2)*a + 1/(2*a^2)-1/2 := by
  let m := scale^3
  let V := wallU c m
  let Q := wallP c m
  let B := c^2+c*scale^2
  have hm : 0<m := pow_pos sp 3
  have cp := zero_lt_one.trans hc
  have lS : ∀ t∈Ioo (0:ℝ) a, ∃ q, HasDerivAt V q t ∧
      firstVariation t (load m t (u t)) (p t) (V t-u t) (q-p t) ≤ B-excessDensity m u p t := by
    intro t ht
    have I : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans a1⟩
    have XT := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 3) hm.le).trans X
    have ST := (mul_le_mul_of_nonneg_left ht.2.le sp.le).trans sa
    have AT := ht.2.le.trans ac
    have S := wall_sector hc sp I AT XT
    have U := sector_tangent_le (extremal_in_sector s hm.le I) S hm I
    have W := wall_density_bound hc sp I AT ST XT
    have D := excess_difference m u p V Q t
    refine ⟨Q t,wall_d c m t,?_⟩
    change firstVariation t (load m t (u t)) (p t) (V t-u t) (Q t-p t) ≤
      lagrangian t (load m t (V t)) (Q t)-lagrangian t (load m t (u t)) (p t) at U
    change excessDensity m V Q t≤B at W
    linarith
  have L := calibrated_piece (v:=V) (d:=fun _=>B) s hm le_rfl a0.le a1.le
    (fun t _=>(wall_d c m t).continuousAt.continuousWithinAt) continuousOn_const lS
  let cap := capU a (V a)
  have ex : load m a (V a)<1 := (wall_load_upper cp.le hm.le a0.le).trans_lt
    (X.trans_lt (by linarith [one_div_pos.mpr cp]))
  have rS : ∀ t∈Ioo a 1, ∃ q, HasDerivAt cap q t ∧
      firstVariation t (load m t (u t)) (p t) (cap t-u t) (q-p t) ≤ 1/t^3-excessDensity m u p t := by
    intro t ht
    have I : t∈Ioo (0:ℝ) 1 := ⟨a0.trans ht.1,ht.2⟩
    have K : load m t (cap t)<1 := by
      change load m t (capU a (V a) t)<1
      rw [cap_load a0 I.1]; exact ex
    have H := cap_tangent (extremal_in_sector s hm.le I) hm I K
    refine ⟨-1/t,cap_d _ _ _ I.1,?_⟩
    have E : lagrangian t (load m t (u t)) (p t)=excessDensity m u p t+1/t^2 := by
      unfold excessDensity lagrangian; ring
    rw [E] at H
    linarith [one_div_nonneg.mpr (sq_nonneg t)]
  have G := calibrated_piece (v:=cap) (d:=fun t:ℝ=>1/t^3) s hm a0.le a1.le le_rfl
    (fun t ht=>(cap_d _ _ _ (a0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (continuousOn_const.div (continuousOn_id.pow 3) (fun t h=>pow_ne_zero 3 (a0.trans_le h.1).ne')) rS
  have matchH : cap a=V a := by unfold cap capU; ring
  have v0 : V 0=0 := by simp [V,wallU]
  have f1 : closedFlux m u p 1=0 := by simp [closedFlux,radialFlux,axis_momentum]
  have e0 : partialArea m u p 0=0 := by simp [partialArea]
  rw [cap_integral a0 a1.le,f1,matchH] at G
  rw [v0,s.anchored,e0,intervalIntegral.integral_const] at L
  change partialArea m u p 1 ≤ _
  simp only [sub_zero,zero_sub,zero_mul,smul_eq_mul,mul_zero,sub_self,add_zero] at G L
  dsimp only [B] at L
  linarith [mul_comm a (c^2+c*scale^2)]

theorem horizon_coefficient_upper {r : ℝ} (hr : 2≤r) {u p : ℝ→ℝ}
    (s : Extremal ((r^3)^3) u p) : excessArea ((r^3)^3) u p ≤ r^6/2+4*r^5 := by
  let a := (r-1)/r^4
  have rp : 0<r := by linarith
  have r1 : 1<r := by linarith
  have a0 : 0<a := div_pos (sub_pos.mpr r1) (pow_pos rp _)
  have scale : r^3*a=1-1/r := by unfold a; field_simp [rp.ne'] <;> ring
  have sa : r^3*a≤1 := by rw [scale]; linarith [one_div_pos.mpr rp]
  have la : a≤1/r^3 := (le_div_iff₀ (pow_pos rp _)).mpr (by linarith [mul_comm a (r^3)])
  have r3 : r≤r^3 := by nlinarith [mul_nonneg rp.le (sub_nonneg.mpr (one_le_pow₀ r1.le (n:=2)))]
  have ac := la.trans (one_div_le_one_div_of_le rp r3)
  have a1 : a<1 := ac.trans_lt ((div_lt_iff₀ rp).mpr (by linarith))
  have S0 := mul_pos (pow_pos rp 3) a0
  have X : (r^3)^3*a^3≤1-1/r := by
    calc
      _ = (r^3*a)^3 := by ring
      _ ≤ (r^3*a)*1 := by nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) S0.le sa) S0.le]
      _ = _ := by simpa using scale
  have H := wall_cap_bound r1 (pow_pos rp 3) a0 a1 ac sa X s
  have B : (r^2+r*(r^3)^2)*a ≤ r^5 := by
    have M := mul_le_mul_of_nonneg_left la (by positivity : 0≤r^2+r*(r^3)^2)
    have alg : (r^2+r*(r^3)^2)*(1/r^3) = 1/r+r^4 := by field_simp [rp.ne'] <;> ring
    rw [alg] at M
    have inv : 1/r≤1 := (div_le_iff₀ rp).mpr (by linarith)
    have pw := one_le_pow₀ r1.le (n:=4)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (pow_nonneg rp.le 4)]
  have C : 1/(2*a^2) ≤ r^6/2+3*r^5 := by
    rw [show 1/(2*a^2)=r^8/(2*(r-1)^2) by unfold a; field_simp [rp.ne',(sub_pos.mpr r1).ne'] <;> ring]
    apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr r1)))).mpr
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg rp.le 5) (by linarith : 0≤4*r-3)) (sub_nonneg.mpr hr)]
  linarith

#print axioms wall_cap_bound
#print axioms horizon_coefficient_upper
end AdS4CFT3.DiskThermal.BlackBrane
