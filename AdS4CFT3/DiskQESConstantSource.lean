import AdS4CFT3.DiskQESJacobiGreen

/-!
# Closed AdS₄ shape response and susceptibility for a constant entropy source

If the entropy shape gradient is constant in this normal graph chart,
the center shift in the log-radius is −j(log 2−1/2) per 4G/L².
This is a response to specified shape data, not a claim that every
bulk quantum field or state has constant entropy gradient. We also
integrate the radial Jacobi energy exactly and prove its strict sign.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def constantShape (j t : ℝ) := -j*(t^2/2-t+log (1+t))
def susceptIntegrand (t : ℝ) := t^2*(1-t)/(1+t)
def susceptibility := 2*log 2-4/3
def susceptPrimitive (t : ℝ) := -t^3/3+t^2-2*t+2*log (1+t)

theorem constant_slope (j : ℝ) {t : ℝ} (T : 0≤t) :
    slope (fun _=>j) t= -j*t^2/(1+t) := by
  simp [slope,regularKernel,tailMean,max_eq_right T]; ring

theorem closed_shape_d (j : ℝ) {t : ℝ} (T : 0≤t) :
    HasDerivAt (constantShape j) (slope (fun _=>j) t) t := by
  have D:=hasDerivAt_id' t
  have L : HasDerivAt (fun x:ℝ=>log (1+x)) (1/(1+t)) t := by
    simpa using (D.const_add 1).log (by dsimp; linarith)
  apply ((((D.fun_pow 2).div_const 2 |>.fun_sub D).fun_add L).const_mul (-j)).congr_deriv
  rw [constant_slope j T]; field_simp [(by linarith : 1+t≠0)]; ring

theorem constant_solution (j : ℝ) {t : ℝ} (T : 0≤t) : displacement (fun _=>j) t=constantShape j t := by
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t)
    (fun x X=>closed_shape_d j (by rw [uIcc_of_le T] at X; exact X.1))
    ((slope_regular (continuous_const (y:=j))).intervalIntegrable _ _)
  simpa [displacement,constantShape] using F

theorem core_shift (j : ℝ) : displacement (fun _=>j) 1= -j*(log 2-1/2) := by
  rw [constant_solution j zero_le_one]; unfold constantShape
  norm_num <;> ring <;> simp

theorem shape_near_conformal_edge (j : ℝ) :
    Tendsto (fun t:ℝ=>slope (fun _=>j) t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-j)) := by
  have C : ContinuousAt (fun t:ℝ=> -j/(1+t)) 0 := by fun_prop (disch:=norm_num)
  have L:=C.continuousWithinAt (s:=Ioi (0:ℝ)); have Z : -j/(1+(0:ℝ))= -j := by ring
  rw [←Z]; apply L.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t T
  change 0<t at T
  rw [constant_slope j T.le]; field_simp [T.ne',(by linarith : 1+t≠0)] <;> ring

theorem energy_density (j : ℝ) {t : ℝ} (T : 0≤t) :
    radialWeight t*(slope (fun _=>j) t)^2=j^2*susceptIntegrand t := by
  by_cases Z : t=0
  · subst t; simp [radialWeight,susceptIntegrand,slopes_at_ends]
  · rw [constant_slope j T]; unfold radialWeight susceptIntegrand ang
    field_simp [Z,(by linarith : 1+t≠0)]; ring

theorem susceptibility_d {t : ℝ} (T : 0≤t) :
    HasDerivAt susceptPrimitive (susceptIntegrand t) t := by
  have D:=hasDerivAt_id' t
  have L : HasDerivAt (fun x:ℝ=>log (1+x)) (1/(1+t)) t := by
    simpa using (D.const_add 1).log (by dsimp; linarith)
  apply (((((D.fun_pow 3).neg.div_const 3).fun_add (D.fun_pow 2)).fun_sub (D.const_mul 2)).fun_add (L.const_mul 2)).congr_deriv
  unfold susceptIntegrand; field_simp [(by linarith : 1+t≠0)]; ring

theorem susceptibility_value : (∫t in (0:ℝ)..1,susceptIntegrand t)=susceptibility := by
  have C : ContinuousOn susceptIntegrand (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; intro t T
    have H : ContinuousAt susceptIntegrand t := by unfold susceptIntegrand; fun_prop (disch:=linarith [T.1])
    exact H.continuousWithinAt
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t T=>susceptibility_d (by rw [uIcc_of_le zero_le_one] at T; exact T.1))
    C.intervalIntegrable
  rw [F]; unfold susceptPrimitive susceptibility; norm_num; ring

theorem susceptibility_pos : 0<susceptibility := by
  rw [←susceptibility_value]
  have C : ContinuousOn susceptIntegrand (Icc (0:ℝ) 1) := by
    intro t T; have H : ContinuousAt susceptIntegrand t := by unfold susceptIntegrand; fun_prop (disch:=linarith [T.1])
    exact H.continuousWithinAt
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (C.intervalIntegrable_of_Icc zero_le_one) _ zero_lt_one
  intro t T; unfold susceptIntegrand; exact div_pos (mul_pos (sq_pos_of_pos T.1) (sub_pos.mpr T.2)) (by linarith [T.1])

theorem normalized_radial_energy (j : ℝ) :
    (∫t in (0:ℝ)..1,radialWeight t*(slope (fun _=>j) t)^2)=j^2*susceptibility := by
  calc
    _=∫t in (0:ℝ)..1,j^2*susceptIntegrand t := by
      apply intervalIntegral.integral_congr; intro t T; rw [uIcc_of_le zero_le_one] at T
      exact energy_density j T.1
    _=_ := by rw [intervalIntegral.integral_const_mul,susceptibility_value]

#print axioms core_shift
#print axioms normalized_radial_energy
end AdS4CFT3.DiskQES
