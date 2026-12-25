import AdS4CFT3.DiskQESNonlinearOptimizedExpansion

/-!
# Exact higher geometric shape coefficient for a constant entropy force

For the physically specified constant affine shape density j, integrate
the actual nonlinear Legendre remainder. The O((4G/L²)^3) term in
the full disk entropy is −πj⁴(2038/105−28 log 2)/4, an explicitly
positive susceptibility with a negative entropy sign. The area and
source model are the same as the previously verified leading
−π(4G/L²)j²(2 log 2−4/3) term.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def cubicMomentDensity (t : ℝ) := t^6*(1-t)^2/(1+t)^2
def cubicMoment := 2038/105-28*log 2
def cubicPrimitive (t : ℝ) :=
  t^7/7-2*t^6/3+8*t^5/5-3*t^4+16*t^3/3-10*t^2+24*t-28*log (1+t)-4/(1+t)

theorem cubic_primitive_d {t : ℝ} (T : 0≤t) :
    HasDerivAt cubicPrimitive (cubicMomentDensity t) t := by
  have D:=hasDerivAt_id' t
  have L : HasDerivAt (fun x:ℝ=>log (1+x)) (1/(1+t)) t := by
    simpa using (D.const_add 1).log (by dsimp; linarith)
  have I:=((D.const_add 1).inv (by dsimp; linarith)).const_mul 4
  have A1:=((D.fun_pow 7).div_const 7).fun_sub (((D.fun_pow 6).const_mul 2).div_const 3)
  have A2:=A1.fun_add (((D.fun_pow 5).const_mul 8).div_const 5)
  have A3:=A2.fun_sub ((D.fun_pow 4).const_mul 3)
  have A4:=A3.fun_add (((D.fun_pow 3).const_mul 16).div_const 3)
  have A5:=A4.fun_sub ((D.fun_pow 2).const_mul 10)
  have A:=A5.fun_add (D.const_mul 24)
  unfold cubicPrimitive cubicMomentDensity
  apply ((A.fun_sub (L.const_mul 28)).fun_sub I).congr_deriv
  field_simp [(by linarith only [T] : 1+t≠0)] <;> ring

theorem cubic_density_cont : ContinuousOn cubicMomentDensity (Icc (0:ℝ) 1) := by
  intro t T
  have H : ContinuousAt cubicMomentDensity t := by unfold cubicMomentDensity; fun_prop (disch:=exact pow_ne_zero _ (by linarith [T.1]))
  exact H.continuousWithinAt

theorem cubic_integral : (∫t in (0:ℝ)..1,cubicMomentDensity t)=cubicMoment := by
  have C : IntervalIntegrable cubicMomentDensity volume 0 1:=cubic_density_cont.intervalIntegrable_of_Icc zero_le_one
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t T=>cubic_primitive_d (by rw [uIcc_of_le zero_le_one] at T; exact T.1)) C
  rw [H]; unfold cubicPrimitive cubicMoment; norm_num <;> ring

theorem cubic_moment_positive : 0<cubicMoment := by
  rw [←cubic_integral]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (cubic_density_cont.intervalIntegrable_of_Icc zero_le_one) _ zero_lt_one
  intro t T; unfold cubicMomentDensity
  have P : 0<1-t:=sub_pos.mpr T.2
  have Q : 0<1+t:=by linarith only [T.1]
  exact div_pos (mul_pos (pow_pos T.1 _) (sq_pos_of_pos P)) (sq_pos_of_pos Q)

theorem constant_regular_energy (j : ℝ) {t : ℝ} (T : 0≤t) :
    regularEnergy (fun _=>j) t=j^2*susceptIntegrand t := by
  rcases T.lt_or_eq with P|E
  · rw [energy_eq_radial P,energy_density j P.le]
  · subst t; simp [regularEnergy,susceptIntegrand,slopes_at_ends]

theorem constant_energy_integral (j : ℝ) :
    (∫t in (0:ℝ)..1,regularEnergy (fun _=>j) t)=j^2*susceptibility := by
  calc
    _=∫t in (0:ℝ)..1,j^2*susceptIntegrand t := by
      apply intervalIntegral.integral_congr; intro t T; rw [uIcc_of_le zero_le_one] at T
      exact constant_regular_energy j T.1
    _=_:=by rw [intervalIntegral.integral_const_mul,susceptibility_value]

theorem constant_cubic_integral (j : ℝ) :
    (∫t in (0:ℝ)..1,t^2*(regularEnergy (fun _=>j) t)^2)=j^4*cubicMoment := by
  calc
    _=∫t in (0:ℝ)..1,j^4*cubicMomentDensity t := by
      apply intervalIntegral.integral_congr; intro t T; rw [uIcc_of_le zero_le_one] at T
      change t^2*(regularEnergy (fun _=>j) t)^2=j^4*cubicMomentDensity t
      rw [constant_regular_energy j T.1]
      unfold susceptIntegrand cubicMomentDensity
      field_simp [(by linarith [T.1] : 1+t≠0)] <;> ring
    _=_:=by rw [intervalIntegral.integral_const_mul,cubic_integral]

theorem physical_constant_shape_cubic (j : ℝ) :
    Tendsto (fun eps:ℝ=>(2*π*exactMinimum eps (fun _=>j)+π*eps*j^2*susceptibility)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(π/4)*j^4*cubicMoment)) := by
  have H:=(third_order_shape_limit (j:=fun _=>j) continuous_const).const_mul (2*π)
  rw [constant_energy_integral,constant_cubic_integral] at H
  rw [show 2*π*(-(j^4*cubicMoment)/8)= -(π/4)*j^4*cubicMoment by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (E:0<eps)
  ring

theorem physical_cubic_strict {j : ℝ} (J : j≠0) :
    -(π/4)*j^4*cubicMoment<0 := by
  have A : 0<π/4:=div_pos pi_pos (by norm_num)
  have B : 0<j^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul]; exact sq_pos_of_pos (sq_pos_of_ne_zero J)
  nlinarith only [mul_pos (mul_pos A B) cubic_moment_positive]

#print axioms cubic_integral
#print axioms physical_constant_shape_cubic
end AdS4CFT3.DiskQES.Nonlinear
