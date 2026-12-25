import AdS4CFT3.HydroElectricRNShearUVCalibration
import AdS4CFT3.M2PlanarGraph
/-!
# Einstein ultraviolet constant and the first charge correction

The vacuum comparison density integrates to 3(1+a)/4−a/k, i.e. 3ε/8
minus the charge correction in unit horizon-radius conventions.
The entire quadratic bracket on 0<z≤1/2 is controlled by a nonnegative
envelope of integral 324/k³, uniformly for 0≤a<3. These are exact
Gaussian/Laplace moments, not fitted asymptotic coefficients.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Set MeasureTheory
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def moment (k:ℝ) (j:ℕ) (z:ℝ):ℝ:=z^j*Real.exp (-(2*k*z))
def control (k z:ℝ):ℝ:=32*k^2*z^4*(1+k*z)^2*Real.exp (-(2*k*z))

theorem moment_formula {k:ℝ} (kp:0<k) (j:ℕ):
    IntegrableOn (moment k j) (Ioi 0) ∧ (∫z in Ioi 0,moment k j z)=(j.factorial:ℝ)/(2*k)^(j+1):=
  AdS4CFT3.M2PlanarGraph.calcGamma (2*k) (mul_pos two_pos kp) j

theorem analytic_moments {k:ℝ} (kp:0<k) (a:ℝ):
    IntegrableOn (linearTerm a k) (Ioi 0) ∧
    (∫z in Ioi (0:ℝ),linearTerm a k z)=3*(1+a)/4-a/k ∧
    IntegrableOn (control k) (Ioi 0) ∧
    (∫z in Ioi (0:ℝ),control k z)=324/k^3 := by
  have M:=moment_formula kp
  have f:linearTerm a k=fun z=>(1+a)*k^2*moment k 1 z+
      (2*(1+a)*k^3-a*k^2)*moment k 2 z+(-2*a*k^3)*moment k 3 z:=by
    funext z;unfold linearTerm moment;ring
  have h:control k=fun z=>32*k^2*moment k 4 z+64*k^3*moment k 5 z+32*k^4*moment k 6 z:=by
    funext z;unfold control moment;ring
  have s₁:=((M 1).1.const_mul ((1+a)*k^2)).add ((M 2).1.const_mul (2*(1+a)*k^3-a*k^2))
  have s₂:=s₁.add ((M 3).1.const_mul (-2*a*k^3))
  have e₁:=((M 4).1.const_mul (32*k^2)).add ((M 5).1.const_mul (64*k^3))
  have e₂:=e₁.add ((M 6).1.const_mul (32*k^4))
  rw [f,h];refine ⟨s₂,?_,e₂,?_⟩
  · dsimp only
    change IntegrableOn (fun z=>(1+a)*k^2*moment k 1 z+(2*(1+a)*k^3-a*k^2)*moment k 2 z) (Ioi 0) at s₁
    rw [integral_add s₁ ((M 3).1.const_mul _),integral_add ((M 1).1.const_mul _) ((M 2).1.const_mul _)]
    simp only [integral_const_mul,(M 1).2,(M 2).2,(M 3).2];norm_num;field_simp [kp.ne'] <;>ring
  · dsimp only
    change IntegrableOn (fun z=>32*k^2*moment k 4 z+64*k^3*moment k 5 z) (Ioi 0) at e₁
    rw [integral_add e₁ ((M 6).1.const_mul _),integral_add ((M 4).1.const_mul _) ((M 5).1.const_mul _)]
    simp only [integral_const_mul,(M 4).2,(M 5).2,(M 6).2];norm_num;field_simp [kp.ne'] <;>ring

theorem half_outside {a z:ℝ} (an:0≤a) (hot:a<3) (zn:0≤z) (zh:z≤1/2):
    (1:ℝ)/2≤Tensor.black a z ∧ 0≤1-Tensor.black a z ∧ 1-Tensor.black a z≤4*z^3 := by
  have z3:z^3≤((1:ℝ)/2)^3:=pow_le_pow_left₀ zn zh 3
  have coef:0≤1+a-a*z:=by nlinarith [mul_nonneg an (show 0≤1-z by linarith)]
  have defic:1-Tensor.black a z=(1+a-a*z)*z^3:=by unfold Tensor.black;ring
  have v:1-Tensor.black a z≤4*z^3:=by rw [defic];gcongr;nlinarith [mul_nonneg an zn]
  refine ⟨by linarith only [z3,v],by rw [defic];positivity,v⟩

theorem quadratic_control {a k z:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (zp:0<z) (zh:z≤1/2):
    0≤lowerGap a k z ∧ lowerGap a k z≤upperGap a k z ∧ upperGap a k z≤control k z:=by
  let f:=Tensor.black a z;have H:=half_outside an hot zp.le zh
  have fp:0<f:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) H.1
  have δ:0≤1-f:=H.2.1;have bound:1-f≤4*z^3:=H.2.2
  have dsq:(1-f)^2≤(4*z^3)^2:=sq_le_sq' (by linarith [show 0≤4*z^3 by positivity]) bound
  have scalar:(1-f)^2/(f*z^2)≤32*z^4:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have Z:=mul_le_mul_of_nonneg_right H.1 (show 0≤32*z^6 by positivity)
    change (1:ℝ)/2*(32*z^6)≤f*(32*z^6) at Z
    nlinarith only [dsq,Z]
  have exp:(decay k z)^2=Real.exp (-(2*k*z)):=by unfold decay;rw [sq,←Real.exp_add];congr 1;ring
  have gap:(vacD k z)^2≤k^2*(vac k z)^2:=by
    unfold vacD vac
    have z':=mul_nonneg kp.le zp.le
    have Q: (k*z)^2≤(1+k*z)^2:=by nlinarith
    calc _=k^2*(k*z)^2*(decay k z)^2:=by ring
         _≤k^2*(1+k*z)^2*(decay k z)^2:=by gcongr
         _=_:=by ring
  refine ⟨?_,?_,?_⟩
  · change 0≤(1-f)^2/(f*z^2)*(vacD k z)^2;positivity
  · change (1-f)^2/(f*z^2)*(vacD k z)^2≤(1-f)^2/(f*z^2)*k^2*(vac k z)^2
    rw [mul_assoc];gcongr
  · change (1-f)^2/(f*z^2)*k^2*(vac k z)^2≤_
    calc _≤32*z^4*k^2*(vac k z)^2:=by gcongr
         _=control k z:=by unfold vac control;rw [mul_pow,exp];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
