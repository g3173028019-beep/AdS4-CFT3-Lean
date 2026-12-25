import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroWronskian
/-!
# Exact charged polynomial Wronskian at the static/ultraslow corner
The polynomial X(u)=K+cu obeys the true axial potential
identity X V=c f'+K² for either RN root. Comparing the
actual horizon-unit EF field Y with X gives an exact
integrated Wronskian retaining K² and s on equal footing.
At s=0, K Y'(0)−cY(0)=−K²∫Y. This is the missing
subleading numerator after leading shear-pole cancellation.
The complete identity also controls all causal paths
s/K→0 without assuming relative scaling s/K².
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro

def rootPolynomial (K c:ℝ) (u:ℝ):ℂ:=(K:ℂ)+(c:ℂ)*(u:ℂ)

lemma rootPolynomial_deriv (K c u:ℝ):
    HasDerivAt (rootPolynomial K c) (c:ℂ) u:=by
  unfold rootPolynomial
  simpa only [mul_one,ufield] using (((ufield_deriv u).const_mul (c:ℂ)).const_add (K:ℂ))

lemma root_polynomial_axial_identity {a K c:ℝ} (rt:rootEq a K c) (u:ℝ):
    (V a K c u:ℂ)*rootPolynomial K c u=(K:ℂ)^2+(c:ℂ)*(fp a u:ℂ):=by
  have E:(c:ℂ)^2-(c0 a:ℂ)*(c:ℂ)-4*(a:ℂ)*(K:ℂ)=0:=by exact_mod_cast rt
  unfold V fp rootPolynomial
  push_cast
  unfold c0 at E
  push_cast at E
  linear_combination (norm:=ring) -(u:ℂ)^2*E

def polynomialDW (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (f a u:ℂ)*(rootPolynomial K c u*D u-(c:ℂ)*Y u)-2*s*rootPolynomial K c u*Y u

lemma polynomialDW_deriv {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (rt:rootEq a K c)
    (A:RegularEF a K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (polynomialDW a K c s Y D)
      (((K:ℂ)^2-2*s*(c:ℂ))*Y u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have F:=root_polynomial_axial_identity rt u
  apply (((fp_is_deriv a u).ofReal_comp.fun_mul
    (((rootPolynomial_deriv K c u).fun_mul Q).fun_sub (P.const_mul (c:ℂ)))).fun_sub
      (((rootPolynomial_deriv K c u).const_mul (2*s)).fun_mul P)).congr_deriv
  linear_combination (norm:=ring) (rootPolynomial K c u)*E+Y u*F

lemma polynomialDW_cont {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D):
    ContinuousOn (polynomialDW a K c s Y D) (Icc 0 1):=by
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have X:ContinuousOn (rootPolynomial K c) (Icc 0 1):=
    fun u _=>(rootPolynomial_deriv K c u).continuousAt.continuousWithinAt
  exact (F.mul ((X.mul A.slopeC).sub (A.fieldC.const_mul _))).sub ((X.const_mul _).mul A.fieldC)

theorem actual_polynomial_source_Wronskian {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (rt:rootEq a K c) (A:RegularEF a K c s Y D) (H:Y 1=1):
    (K:ℂ)*D 0-(c:ℂ)*Y 0-2*s*(K:ℂ)*Y 0=
      -2*s*((K:ℂ)+(c:ℂ))-((K:ℂ)^2-2*s*(c:ℂ))*shearMoment 0 Y:=by
  have C:=A.fieldC.const_mul ((K:ℂ)^2-2*s*(c:ℂ))
  have CI:IntervalIntegrable (fun u=>((K:ℂ)^2-2*s*(c:ℂ))*Y u) volume 0 1:=
    C.intervalIntegrable_of_Icc zero_le_one
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (polynomialDW_cont A) (fun u U=>polynomialDW_deriv rt A U) CI
  have A0:polynomialDW a K c s Y D 0=(K:ℂ)*D 0-(c:ℂ)*Y 0-2*s*(K:ℂ)*Y 0:=by
    simp [polynomialDW,rootPolynomial,f]
  have A1:polynomialDW a K c s Y D 1= -2*s*((K:ℂ)+(c:ℂ)):=by
    simp [polynomialDW,rootPolynomial,f,H]
  rw [A0,A1,intervalIntegral.integral_const_mul] at J
  have M:shearMoment 0 Y=∫u in (0:ℝ)..1,Y u:=by simp [shearMoment]
  rw [M]
  linear_combination (norm:=ring) J

theorem actual_polynomial_canonical_gap {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (rt:rootEq a K c) (A:RegularEF a K c s Y D) (H:Y 1=1):
    (K:ℂ)*canonical s Y D-(c:ℂ)*Y 0=
      -((K:ℂ)^2*shearMoment 0 Y+
        s*(2*((K:ℂ)+(c:ℂ)*(1-shearMoment 0 Y))-(K:ℂ)*Y 0)):=by
  unfold canonical
  linear_combination (norm:=ring) actual_polynomial_source_Wronskian rt A H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
