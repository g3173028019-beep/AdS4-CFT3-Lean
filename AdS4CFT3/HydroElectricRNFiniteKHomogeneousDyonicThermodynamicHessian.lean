import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicThermodynamicHorizon
/-!
# Genuine dyonic thermodynamic Hessian in entropy and two charges

Use the physical horizon-area coordinate S=H⁻² and the
two normalized conserved charges q,p at fixed coupling A.
The conjugates are 2πT, 2qH/A and 2pH/A. Actual parameter
rays realize every infinitesimal (δS,δq,δp). Their conjugate
derivatives define a symmetric Hessian, with a strict
positive quadratic form including every independent charge.
This is the exact planar RN thermodynamic convexity, not
merely separate diagonal heat capacity assumptions.
-/
noncomputable section
set_option maxHeartbeats 250000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic

def entropyRay (H X t:ℝ):ℝ:=H-H^3*X*t/2
def areaConjugate (A q p H:ℝ):ℝ:=(3/H-effCharge A q p*H^3)/2
def chargeConjugate (A H q:ℝ):ℝ:=2*q*H/A
def HessSS (A q p H:ℝ):ℝ:=3*H/4+3*effCharge A q p*H^5/4
def HessSQ (A q H:ℝ):ℝ:= -q*H^3/A
def HessQQ (A H:ℝ):ℝ:=2*H/A

lemma temperature_conjugate (A q p H:ℝ):
    areaConjugate A q p H=2*Real.pi*horizonTemperature A q p H 1:=by
  unfold areaConjugate horizonTemperature
  simp only [div_eq_mul_inv,one_mul]
  field_simp [Real.pi_ne_zero]
  ring

lemma entropy_ray_derivative (H X:ℝ):
    HasDerivAt (entropyRay H X) (-H^3*X/2) 0:=by
  have T:HasDerivAt id 1 (0:ℝ):=hasDerivAt_id 0
  have E:=((hasDerivAt_const 0 H).fun_sub (((T.const_mul (H^3*X)).div_const 2)))
  have D:HasDerivAt (fun t:ℝ=>H-H^3*X*t/2) (-(H^3*X/2)) 0:=by
    simpa only [id_eq,mul_one,zero_sub] using E
  exact D.congr_deriv (by ring)

theorem actual_area_coordinate_ray {H:ℝ} (H0:H≠0) (X:ℝ):
    HasDerivAt (fun t=>horizonArea (entropyRay H X t)) X 0:=by
  have R:=entropy_ray_derivative H X
  have I:=R.inv (by simpa [entropyRay] using H0)
  apply (I.fun_pow 2).congr_deriv
  simp only [Pi.inv_apply,entropyRay,mul_zero,zero_div,sub_zero]
  field_simp [H0] <;>ring_nf <;>simp [H0]

theorem actual_area_conjugate_Hessian {H:ℝ} (H0:H≠0) (A q p X Y Z:ℝ):
    HasDerivAt (fun t=>areaConjugate A (q+t*Y) (p+t*Z) (entropyRay H X t))
      (HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z) 0:=by
  have R:=entropy_ray_derivative H X
  have I:HasDerivAt (fun t=>3/(entropyRay H X t)) (3*H*X/2) 0:=by
    apply ((hasDerivAt_const 0 (3:ℝ)).div R (by simpa [entropyRay] using H0)).congr_deriv
    simp [entropyRay]
    field_simp [H0]
  apply ((I.fun_sub ((effCharge_derivative A q p Y Z).fun_mul (R.fun_pow 3))).div_const 2).congr_deriv
  unfold HessSS HessSQ
  simp [entropyRay]
  ring

theorem actual_charge_conjugate_Hessian (A H q X Y:ℝ):
    HasDerivAt (fun t=>chargeConjugate A (entropyRay H X t) (q+t*Y))
      (HessSQ A q H*X+HessQQ A H*Y) 0:=by
  have T:HasDerivAt id 1 (0:ℝ):=hasDerivAt_id 0
  have Q:HasDerivAt (fun t:ℝ=>q+t*Y) Y 0:=by simpa using (T.mul_const Y).const_add q
  apply (((Q.const_mul 2).fun_mul (entropy_ray_derivative H X)).div_const A).congr_deriv
  unfold HessSQ HessQQ
  simp [entropyRay]
  ring

def energyHessianForm (A q p H X Y Z:ℝ):ℝ:=
  X*(HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z)+
    Y*(HessSQ A q H*X+HessQQ A H*Y)+Z*(HessSQ A p H*X+HessQQ A H*Z)

theorem exact_energy_hessian_square {A:ℝ} (A0:A≠0) (q p H X Y Z:ℝ):
    energyHessianForm A q p H X Y Z=
      (3*H/4+effCharge A q p*H^5/4)*X^2+
      (2*H/A)*((Y-q*H^2*X/2)^2+(Z-p*H^2*X/2)^2):=by
  unfold energyHessianForm HessSS HessSQ HessQQ effCharge
  field_simp [A0]
  ring

theorem strict_dyonic_energy_hessian {A H:ℝ} (AP:0<A) (HP:0<H)
    (q p X Y Z:ℝ) (nonzero:X≠0∨Y≠0∨Z≠0):
    0<energyHessianForm A q p H X Y Z:=by
  rw [exact_energy_hessian_square AP.ne']
  have a:0≤effCharge A q p:=by unfold effCharge;positivity
  have C:0<3*H/4+effCharge A q p*H^5/4:=by positivity
  have D:0<2*H/A:=by positivity
  rcases nonzero with n|n|n
  · exact add_pos_of_pos_of_nonneg (mul_pos C (sq_pos_of_ne_zero n)) (by positivity)
  · by_cases X0:X=0
    · subst X;simp only [mul_zero,zero_pow (by decide:2≠0),zero_div,sub_zero,zero_add]
      exact mul_pos D (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero n) (sq_nonneg _))
    · exact add_pos_of_pos_of_nonneg (mul_pos C (sq_pos_of_ne_zero X0)) (by positivity)
  · by_cases X0:X=0
    · subst X;simp only [mul_zero,zero_pow (by decide:2≠0),zero_div,sub_zero,zero_add]
      exact mul_pos D (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n))
    · exact add_pos_of_pos_of_nonneg (mul_pos C (sq_pos_of_ne_zero X0)) (by positivity)

/-- Eliminating the two charge variations at fixed conjugate
charge potentials yields the exact positive thermal Schur
coefficient, including finite magnetic background. -/
theorem thermal_schur_at_fixed_potentials {A H:ℝ} (AP:0<A) (HP:0<H) (q p X:ℝ):
    let Y:=q*H^2*X/2
    let Z:=p*H^2*X/2
    HessSQ A q H*X+HessQQ A H*Y=0∧HessSQ A p H*X+HessQQ A H*Z=0∧
    HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z=
      (3*H/4+effCharge A q p*H^5/4)*X:=by
  unfold HessSS HessSQ HessQQ effCharge
  dsimp only
  constructor
  · field_simp [AP.ne'] <;>ring
  constructor
  · field_simp [AP.ne'] <;>ring
  · field_simp [AP.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic
