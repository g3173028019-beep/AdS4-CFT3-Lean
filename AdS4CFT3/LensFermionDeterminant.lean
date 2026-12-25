import AdS4CFT3.LensZetaReality
import AdS4CFT3.LensCutDirac
/-! Full zeta determinant of a single complex Dirac probe on each
round Hopf lens, not just an assigned expression for the parity phase.
The finite nonidentity-image determinant term is an absolutely
convergent one-dimensional integral, and the physical modulus is
strictly positive and independent of overall radius. -/
noncomputable section
namespace AdS4CFT3.LensFermionDeterminant
open MeasureTheory Set Asymptotics SignedMellinContinuation
open LensUnsignedZeta LensParityPhase LensZetaReality LensCutDirac
open scoped Topology

theorem inverseGamma_deriv:HasDerivAt (fun s:ℂ=>(Complex.Gamma s)⁻¹) 1 0:=by
  rw [funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  have h:DifferentiableAt ℂ (fun s:ℂ=>(Complex.Gamma (s+1))⁻¹) 0:=
    (Complex.differentiable_one_div_Gamma _).comp 0 (differentiableAt_id.add_const 1)
  convert (hasDerivAt_id (0:ℂ)).mul h.hasDerivAt using 1 <;> first | rfl | (funext z; rfl) | simp [Complex.Gamma_one]

theorem mellin_derivative (D:Data):deriv (SignedMellinContinuation.eta D) 0=mellin (remd D) 0:=by
  have dh:=mellin_differentiableAt_of_isBigO_rpow_exp (s:=0) zero_lt_one
    ((rem_smooth D).continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) (top D) (bottom D) (by norm_num)
  have hd:HasDerivAt (SignedMellinContinuation.eta D) (mellin (remd D) 0) 0:=by
    convert ((hasDerivAt_const (0:ℂ) (D.K 0)).add (inverseGamma_deriv.mul dh.hasDerivAt)) using 1 <;> first | rfl | (funext z; rfl) | simp [SignedMellinContinuation.eta,Complex.Gamma_zero]
  exact hd.deriv

def traceIntegral (k:ℕ) [NeZero k] (t:ℤ):ℂ:=∫u:ℝ in Ioi 0,(u:ℂ)⁻¹*LensUnsignedMellin.kernel k t u
private theorem rem_eq (k:ℕ) [NeZero k] (t:ℤ):remd (LensUnsignedMellin.data k t)=LensUnsignedMellin.kernel k t:=by
  funext u;change LensUnsignedMellin.kernel k t u-LensUnsignedMellin.kernel k t 0*(Real.exp (-u):ℂ)=_;simp [LensUnsignedMellin.at_zero]
theorem integral_converges (k:ℕ) [NeZero k] (t:ℤ):
    IntegrableOn (fun u:ℝ=>(u:ℂ)⁻¹*LensUnsignedMellin.kernel k t u) (Ioi 0):=by
  let D:=LensUnsignedMellin.data k t
  have e:=mellinConvergent_of_isBigO_rpow_exp (s:=0) zero_lt_one
    ((rem_smooth D).continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) (top D) (bottom D) (by norm_num)
  simpa [MellinConvergent,D,rem_eq,smul_eq_mul,Complex.cpow_neg] using e
theorem corr_deriv (k:ℕ) [NeZero k] (t:ℤ):deriv (corrZ k t) 0=traceIntegral k t:=by
  rw [corrZ,mellin_derivative,rem_eq];simp [mellin,traceIntegral,smul_eq_mul,Complex.cpow_neg]

def finitePart (k:ℕ) [NeZero k] (t:ℤ):ℂ:=deriv SphereSevenSpinZeta.sphereZ 0/(k:ℂ)+2*traceIntegral k t
theorem spectral_derivative (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R):deriv (Z k t R) 0=finitePart k t:=by
  have a:=(SphereSevenSpinZeta.regular (s:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).hasDerivAt.div_const (k:ℂ)
  have b:HasDerivAt (corrZ k t) (traceIntegral k t) 0:=by
    rw [←corr_deriv];exact (SignedMellinContinuation.regular (LensUnsignedMellin.data k t) (by norm_num)).hasDerivAt
  have h:DifferentiableAt ℂ (fun s:ℂ=>(R:ℂ)^s) 0:=differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  have c:corrZ k t 0=0:=by rw [corrZ,SignedMellinContinuation.zero];exact LensUnsignedMellin.at_zero k t
  have H:=h.hasDerivAt.mul (a.add (b.const_mul (2:ℂ)))
  calc
    deriv (Z k t R) 0=_:=H.deriv
    _=finitePart k t:=by simp [finitePart,SphereSevenSpinZeta.zero,c]
def modulus (k:ℕ) [NeZero k] (t:ℤ):ℝ:=Real.exp (-(finitePart k t).re)
theorem positive (k:ℕ) [NeZero k] (t:ℤ):0<modulus k t:=Real.exp_pos _

theorem determinant (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):
    det k t R=(modulus k t:ℂ)*phase k t R:=by
  have e:deriv (Z k t R) 0=((finitePart k t).re:ℂ):=(real_derivative k t h).trans (by rw [spectral_derivative k t h])
  rw [factors k t h,e];simp [modulus,Complex.ofReal_exp]

theorem magnitude (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):‖det k t R‖=modulus k t:=by
  rw [determinant k t h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive _ _),physical,unit_norm,mul_one]

/-- The parity phase is precisely det(D)/|det(D)| for the stated
spectral cut, now derived rather than introduced by convention alone. -/
theorem phase_of_determinant (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):
    det k t R/(‖det k t R‖:ℂ)=phase k t R:=by
  rw [magnitude k t h,determinant k t h];field_simp [Complex.ofReal_ne_zero.mpr (positive k t).ne']
theorem scale_invariant (k:ℕ) [NeZero k] (t:ℤ) {R S:ℝ} (hr:0<R) (hs:0<S):det k t R=det k t S:=by
  rw [determinant k t hr,determinant k t hs,physical,physical]

end AdS4CFT3.LensFermionDeterminant
#print axioms AdS4CFT3.LensFermionDeterminant.integral_converges
#print axioms AdS4CFT3.LensFermionDeterminant.phase_of_determinant
