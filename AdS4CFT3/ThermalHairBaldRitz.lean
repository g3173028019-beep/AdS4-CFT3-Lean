import AdS4CFT3.ThermalHairRobinQuadratic
import AdS4CFT3.ThermalHairJacobiOnShell
import AdS4CFT3.ThermalQuotientEinstein

/-!
# A concrete BF instability certificate on the bald critical black hole

Take the *actual* zero-mass hyperbolic blackening function qBlack r 0,
unit lapse, horizon r=1 and BF mass −9/4. The unnormalized static trial
family has logarithmic source one, not zero:

    u(r) = r^(-3/2) (log r + b + c/r²).

The radial primitive below is obtained in areal coordinates. It accounts
for all powers and logarithms, not just a boundary expansion. No special
function for the exact zero mode, nodelessness assumption, or shooting
condition enters this concrete certificate.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFBaldF (r : ℝ) : ℝ := qBlack r 0

def qBFBaldV (r : ℝ) : ℝ := -(9/4)*r^2

def qBFRitzI (r : ℝ) : ℝ := 1/r^2

def qBFRitzX (b c r : ℝ) : ℝ := Real.log r+b+c*qBFRitzI r

def qBFRitzY (c r : ℝ) : ℝ := 1-2*c*qBFRitzI r

def qBFRitzTrial (b c r : ℝ) : ℝ := qBFRitzX b c r/r^(3/2:ℝ)

lemma qBFBald_ident (r : ℝ) : qBFBaldF r=r^2-1 := by simp [qBFBaldF,qBlack]

lemma qBFBald_positive {r : ℝ} (P : 1<r) : 0<qBFBaldF r := by
  rw [qBFBald_ident]; nlinarith [sq_nonneg (r-1)]

/-- On the φ=0 background the genuine gravitational part of the Jacobi
potential vanishes and the effective term is precisely this BF well. -/
lemma qBFBald_jacobi (g γ r : ℝ) :
    qBFJacobiPotential γ (fun _ => 1) qBFBaldF (fun _ => 0)
      (fun _ => qBFQuarticCurvature g 0) r=qBFBaldV r := by
  unfold qBFJacobiPotential
  have H : qBFBackreactionWeight γ (fun _ => 1) qBFBaldF (fun _ => 0) = (fun _ => 0) := by
    funext t; simp [qBFBackreactionWeight]
  rw [H]
  simp [qBFQuarticCurvature,qBFBaldV]
  ring

lemma qBFRitzI_jet {r : ℝ} (P : 0<r) :
    HasDerivAt qBFRitzI (-2*qBFRitzI r/r) r := by
  apply ((hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero 2 P.ne')).congr_deriv
  unfold qBFRitzI
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [P.ne'] <;> ring

lemma qBFRitzX_jet (b c : ℝ) {r : ℝ} (P : 0<r) :
    HasDerivAt (qBFRitzX b c) (qBFRitzY c r/r) r := by
  apply (((Real.hasDerivAt_log P.ne').add_const b).fun_add ((qBFRitzI_jet P).const_mul c)).congr_deriv
  unfold qBFRitzY
  field_simp [P.ne'] <;> ring

lemma qBFRitzTrial_diff (b c : ℝ) {r : ℝ} (P : 0<r) :
    DifferentiableAt ℝ (qBFRitzTrial b c) r :=
  (qBFRitzX_jet b c P).differentiableAt.fun_div
    ((Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (Or.inl P.ne')).differentiableAt)
    (Real.rpow_pos_of_pos P _).ne'

lemma qBFRitzTrial_X (b c : ℝ) {r : ℝ} (P : 0<r) :
    qBFScaledX (qBFRitzTrial b c) r=qBFRitzX b c r := by
  unfold qBFScaledX qBFRitzTrial
  field_simp [(Real.rpow_pos_of_pos P (3/2:ℝ)).ne']

lemma qBFRitzTrial_Y (b c : ℝ) {r : ℝ} (P : 0<r) :
    qBFScaledY (qBFRitzTrial b c) r=qBFRitzY c r := by
  have X := qBFScaledX_jet P (qBFRitzTrial_diff b c P)
  have H : qBFScaledX (qBFRitzTrial b c) =ᶠ[𝓝 r] qBFRitzX b c := by
    filter_upwards [Ioi_mem_nhds P] with t q using qBFRitzTrial_X b c q
  have E := X.unique ((qBFRitzX_jet b c P).congr_of_eventuallyEq H)
  exact (div_left_inj' P.ne').mp E

lemma qBFRitzI_limit : Tendsto qBFRitzI atTop (𝓝 0) := by
  change Tendsto (fun r : ℝ => 1/r^2) atTop _
  simpa [one_div,inv_pow] using
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2

/-- Exact asymptotic source and finite response, with the derivative rate
needed at BF saturation rather than just a pointwise asymptotic value. -/
theorem qBFRitzTrial_trace (b c : ℝ) : QBFScalarTraceAt 1 (qBFRitzTrial b c) ⟨1,b⟩ := by
  constructor
  · have H := (qBFRitzI_limit.const_mul c).const_add b
    apply (show Tendsto (fun r => b+c*qBFRitzI r) atTop (𝓝 b) by simpa using H).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    rw [qBFRitzTrial_X b c p]
    simp only [qBFRitzX,qCutScaleLog,div_one,one_mul]; ring
  · have LL := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have Q : Tendsto (fun r : ℝ => Real.log r/r) atTop (𝓝 0) := by simpa using LL
    have H := (Q.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul (-2*c)
    apply (show Tendsto (fun r : ℝ => (-2*c)*((Real.log r/r)*r⁻¹)) atTop (𝓝 0) by simpa using H).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    rw [qBFRitzTrial_Y b c p]; unfold qCutScaleLog qBFRitzY qBFRitzI
    field_simp [p.ne'] <;> ring

lemma qBFRitzTrial_density (b c : ℝ) {r : ℝ} (P : 0<r) :
    r*qBFQuadraticDensity (fun _ => 1) qBFBaldF qBFBaldV (qBFRitzTrial b c) r =
      (1-qBFRitzI r)*(qBFRitzY c r-3*qBFRitzX b c r/2)^2 -
        9*(qBFRitzX b c r)^2/4 := by
  let f := qBFRitzTrial b c
  have Z := qBFMassDensity_scaled 0 P f qBFBaldF
  rw [qBFRitzTrial_Y b c P,qBFRitzTrial_X b c P] at Z
  have Q : qBFBaldF r/r^2=1-qBFRitzI r := by
    rw [qBFBald_ident]; unfold qBFRitzI; field_simp [P.ne'] <;> ring
  rw [Q] at Z
  unfold qBFPotential at Z
  unfold qBFQuadraticDensity qBFJacobiPrincipal qBFBaldV
  dsimp only
  change r*((1*r^2*qBFBaldF r)*(deriv f r)^2+(-(9/4)*r^2)*(f r)^2)=_
  linear_combination (norm := ring_nf) 2*Z

def qBFRitzP1 (b c r : ℝ) : ℝ :=
  (9/8)*(Real.log r+b)^2-(3/8)*(Real.log r+b)+2*c+5/16

def qBFRitzP2 (b c r : ℝ) : ℝ := (21*c/8)*(Real.log r+b)-c^2-35*c/32

def qBFRitzTail (b c r : ℝ) : ℝ :=
  qBFRitzI r*qBFRitzP1 b c r+(qBFRitzI r)^2*qBFRitzP2 b c r+
    (qBFRitzI r)^3*(49*c^2/24)

def qBFRitzPrimitive (b c r : ℝ) : ℝ :=
  Real.log r-(3/2)*(qBFRitzX b c r)^2+qBFRitzTail b c r

lemma qBFRitzP1_jet (b c : ℝ) {r : ℝ} (P : 0<r) :
    HasDerivAt (qBFRitzP1 b c) (((9/4)*(Real.log r+b)-3/8)/r) r := by
  have L := (Real.hasDerivAt_log P.ne').add_const b
  apply (((((L.fun_pow 2).const_mul (9/8:ℝ)).fun_sub (L.const_mul (3/8:ℝ))).add_const
    (2*c)).add_const (5/16:ℝ)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];field_simp [P.ne'] <;> ring

lemma qBFRitzP2_jet (b c : ℝ) {r : ℝ} (P : 0<r) :
    HasDerivAt (qBFRitzP2 b c) ((21*c/8)/r) r := by
  apply (((((Real.hasDerivAt_log P.ne').add_const b).const_mul (21*c/8)).sub_const
    (c^2)).sub_const (35*c/32)).congr_deriv
  field_simp [P.ne']

/-- The finite slab integral is certified by ordinary differentiation
of this closed function. This avoids any use of numerical quadrature or
infinite series. -/
theorem qBFRitzPrimitive_jet (b c : ℝ) {r : ℝ} (P : 0<r) :
    HasDerivAt (qBFRitzPrimitive b c)
      (qBFQuadraticDensity (fun _ => 1) qBFBaldF qBFBaldV (qBFRitzTrial b c) r) r := by
  have I := qBFRitzI_jet P
  have T := ((I.fun_mul (qBFRitzP1_jet b c P)).fun_add
    ((I.fun_pow 2).fun_mul (qBFRitzP2_jet b c P))).fun_add
      ((I.fun_pow 3).mul_const (49*c^2/24))
  have E := ((Real.hasDerivAt_log P.ne').fun_sub
    (((qBFRitzX_jet b c P).fun_pow 2).const_mul (3/2:ℝ))).fun_add T
  apply E.congr_deriv
  apply (mul_right_inj' P.ne').mp
  rw [qBFRitzTrial_density b c P]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold qBFRitzP1 qBFRitzP2 qBFRitzX qBFRitzY
  field_simp [P.ne'] <;> ring

#print axioms qBFBald_jacobi
#print axioms qBFRitzTrial_trace
#print axioms qBFRitzPrimitive_jet
end
end AdS4CFT3.Scalar.Thermal
