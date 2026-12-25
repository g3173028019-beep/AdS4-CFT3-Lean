import AdS4CFT3.VaidyaDiskMovingUV

/-!
# Time-dependent energy injection and the CFT₃ ball modular comparison

This is the leading Vaidya disk response in *boundary energy* units.
The energy density need not be a step. The canonical equilibrium ball
modular value minus the retarded entropy is exactly a positive weighted
history of the injection rate for monotone driving, and has the exact
delay 8R/15 on a linear ramp. The statements concern the semiclassical
small-subsystem response, not an identification of the finite-amplitude
CFT density matrix or its exact relative entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk

def linearEntropy (R t : ℝ) (ε : ℝ→ℝ) := 4*π^2*retardedResponse R t ε
def ballModular (R E : ℝ) := π^2*E*R^3/2
def entropyDeficit (R t : ℝ) (ε : ℝ→ℝ) := ballModular R (ε t)-linearEntropy R t ε
def memoryWeight (R z : ℝ) := (R^2-z^2)^2/(8*R)

theorem energy_dictionary_normalization {L G : ℝ} (G0 : G≠0) (L0 : L≠0) (R t : ℝ) (m : ℝ→ℝ) :
    entropyFactor L G*retardedResponse R t m=linearEntropy R t (fun v=>boundaryEnergy L G (m v)) := by
  unfold linearEntropy retardedResponse
  have e : (fun z=>boundaryEnergy L G (m (t-z))*weight R z)=
      (fun z=>L^2/(8*π*G)*(m (t-z)*weight R z)) := by funext z; unfold boundaryEnergy; ring
  rw [e,intervalIntegral.integral_const_mul]; unfold entropyFactor
  field_simp [G0,pi_ne_zero]; ring

theorem weight_positive {R z : ℝ} (P : 0<R) (Z : z∈Ioo (0:ℝ) R) : 0<weight R z := by
  unfold weight; apply div_pos (mul_pos Z.1 (sub_pos.mpr ?_)) (by positivity)
  exact (sq_lt_sq' (by linarith [Z.1]) Z.2)

theorem weight_nonnegative {R z : ℝ} (P : 0<R) (Z : z∈Icc (0:ℝ) R) : 0≤weight R z := by
  unfold weight; apply div_nonneg (mul_nonneg Z.1 (sub_nonneg.mpr ?_)) (by positivity)
  exact sq_le_sq' (by linarith [Z.1]) Z.2

theorem response_mass {R : ℝ} (P : 0<R) : (∫z in 0..R,weight R z)=R^3/8 := by
  rw [integrate_weight]; unfold primitiveWeight; field_simp [P.ne']; ring

theorem instantaneous_modular {R : ℝ} (P : 0<R) (E t : ℝ) :
    linearEntropy R t (fun _=>E)=ballModular R E := by
  unfold linearEntropy retardedResponse ballModular; rw [intervalIntegral.integral_const_mul,response_mass P]; ring

theorem deficit_as_history {R : ℝ} (P : 0<R) (t : ℝ) (ε : ℝ→ℝ)
    (I : IntervalIntegrable (fun z=>ε (t-z)*weight R z) volume 0 R) :
    entropyDeficit R t ε=4*π^2*(∫z in 0..R,(ε t-ε (t-z))*weight R z) := by
  unfold entropyDeficit; rw [←instantaneous_modular P (ε t) t]
  unfold linearEntropy retardedResponse
  rw [←mul_sub,←intervalIntegral.integral_sub (((weight_continuous R).intervalIntegrable 0 R).const_mul _) I]
  congr 1; apply intervalIntegral.integral_congr; intro z _; dsimp; ring

theorem positive_driving_bound {R : ℝ} (P : 0<R) (t : ℝ) (ε : ℝ→ℝ)
    (I : IntervalIntegrable (fun z=>ε (t-z)*weight R z) volume 0 R)
    (N : ∀s∈Icc (t-R) t,0≤ε s) (H : ∀s∈Icc (t-R) t,ε s≤ε t) :
    0≤linearEntropy R t ε ∧ linearEntropy R t ε≤ballModular R (ε t) := by
  constructor
  · apply mul_nonneg (by positivity); apply intervalIntegral.integral_nonneg P.le
    intro z Z; exact mul_nonneg (N _ ⟨by linarith [Z.2],by linarith [Z.1]⟩) (weight_nonnegative P Z)
  · apply sub_nonneg.mp; change 0≤entropyDeficit R t ε
    rw [deficit_as_history P t ε I]; apply mul_nonneg (by positivity); apply intervalIntegral.integral_nonneg P.le
    intro z Z; exact mul_nonneg (sub_nonneg.mpr (H _ ⟨by linarith [Z.2],by linarith [Z.1]⟩)) (weight_nonnegative P Z)

theorem memory_primitive {R : ℝ} (P : 0<R) (z : ℝ) :
    primitiveWeight R z-R^3/8= -memoryWeight R z := by
  unfold primitiveWeight memoryWeight; field_simp [P.ne']; ring

theorem deficit_as_injection_rate {R : ℝ} (P : 0<R) (t : ℝ) (ε e : ℝ→ℝ)
    (D : ∀s∈Icc (t-R) t,HasDerivAt ε (e s) s)
    (I : IntervalIntegrable (fun z=>e (t-z)) volume 0 R) :
    entropyDeficit R t ε=4*π^2*(∫z in 0..R,e (t-z)*memoryWeight R z) := by
  let a := fun z:ℝ=>ε (t-z)
  let da := fun z:ℝ=> -e (t-z)
  let b := fun z:ℝ=>primitiveWeight R z-R^3/8
  have AE (z : ℝ) (Z : z∈uIcc (0:ℝ) R) : HasDerivAt a (da z) z := by
    rw [uIcc_of_le P.le] at Z
    have C := (D (t-z) ⟨by linarith [Z.2],by linarith [Z.1]⟩).comp z ((hasDerivAt_id' z).const_sub t)
    change HasDerivAt (fun q:ℝ=>ε (t-q)) (-e (t-z)) z
    convert C using 1 <;> simp [Function.comp_def]
  have BE (z : ℝ) (_ : z∈uIcc (0:ℝ) R) : HasDerivAt b (weight R z) z := (primitive_derivative R z).sub_const (R^3/8)
  have IB := intervalIntegral.integral_mul_deriv_eq_deriv_mul AE BE I.neg ((weight_continuous R).intervalIntegrable 0 R)
  have ends : a R*b R-a 0*b 0=ε t*R^3/8 := by
    simp [a,b,primitiveWeight]; field_simp [P.ne']; ring
  rw [ends] at IB
  have prod : (fun z=>da z*b z)=(fun z=>e (t-z)*memoryWeight R z) := by
    funext z; simp [da,b,memory_primitive P]
  rw [prod] at IB
  unfold entropyDeficit ballModular linearEntropy retardedResponse
  change π^2*ε t*R^3/2-4*π^2*(∫z in 0..R,a z*weight R z)=_
  rw [IB]; ring

theorem memory_normalization {R : ℝ} (P : 0<R) : (∫z in 0..R,memoryWeight R z)=R^4/15 := by
  let p := fun z:ℝ=>(R^4*z-2*R^2*z^3/3+z^5/5)/(8*R)
  have D (z : ℝ) : HasDerivAt p (memoryWeight R z) z := by
    apply (((((hasDerivAt_id' z).const_mul (R^4)).fun_sub ((((hasDerivAt_id' z).pow 3).const_mul (2*R^2)).div_const 3)).fun_add (((hasDerivAt_id' z).pow 5).div_const 5)).div_const (8*R)).congr_deriv
    unfold memoryWeight; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>D z) ((show Continuous (memoryWeight R) by unfold memoryWeight; fun_prop).intervalIntegrable 0 R)]
  unfold p; field_simp [P.ne']; ring

theorem constant_rate_delay {R : ℝ} (P : 0<R) (t E J : ℝ) :
    linearEntropy R t (fun v=>E+J*v)=ballModular R (E+J*(t-8*R/15)) := by
  have K := deficit_as_injection_rate P t (fun v=>E+J*v) (fun _=>J)
    (fun s _=>by simpa using ((hasDerivAt_id' s).const_mul J).const_add E) intervalIntegrable_const
  rw [intervalIntegral.integral_const_mul,memory_normalization P] at K
  unfold entropyDeficit ballModular at K; unfold ballModular; linarith only [K]

#print axioms deficit_as_injection_rate
#print axioms positive_driving_bound
#print axioms constant_rate_delay
end AdS4CFT3.VaidyaDisk
