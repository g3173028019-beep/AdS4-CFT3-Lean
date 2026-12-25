import AdS4CFT3.TwistedABJMActualSplitPhysicalDiskBranch
import AdS4CFT3.TwistedABJMActualSplitContinuumEulerValue
import AdS4CFT3.TwistedPolylog
/-! # Exact local mass of the actual microscopic split paired kernel

For the verified natural-strip original phase, the positive radial
deficit is the sum of four convergent disk sine-log series. Integrate
the actual shifted radial tail termwise, with absolute integrated
norm bound by the summable inverse-square series, and then integrate
the even short-range kernel using the independently verified cubic
Bernoulli/Fourier identity. The exact true local mass is
   ∫ K(t,α) dt = bethePoly(centered charges, α)/(2π).
The physical uncentered voltage v=d+α maps this exactly to the
ordered original four-flavor bethePoly D v. Thus the coefficient of
the actual local density-square functional is derived, not assumed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.RadialBethe

def actualSplitDiskCoefficient(a b α:ℝ)(n:ℕ):ℝ:=
  (Real.sin (n*(b+α))+Real.sin (n*(Real.pi-b+α))+
    Real.sin (n*(a-α))+Real.sin (n*(Real.pi-a-α)))/4

theorem actual_split_disk_coefficient_bound(a b α:ℝ)(n:ℕ):
    |actualSplitDiskCoefficient a b α n|≤1:=by
  unfold actualSplitDiskCoefficient
  apply abs_le.mpr
  constructor <;>linarith [Real.sin_le_one (n*(b+α)),Real.neg_one_le_sin (n*(b+α)),
    Real.sin_le_one (n*(Real.pi-b+α)),Real.neg_one_le_sin (n*(Real.pi-b+α)),
    Real.sin_le_one (n*(a-α)),Real.neg_one_le_sin (n*(a-α)),
    Real.sin_le_one (n*(Real.pi-a-α)),Real.neg_one_le_sin (n*(Real.pi-a-α))]

theorem actual_split_defect_damped1(a b α:ℝ)(P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    {t:ℝ}(T:0<t):
    actualSplitPhysicalDefect a b α t=(2/Real.pi)*damped 1 (actualSplitDiskCoefficient a b α) t:=by
  have L1:=log_series (θ:=b+α) (neg_lt_zero.mpr T)
  have L2:=log_series (θ:=Real.pi-b+α) (neg_lt_zero.mpr T)
  have L3:=log_series (θ:=a-α) (neg_lt_zero.mpr T)
  have L4:=log_series (θ:=Real.pi-a-α) (neg_lt_zero.mpr T)
  have H:HasSum (fun n=>dampTerm 1 (actualSplitDiskCoefficient a b α) n t)
    ((logSlope (b+α) (-t)+logSlope (Real.pi-b+α) (-t)+logSlope (a-α) (-t)+logSlope (Real.pi-a-α) (-t))/4):=by
    convert (((L1.add L2).add L3).add L4).div_const 4 using 1
    funext n
    unfold dampTerm actualSplitDiskCoefficient
    rw [pow_one,neg_mul,mul_neg]
    ring
  rw [actual_split_physical_defect_four_disk a b α P A T,damped,H.tsum_eq]
  ring

theorem actual_split_damp_term_tail_integrable(A:ℕ→ℝ)(n:ℕ)(t:ℝ):
    IntegrableOn (dampTerm 1 A n) (Ioi t):=by
  cases n with
  | zero=>
    have E:dampTerm 1 A 0=(fun _:ℝ=>0):=by funext u;simp [dampTerm]
    rw [E]
    exact integrable_zero _ _ _
  | succ n=>
    unfold dampTerm
    exact (integrableOn_exp_mul_Ioi (show -((n+1:ℕ):ℝ)<0 from neg_lt_zero.mpr (by positivity)) t).const_mul _

theorem actual_split_damp_term_tail_value(A:ℕ→ℝ)(n:ℕ)(t:ℝ):
    (∫u in Ioi t,dampTerm 1 A n u)=dampTerm 2 A n t:=by
  cases n with
  | zero=>simp [dampTerm]
  | succ n=>
    unfold dampTerm
    rw [integral_const_mul,integral_exp_mul_Ioi (show -((n+1:ℕ):ℝ)<0 from neg_lt_zero.mpr (by positivity))]
    simp only [neg_div_neg_eq,pow_one,pow_two]
    ring

theorem actual_split_damp_term_tail_norm(A:ℕ→ℝ)(n:ℕ)(t:ℝ):
    (∫u in Ioi t,‖dampTerm 1 A n u‖)=dampTerm 2 (fun j=>|A j|) n t:=by
  rw [←actual_split_damp_term_tail_value]
  apply integral_congr_ae
  exact ae_of_all _ (fun u=>by
    simp only [dampTerm]
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (show 0≤(n:ℝ)^1 by positivity),abs_of_pos (Real.exp_pos _)])

theorem actual_split_damped1_tail(A:ℕ→ℝ)(H:∀n,|A n|≤1){t:ℝ}(T:0≤t):
    (∫u in Ioi t,damped 1 A u)=damped 2 A t:=by
  have S:Summable (fun n:ℕ=>∫u in Ioi t,‖dampTerm 1 A n u‖):=by
    apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _
      (Real.summable_one_div_nat_pow.mpr (by decide:1<2))
    intro n
    rw [actual_split_damp_term_tail_norm]
    unfold dampTerm
    have E:Real.exp (-(n:ℝ)*t)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) T)
    calc
      _≤(|A n|/(n:ℝ)^2)*1:=mul_le_mul_of_nonneg_left E (by positivity)
      _≤1/(n:ℝ)^2:=by rw [mul_one];exact div_le_div_of_nonneg_right (H n) (sq_nonneg _)
  unfold damped
  rw [←integral_tsum_of_summable_integral_norm (fun n=>actual_split_damp_term_tail_integrable A n t) S]
  exact tsum_congr (fun n=>actual_split_damp_term_tail_value A n t)

theorem actual_split_physical_tail_damped2(a b α:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){t:ℝ}(T:0≤t):
    actualSplitPhysicalTail a b α t=(2/Real.pi)*damped 2 (actualSplitDiskCoefficient a b α) t:=by
  unfold actualSplitPhysicalTail
  have E:actualSplitPhysicalDefect a b α=ᵐ[volume.restrict (Ioi t)]
      fun u=>(2/Real.pi)*damped 1 (actualSplitDiskCoefficient a b α) u:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
    exact actual_split_defect_damped1 a b α P A (T.trans_lt U)
  rw [integral_congr_ae E,integral_const_mul,
    actual_split_damped1_tail _ (actual_split_disk_coefficient_bound a b α) T]

theorem actual_split_four_positive_phase_angles(a b α:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    (b+α)∈Icc 0 (2*Real.pi)∧(Real.pi-b+α)∈Icc 0 (2*Real.pi)∧
      (a-α)∈Icc 0 (2*Real.pi)∧(Real.pi-a-α)∈Icc 0 (2*Real.pi):=by
  exact ⟨⟨by linarith [A.1],by linarith [A.2,P.2.1,P.2.2.2,Real.pi_pos]⟩,
    ⟨by linarith [A.1,P.2.2.2],by linarith [A.2,P.1,P.2.1,P.2.2.1,Real.pi_pos]⟩,
    ⟨by linarith [A.2],by linarith [A.1,P.2.1,P.2.2.2,Real.pi_pos]⟩,
    ⟨by linarith [A.2,P.2.1],by linarith [A.1,P.2.2.1,P.2.2.2,P.1,Real.pi_pos]⟩⟩

theorem actual_split_centered_cubic_sum(a b α:ℝ):
    g 1 Real.pi (b+α)+g 1 Real.pi (Real.pi-b+α)+g 1 Real.pi (a-α)+g 1 Real.pi (Real.pi-a-α)=
      bethePoly (actualSplitCenteredCharges a b) α:=by
  unfold bethePoly actualSplitCenteredCharges g
  dsimp
  ring

theorem actual_split_physical_kernel_mass(a b α:ℝ)(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b):
    (∫t:ℝ,actualSplitPhysicalKernel a b α t)=bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi):=by
  let C:=actualSplitDiskCoefficient a b α
  have E:actualSplitPhysicalTail a b α=ᵐ[volume.restrict (Ioi (0:ℝ))]
    fun t=>(2/Real.pi)*damped 2 C t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact actual_split_physical_tail_damped2 a b α P A T.le
  obtain ⟨B1,B2,B3,B4⟩:=actual_split_four_positive_phase_angles a b α P A
  have F1:=tri_fourier B1.1 B1.2
  have F2:=tri_fourier B2.1 B2.2
  have F3:=tri_fourier B3.1 B3.2
  have F4:=tri_fourier B4.1 B4.2
  have H:HasSum (fun n:ℕ=>C n/(n:ℝ)^3) (bethePoly (actualSplitCenteredCharges a b) α/8):=by
    have Q:=(((F1.add F2).add F3).add F4).div_const 4
    convert Q using 1
    · funext n
      unfold C actualSplitDiskCoefficient
      ring
    · rw [←actual_split_centered_cubic_sum]
      ring
  unfold actualSplitPhysicalKernel
  rw [integral_comp_abs,integral_congr_ae E,integral_const_mul,
    integrated_series (by decide:0<2) C (actual_split_disk_coefficient_bound a b α),H.tsum_eq]
  ring

theorem actual_split_physical_kernel_mass_original(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi)(α:ℝ)
    (A:α∈actualSplitAllowedAngles (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    (∫t:ℝ,actualSplitPhysicalKernel (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) α t)=
      bethePoly (actualSplitOrderedCharges θ) (actualSplitAngleCenter θ+α)/(2*Real.pi):=by
  rw [actual_split_physical_kernel_mass _ _ _ (actual_split_centered_parameters θ P Bal).1 A,
    actual_split_centered_bethe_polynomial θ Bal α]

#print axioms actual_split_physical_kernel_mass
#print axioms actual_split_physical_kernel_mass_original
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
