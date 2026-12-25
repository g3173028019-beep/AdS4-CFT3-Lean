import AdS4CFT3.M2AllRankIntegratedSourceTower
/-! # Mixed FI charge / thermal mass insertions, before any saddle
Every FI derivative inserts −i times the original unbounded total
Cartan charge. Every displacement derivative acts instead on the
bounded thermal contact polynomial. These are different random
variables: their mixed expectation is not a product of independent
measurements. The sole analytic input here is integrability of all
powers of the old positive minor; a separate physical bridge supplies
its already proven exponential-tail estimate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Oscillatory QuantumGas MassGas MeasureTheory Filter
variable {N:ℕ}

def nativeMomentCondition (N:ℕ):Prop:=∀r:ℕ,Integrable (fun x:Vec N=>|total x|^r*minor 1 x)
def phaseCharge (x:Vec N):ℂ:= -(total x:ℂ)*Complex.I
def mixedDensity (r s:ℕ)(ζ b:ℝ)(x:Vec N):ℂ:=
  gasWeight ζ x*(phaseCharge x^r*(weightedContact s b x:ℂ))
def mixedSource (N r s:ℕ)(ζ b:ℝ):ℂ:=(N.factorial:ℂ)⁻¹*∫x:Vec N,mixedDensity r s ζ b x

theorem charge_norm (x:Vec N):‖phaseCharge x‖=|total x|:=by
  simp [phaseCharge,Complex.norm_real,Real.norm_eq_abs]
theorem genuine_FI_character_derivative (ζ:ℝ)(x:Vec N):
    HasDerivAt (fun t:ℝ=>twist (-t) x) (twist (-ζ) x*phaseCharge x) ζ:=by
  have phase(t:ℝ):twist (-t) x=Complex.exp (((t*(-total x):ℝ):ℂ)*Complex.I):=by
    unfold twist char;rw [mul_neg,neg_mul]
  simp only [phase]
  have h:=((((hasDerivAt_id' ζ).mul_const (-total x)).ofReal_comp.mul_const Complex.I).cexp)
  apply h.congr_deriv;unfold phaseCharge;push_cast;ring

theorem density_spatial_cont (r s:ℕ)(ζ b:ℝ):Continuous (@mixedDensity N r s ζ b):=by
  have charge:Continuous (@phaseCharge N):=(Complex.continuous_ofReal.comp (@total_cont N)).neg.mul continuous_const
  have gas:Continuous (@gasWeight N ζ):=(twist_cont _).mul (Complex.continuous_ofReal.comp (continuous_minor (k:=1) (by decide)))
  exact gas.mul ((charge.pow r).mul (Complex.continuous_ofReal.comp ((all_order_majorants s).spatial b)))

theorem native_mixed_norm (r s:ℕ)(ζ b:ℝ)(x:Vec N):
    ‖mixedDensity r s ζ b x‖=(|total x|^r*minor 1 x)*|weightedContact s b x|:=by
  simp only [mixedDensity,gasWeight,norm_mul,norm_pow,charge_norm,twist_norm,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1];ring

theorem mixed_envelope (r s:ℕ):∃C:ℝ,0≤C∧∀ζ b (x:Vec N),
    ‖mixedDensity r s ζ b x‖≤(|total x|^r*minor 1 x)*C:=by
  obtain ⟨C,lo,hi⟩:=(all_order_majorants (N:=N) s).finite
  refine ⟨C,lo,fun ζ b x=>?_⟩;rw [native_mixed_norm]
  exact mul_le_mul_of_nonneg_left (hi b x) (mul_nonneg (pow_nonneg (abs_nonneg _) _) (minor_bounds (k:=1) (by decide) x).1)

theorem finite_mixed_density (mom:nativeMomentCondition N)(r s:ℕ)(ζ b:ℝ):Integrable (@mixedDensity N r s ζ b):=by
  obtain ⟨C,_,hi⟩:=mixed_envelope (N:=N) r s
  exact ((mom r).mul_const C).mono' (density_spatial_cont r s ζ b).aestronglyMeasurable (.of_forall (hi ζ b))

theorem microscopic_electric_step (r s:ℕ)(ζ b:ℝ)(x:Vec N):
    HasDerivAt (fun t=>mixedDensity r s t b x) (mixedDensity (r+1) s ζ b x) ζ:=by
  have h:=((genuine_FI_character_derivative ζ x).mul_const (minor 1 x:ℂ)).mul_const
      (phaseCharge x^r*(weightedContact s b x:ℂ))
  apply h.congr_deriv;unfold mixedDensity gasWeight;rw [pow_succ];ring

theorem microscopic_displacement_step (r s:ℕ)(ζ b:ℝ)(x:Vec N):
    HasDerivAt (fun t=>mixedDensity r s ζ t x) (mixedDensity r (s+1) ζ b x) b:=by
  exact ((every_configuration_jet s x b).ofReal_comp.const_mul (phaseCharge x^r)).const_mul (gasWeight ζ x)

theorem integrated_electric_step (mom:nativeMomentCondition N)(r s:ℕ)(ζ b:ℝ):
    HasDerivAt (fun t=>mixedSource N r s t b) (mixedSource N (r+1) s ζ b) ζ:=by
  obtain ⟨C,_,bound⟩:=mixed_envelope (N:=N) (r+1) s
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x=>mixedDensity r s t b x) (F':=fun t x=>mixedDensity (r+1) s t b x)
    (s:=Set.univ) (μ:=volume) (bound:=fun x:Vec N=>(|total x|^(r+1)*minor 1 x)*C)
    (univ_mem (f:=𝓝 ζ)) (.of_forall (fun t=>(density_spatial_cont r s t b).aestronglyMeasurable))
    (finite_mixed_density mom r s ζ b) (density_spatial_cont _ _ ζ b).aestronglyMeasurable
    (.of_forall (fun x t _=>bound t b x)) ((mom _).mul_const C)
    (.of_forall (fun x t _=>microscopic_electric_step r s t b x))
  exact h.2.const_mul _

theorem integrated_displacement_step (mom:nativeMomentCondition N)(r s:ℕ)(ζ b:ℝ):
    HasDerivAt (mixedSource N r s ζ) (mixedSource N r (s+1) ζ b) b:=by
  obtain ⟨C,_,bound⟩:=mixed_envelope (N:=N) r (s+1)
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x=>mixedDensity r s ζ t x) (F':=fun t x=>mixedDensity r (s+1) ζ t x)
    (s:=Set.univ) (μ:=volume) (bound:=fun x:Vec N=>(|total x|^r*minor 1 x)*C)
    (univ_mem (f:=𝓝 b)) (.of_forall (fun t=>(density_spatial_cont r s ζ t).aestronglyMeasurable))
    (finite_mixed_density mom r s ζ b) (density_spatial_cont _ _ ζ b).aestronglyMeasurable
    (.of_forall (fun x t _=>bound ζ t x)) ((mom _).mul_const C)
    (.of_forall (fun x t _=>microscopic_displacement_step r s ζ t x))
  exact h.2.const_mul _

theorem original_zero_mixed_grade (ζ b:ℝ):mixedSource N 0 0 ζ b=shiftedPartition N ζ b:=by
  simp only [mixedSource,mixedDensity,pow_zero,one_mul,weight_at_zero_degree,integral_uses_original_kernel,unnormalized]

theorem every_thermal_partial (mom:nativeMomentCondition N)(r s d:ℕ)(ζ:ℝ):
    iteratedDeriv d (mixedSource N r s ζ)=mixedSource N r (s+d) ζ:=by
  induction d with
  | zero=>simp
  | succ d ih=>rw [iteratedDeriv_succ,ih];exact funext (fun b=>(integrated_displacement_step mom r (s+d) ζ b).deriv)

theorem every_electric_partial (mom:nativeMomentCondition N)(r s d:ℕ)(b:ℝ):
    iteratedDeriv d (fun ζ=>mixedSource N r s ζ b)=(fun ζ=>mixedSource N (r+d) s ζ b):=by
  induction d with
  | zero=>simp
  | succ d ih=>rw [iteratedDeriv_succ,ih];exact funext (fun ζ=>(integrated_electric_step mom (r+d) s ζ b).deriv)

theorem true_mixed_partial_operators (mom:nativeMomentCondition N)(r s:ℕ)(ζ b:ℝ):
    iteratedDeriv r (fun z=>iteratedDeriv s (shiftedPartition N z) b) ζ=mixedSource N r s ζ b ∧
    iteratedDeriv s (fun t=>iteratedDeriv r (fun z=>shiftedPartition N z t) ζ) b=mixedSource N r s ζ b:=by
  have eq:shiftedPartition N=mixedSource N 0 0:=funext (fun z=>funext (fun t=>(original_zero_mixed_grade z t).symm))
  rw [eq];simp only [every_thermal_partial mom,every_electric_partial mom,Nat.zero_add,and_self]

#print axioms integrated_electric_step
#print axioms true_mixed_partial_operators
end AdS4CFT3.M2AllRankOrdered
