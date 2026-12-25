import AdS4CFT3.M2TopologicalFIRayHessian
/-! # Tensor insertions in the original all-level two-mass ABJM integral
The two independent charges are conjugate to different dual Cartan
copies. Each additional m_A or m_B derivative inserts the corresponding
unbounded total electric momentum. Absolute estimates incorporate both
momenta simultaneously, uniformly over the real mass plane and over
all the angular permutations, for any fixed rank and finite order. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def oneElectric (q:Vec n):ℂ:=((-π*total q:ℝ):ℂ)*Complex.I
def jointMassPhase (a b:ℝ)(w:DVec n):ℂ:=twist (-π*b) w.1*twist (-π*a) w.2
def doubleInsertion (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ)(w:DVec n):ℂ:=
  pairKernel l ρ w*jointMassPhase a b w*(oneElectric w.2^r*oneElectric w.1^s)
def fullMassMoment (k n r s:ℕ)(a b:ℝ):ℂ:=
  ((n.factorial:ℂ)*(k:ℂ)^n)⁻¹*∑ρ:Perm n,sgn ρ*∫w:DVec n,doubleInsertion (csLevel k) ρ r s a b w

theorem both_dual_phases_are_actual (a b:ℝ)(w:DVec n):
    jointMassPhase a b w=char 1 (probe (-π*b) (-π*a) w):=by
  simp only [jointMassPhase,twist,char,probe,one_mul,←Complex.exp_add]
  congr 1;push_cast;ring

theorem empty_double_insertion_original (k n:ℕ)(a b:ℝ):
    fullMassMoment k n 0 0 a b=spectralTwoMass k n a b:=by
  calc
    _=rayGrade k n a b 0 1:=by
      simp only [fullMassMoment,rayGrade,rayMoment,doubleInsertion,rayTerm,
        both_dual_phases_are_actual,pow_zero,one_mul,mul_one]
    _=_:=by simpa only [mul_one] using canonical_zero_ray k n a b 1

theorem microscopic_charge_tail (q:Vec n)(r:ℕ):
    ‖oneElectric q‖^r≤(π^r*(r.factorial:ℝ))*exp |total q|:=by
  have E:|total q| ^ r≤exp |total q| *(r.factorial:ℝ):=
    (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (abs_nonneg _) r)
  have p:=mul_le_mul_of_nonneg_left E (pow_nonneg pi_pos.le r)
  simp only [oneElectric,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_pos pi_pos,mul_pow]
  linarith only [p]

def electricConstant (r s:ℕ):ℝ:=(π^r*(r.factorial:ℝ))*(π^s*(s.factorial:ℝ))
def tensorMajorant (n r s:ℕ)(w:DVec n):ℝ:=electricConstant r s*(dualTail w.1*dualTail w.2)

theorem current_tensor_estimate (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ)(w:DVec n):
    ‖doubleInsertion l ρ r s a b w‖≤tensorMajorant n r s w:=by
  have kernel:‖pairKernel l ρ w‖=‖dualSingle w.1‖*‖dualSingle w.2‖:=by
    simp [pairKernel,dualW,chars,norm_prod,char_norm]
  have phase:‖jointMassPhase a b w‖=1:=by simp only [jointMassPhase,norm_mul,twist_norm,one_mul]
  have c:=mul_le_mul (microscopic_charge_tail w.2 r) (microscopic_charge_tail w.1 s)
    (pow_nonneg (norm_nonneg _) _) (mul_nonneg (mul_nonneg (pow_nonneg pi_pos.le _) (by positivity)) (exp_pos _).le)
  simp only [doubleInsertion,norm_mul,norm_pow,kernel,phase,mul_one]
  calc _≤(‖dualSingle w.1‖*‖dualSingle w.2‖)*
          ((π^r*(r.factorial:ℝ)*exp |total w.2|) * (π^s*(s.factorial:ℝ)*exp |total w.1|)):=
         mul_le_mul_of_nonneg_left c (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       _=_:=by unfold tensorMajorant dualTail electricConstant;ring

theorem tensorMajorant_integrable (n r s:ℕ):Integrable (tensorMajorant n r s):=by
  have base:Integrable (fun w:DVec n=>dualTail w.1*dualTail w.2):=by
    rw [Measure.volume_eq_prod];exact (dual_tail_integrable n).mul_prod (dual_tail_integrable n)
  exact base.const_mul _

theorem continuous_double_insertion (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ):
    Continuous (doubleInsertion l ρ r s a b):=by
  unfold doubleInsertion pairKernel jointMassPhase oneElectric twist char chars dualW dualSingle relFreq total;fun_prop

theorem double_insertion_integrable (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ):
    Integrable (doubleInsertion l ρ r s a b):=
  (tensorMajorant_integrable n r s).mono' (continuous_double_insertion l ρ r s a b).aestronglyMeasurable
    (.of_forall (current_tensor_estimate l ρ r s a b))

theorem one_charge_character (q:Vec n)(u:ℝ):
    HasDerivAt (fun t:ℝ=>twist (-π*t) q) (twist (-π*u) q*oneElectric q) u:=by
  have h:=((((hasDerivAt_id' u).const_mul (-π)).mul_const (total q)).ofReal_comp.mul_const Complex.I).cexp
  apply h.congr_deriv;simp only [twist,char,oneElectric];push_cast;ring

theorem actual_A_inserts_lower (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ)(w:DVec n):
    HasDerivAt (fun t=>doubleInsertion l ρ r s t b w) (doubleInsertion l ρ (r+1) s a b w) a:=by
  have h:=(((one_charge_character w.2 a).const_mul (twist (-π*b) w.1)).const_mul (pairKernel l ρ w)).mul_const
    (oneElectric w.2^r*oneElectric w.1^s)
  apply h.congr_deriv;simp only [doubleInsertion,jointMassPhase,pow_succ];ring

theorem actual_B_inserts_upper (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ)(w:DVec n):
    HasDerivAt (fun t=>doubleInsertion l ρ r s a t w) (doubleInsertion l ρ r (s+1) a b w) b:=by
  have h:=(((one_charge_character w.1 b).mul_const (twist (-π*a) w.2)).const_mul (pairKernel l ρ w)).mul_const
    (oneElectric w.2^r*oneElectric w.1^s)
  apply h.congr_deriv;simp only [doubleInsertion,jointMassPhase,pow_succ];ring

#print axioms empty_double_insertion_original
#print axioms double_insertion_integrable
end AdS4CFT3.MassGas.TwoSource
