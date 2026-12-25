import AdS4CFT3.MassGasCanonical
import AdS4CFT3.QuantumFreeEnergyLower
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.Variance

/-! # The actual finite-rank probability law and its moments

The nonnegative Fredholm minor divided by its strictly positive integral
defines a probability measure. Exponential decay of the sech factors
gives all polynomial moments of the total eigenvalue. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def mass (k n : ℕ) : ℝ := ∫ x : Vec n,minor k x
lemma mass_pos {k : ℕ} (hk : 0<k) (n : ℕ) : 0<mass k n := by
  have h:=fredholm_pos hk n
  change 0<mass k n/(n.factorial:ℝ) at h
  exact (div_pos_iff_of_pos_right (by positivity)).mp h

def dens (k n : ℕ) (x : Vec n) := ENNReal.ofReal (minor k x/mass k n)
def ensemble (k n : ℕ) : Measure (Vec n) := volume.withDensity (dens k n)
lemma dens_meas {k : ℕ} (hk : 0<k) (n : ℕ) : Measurable (dens k n) :=
  ENNReal.measurable_ofReal.comp ((continuous_minor hk).div_const _).measurable
lemma dens_real {k n : ℕ} (hk : 0<k) (x : Vec n) : (dens k n x).toReal=minor k x/mass k n := by
  rw [dens,ENNReal.toReal_ofReal (div_nonneg (minor_bounds hk x).1 (mass_pos hk n).le)]

theorem probability {k : ℕ} (hk : 0<k) (n : ℕ) : IsProbabilityMeasure (ensemble k n) where
  measure_univ := by
    rw [ensemble,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    unfold dens
    rw [←ofReal_integral_eq_lintegral_ofReal ((minor_integrable (n:=n) hk).div_const _)
      (.of_forall fun x=>div_nonneg (minor_bounds hk x).1 (mass_pos hk n).le),integral_div]
    change ENNReal.ofReal (mass k n/mass k n)=1
    simp [(mass_pos hk n).ne']

lemma ensemble_integral {k n : ℕ} (hk : 0<k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec n→E) :
    (∫ x,f x ∂ensemble k n)=∫ x,(minor k x/mass k n) • f x := by
  rw [ensemble,integral_withDensity_eq_integral_toReal_smul (dens_meas hk n) (.of_forall fun _=>ENNReal.ofReal_lt_top)];simp only [dens_real hk]

lemma boltz_sandwich (x : ℝ) : boltz x ≤ exp (-|x|/2) ∧ exp (-|x|/2) ≤ 2*boltz x := by
  let t:=|x|/2
  have ht : 0≤t := by dsimp [t];positivity
  have he : boltz x=1/(exp t+exp (-t)) := by
    unfold boltz; rw [← cosh_abs (x:=x/2),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),cosh_eq]
    dsimp [t]; ring
  rw [he,show -|x|/2 = -t by dsimp [t]; ring,exp_neg]
  constructor
  · rw [one_div]
    exact inv_anti₀ (exp_pos t) (le_add_of_nonneg_right (by positivity))
  · have hh : (exp t)⁻¹≤exp t := by rw [←exp_neg]; exact exp_le_exp.mpr (by linarith)
    calc
      (exp t)⁻¹ = 1/exp t := by rw [one_div]
      _ ≤ 2/(exp t+(exp t)⁻¹) := by apply (div_le_div_iff₀ (exp_pos t) (by positivity)).mpr;linarith
      _ = _ := by ring

def tilted (k : ℕ) (x : ℝ) := exp (|x|/4)*weight k x
lemma tilted_int {k : ℕ} (hk : 0<k) : Integrable (tilted k) := by
  have hr : (0:ℝ)<k := by exact_mod_cast hk
  have H := (integrable_comp_mul_left_iff boltz (R:=1/2) (by norm_num)).2 boltz_integrable
  apply (H.const_mul (2/(4*π*(k:ℝ)))).mono'
  · have hc : Continuous (tilted k) := by unfold tilted weight boltz; fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold tilted;exact mul_nonneg (exp_pos _).le (weight_pos hk _).le)]
    have hlo := (boltz_sandwich ((1/2)*x)).2
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hlo
    calc tilted k x = (exp (|x|/4)*boltz x)/(4*π*k) := by unfold tilted weight; ring
         _ ≤ (exp (|x|/4)*exp (-|x|/2))/(4*π*k) := by gcongr; exact (boltz_sandwich x).1
         _ = exp (-|x|/4)/(4*π*k) := by rw [←exp_add];congr 2;ring
         _ ≤ (2*boltz ((1/2)*x))/(4*π*k) := by
              apply div_le_div_of_nonneg_right _ (by positivity); convert hlo using 2; ring
         _ = _ := by ring

lemma pow_envelope (p : ℕ) {u : ℝ} (hu : 0≤u) :
    u^p ≤ (4^p*(p.factorial:ℝ))*exp (u/4) := by
  have hf : (0:ℝ)<p.factorial := by positivity
  have H := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (u/4) (show 0≤u/4 by positivity) p)
  calc
    u^p = 4^p*(u/4)^p := by rw [←mul_pow];congr 1;ring
    _ ≤ 4^p*(exp (u/4)*(p.factorial:ℝ)) := by gcongr
    _ = _ := by ring

theorem moments_int {k : ℕ} (hk : 0<k) (n p : ℕ) :
    Integrable (fun x : Vec n=> |total x|^p*minor k x) := by
  have hT : Integrable (fun x : Vec n=>∏i,tilted k (x i)) :=
    Integrable.fintype_prod (f:=fun (_:Fin n) t=>tilted k t) (fun _=>tilted_int hk)
  apply (hT.const_mul ((4:ℝ)^p*(p.factorial:ℝ))).mono'
  · exact (((@total_cont n).abs.pow p).mul (continuous_minor hk)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (minor_bounds hk x).1)]
    let C:ℝ:=4^p*(p.factorial:ℝ)
    have hc : 0≤C := by dsimp [C]; positivity
    have hs : |total x|≤∑i,|x i| := Finset.abs_sum_le_sum_abs x Finset.univ
    calc
      _ ≤ (C*exp (|total x|/4))*(∏i,weight k (x i)) :=
        mul_le_mul_of_nonneg (pow_envelope p (abs_nonneg _)) (minor_bounds hk x).2 (pow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg (fun i _ => (weight_pos hk (x i)).le))
      _ ≤ (C*exp ((∑i,|x i|)/4))*(∏i,weight k (x i)) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _=>(weight_pos hk (x i)).le))
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc
      _ = _ := by simp only [tilted,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_div];ring

def observable {n:ℕ} (x : Vec n) := -total x/2
def law (k n : ℕ) : Measure ℝ := (ensemble k n).map observable
lemma obs_cont {n : ℕ} : Continuous (@observable n) := (@total_cont n).neg.div_const _

lemma law_prob {k : ℕ} (hk : 0<k) (n : ℕ) : IsProbabilityMeasure (law k n) := by
  have := probability hk n
  unfold law
  infer_instance

theorem char_representation {k : ℕ} (hk:0<k) (n : ℕ) (m : ℝ) :
    partition k n m=(fredholmCoefficient k n:ℂ)*charFun (law k n) m := by
  rw [charFun_apply_real,law,integral_map (@obs_cont n).measurable.aemeasurable (by fun_prop),ensemble_integral hk]
  have he (x : Vec n) : (minor k x/mass k n) • Complex.exp ((m:ℂ)*(observable x:ℂ)*Complex.I) =
      (mass k n:ℂ)⁻¹*(twist (-m/2) x*(minor k x:ℂ)) := by
    have hh : (m:ℂ)*(observable x:ℂ) = ((-m/2*total x:ℝ):ℂ) := by unfold observable;push_cast;ring
    rw [hh,Complex.real_smul]; unfold twist char;push_cast;ring
  simp_rw [he,integral_const_mul]
  unfold partition
  change _=((mass k n/(n.factorial:ℝ):ℝ):ℂ)*_
  push_cast
  field_simp [show (mass k n:ℂ)≠0 by exact_mod_cast (mass_pos hk n).ne',show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]

end AdS4CFT3.MassGas
