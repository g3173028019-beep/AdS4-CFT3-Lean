import AdS4CFT3.MassGasFourMoments
import Mathlib.Probability.Moments.MGFAnalytic

/-! # Positive imaginary-mass deformation and analytic continuation
For |w|<1 the mass m=iw yields an absolutely convergent positive
ensemble, not a formal continuation of the free energy. No assertion
about analytic continuation or differentiation of the large-N limit
is made here. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

def trap (w t:ℝ) := |t|-w*t
lemma trap_lo (w t:ℝ) : (1-|w|)*|t|≤trap w t := by
  have h:=le_abs_self (w*t);rw [abs_mul] at h;unfold trap;linarith
lemma trap_nonneg {w:ℝ} (hw:|w|≤1) (t:ℝ) : 0≤trap w t := (mul_nonneg (sub_nonneg.mpr hw) (abs_nonneg t)).trans (trap_lo w t)
def particle (k:ℕ) (w t:ℝ) := exp (w*t/2)*weight k t
lemma particle_int {k:ℕ} (hk:0<k) {w:ℝ} (hw:|w|<1) : Integrable (particle k w) := by
  have hr:0<(k:ℝ) := by exact_mod_cast hk
  have hb:0<1-|w| := sub_pos.mpr hw
  have h:=((integrable_comp_mul_left_iff boltz (R:=1-|w|) hb.ne').mpr boltz_integrable).const_mul (2/(4*π*k))
  apply h.mono' (show Continuous (particle k w) from by unfold particle weight boltz;fun_prop (disch:=intros;positivity)).aestronglyMeasurable
  apply Eventually.of_forall;intro t
  change ‖exp (w*t/2)*weight k t‖≤2/(4*π*k)*boltz ((1-|w|)*t)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (weight_pos hk _).le),weight]
  have he : w*t/2+ -|t|/2 ≤ -|(1-|w|)*t|/2 := by
    rw [abs_mul,abs_of_pos hb];have hh:=trap_lo w t;unfold trap at hh;linarith
  calc _ ≤ exp (w*t/2)*exp (-|t|/2)/(4*π*k) := by rw [←mul_div_assoc];gcongr;exact (boltz_sandwich t).1
       _ ≤ exp (-|(1-|w|)*t|/2)/(4*π*k) := by rw [←exp_add];gcongr
       _ ≤ (2*boltz ((1-|w|)*t))/(4*π*k) := by gcongr;exact (boltz_sandwich _).2
       _ = _ := by ring

def maskedMinor {n:ℕ} (k:ℕ) (w:ℝ) (x:Vec n) := exp (w*total x/2)*minor k x
lemma mask_int {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) : Integrable (maskedMinor (n:=n) k w) := by
  have h:=Integrable.fintype_prod (f:=fun (_:Fin n) t=>particle k w t) (μ:=fun _=>volume) (fun _=>particle_int hk hw)
  have hc : Continuous (maskedMinor (n:=n) k w) := (Real.continuous_exp.comp ((continuous_const.mul total_cont).div_const 2)).mul (continuous_minor hk)
  apply h.mono' hc.aestronglyMeasurable;apply Eventually.of_forall;intro x
  rw [Real.norm_of_nonneg (show 0≤maskedMinor k w x from mul_nonneg (exp_pos _).le (minor_bounds hk x).1)]
  simp only [particle,Finset.prod_mul_distrib,←Real.exp_sum,←Finset.sum_div,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (minor_bounds hk x).2 (exp_pos _).le

def Z (k n:ℕ) (w:ℝ) := (∫x:Vec n,maskedMinor k w x)/(n.factorial:ℝ)
def free (k n:ℕ) (w:ℝ) := -log (Z k n w)
def complexZ (k n:ℕ) (m:ℂ) := (fredholmCoefficient k n:ℂ)*
    complexMGF observable (ensemble k n) (m*Complex.I)
lemma mgf_identity {k:ℕ} (hk:0<k) (n:ℕ) (w:ℝ) :
    Z k n w=fredholmCoefficient k n*mgf observable (ensemble k n) (-w) := by
  rw [mgf,ensemble_integral hk]
  have he (x:Vec n) : (minor k x/mass k n) • exp (-w*observable x)=maskedMinor k w x/mass k n := by
    rw [smul_eq_mul,observable,maskedMinor,show -w*(-total x/2)=w*total x/2 by ring];ring
  simp_rw [he,integral_div];unfold Z
  change _=(mass k n/(n.factorial:ℝ))*_
  field_simp [(mass_pos hk n).ne']
lemma strip_mem {k:ℕ} (hk:0<k) (n:ℕ) {u:ℝ} (hu:|u|<1) :
    u∈interior (integrableExpSet (@observable n) (ensemble k n)) := by
  have hs : Ioo (-1:ℝ) 1 ⊆ integrableExpSet (@observable n) (ensemble k n) := by
    intro v hv
    change Integrable (fun x:Vec n=>exp (v*observable x)) (ensemble k n)
    rw [ensemble,integrable_withDensity_iff_integrable_smul' (dens_meas hk n) (.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [dens_real hk,smul_eq_mul]
    have he : |-v|<1 := by rw [abs_neg,abs_lt];exact hv
    convert (mask_int hk n he).div_const (mass k n) using 1
    funext x;unfold observable maskedMinor;rw [show v*(-total x/2)= -v*total x/2 by ring];ring
  exact isOpen_Ioo.subset_interior_iff.mpr hs (abs_lt.mp hu)
lemma Zpos {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) : 0<Z k n w := by
  have := probability hk n;rw [mgf_identity hk]
  exact mul_pos (fredholm_pos hk n) (mgf_pos (interior_subset (strip_mem hk n (show |-w|<1 by simpa using hw))))

/-- Agreement on both axes with the same finite-N analytic function. -/
theorem axes {k:ℕ} (hk:0<k) (n:ℕ) (m w:ℝ) :
    complexZ k n m=partition k n m ∧ complexZ k n ((w:ℂ)*Complex.I)=(Z k n w:ℂ) := by
  have := probability hk n
  constructor
  · rw [complexZ,complexMGF_mul_I (@obs_cont n).measurable.aemeasurable,char_representation hk];rfl
  · rw [complexZ,mul_assoc,←sq,Complex.I_sq,mul_neg_one,←Complex.ofReal_neg,complexMGF_ofReal,mgf_identity hk];push_cast;rfl
theorem analytic {k:ℕ} (hk:0<k) (n:ℕ) {m:ℂ} (hm:|m.im|<1) : AnalyticAt ℂ (complexZ k n) m := by
  have h : (m*Complex.I).re∈interior (integrableExpSet (@observable n) (ensemble k n)) := by
    apply strip_mem hk n;simpa [Complex.mul_re] using hm
  have H:= (analyticAt_complexMGF h).comp (f:=fun z:ℂ=>z*Complex.I) (x:=m) (by fun_prop)
  exact analyticAt_const.mul H

lemma energy_eq {k n:ℕ} (hk:0<k) {x:Vec n} (hx:Function.Injective x) (w:ℝ) :
    maskedMinor k w x=(4*π*(k:ℝ))⁻¹^n*exp (-(matrixEnergy k x-w*total x/2)) := by
  rw [maskedMinor,minor_eq_boltzmann hk hx,mul_left_comm,←exp_add];congr 2;ring

end AdS4CFT3.MassGas.Tilt
