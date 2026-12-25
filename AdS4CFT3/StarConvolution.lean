import AdS4CFT3.ScalarKernelMass
import AdS4CFT3.JacobiNorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A convergent three-dimensional conformal two-propagator integral
Feynman parametrization, the actual EAdS₄ Poisson mass, and an endpoint
beta integral give π³/|a-b| without a distributional extension. -/
namespace AdS4CFT3.StarConvolution
open CFT Scalar MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def mix (A B s : ℝ) := s*A+(1-s)*B
def J (s : ℝ) := 1/sqrt (s*(1-s))
abbrev I := Ioo (0:ℝ) 1

theorem mix_pos {A B : ℝ} (ha : 0<A) (hb : 0<B) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : 0<mix A B s := by
  have hm := lt_min ha hb
  have hh := add_le_add (mul_le_mul_of_nonneg_left (min_le_left A B) hs.1)
    (mul_le_mul_of_nonneg_left (min_le_right A B) (sub_nonneg.mpr hs.2))
  dsimp [mix];nlinarith only [hh,hm]

theorem feynman {A B : ℝ} (ha : 0<A) (hb : 0<B) :
    (∫ s in I,1/(mix A B s)^2)=(A*B)⁻¹ := by
  have h0 : IntervalIntegrable (fun s:ℝ=>1/(mix A B s)^2) volume 0 1 :=
    (continuousOn_const.div ((by unfold mix;fun_prop : Continuous (mix A B)).pow 2).continuousOn
      (fun s hs=>pow_ne_zero 2 (mix_pos ha hb (by simpa [uIcc_of_le zero_le_one] using hs)).ne')).intervalIntegrable
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) : HasDerivAt (fun t:ℝ=>t/(B*mix A B t)) (1/(mix A B s)^2) s := by
    have hpos := mix_pos ha hb (by simpa [uIcc_of_le zero_le_one] using hs)
    have hmix : HasDerivAt (mix A B) (A-B) s := by
      apply (((hasDerivAt_id' s).mul_const A).add (((hasDerivAt_id' s).const_sub 1).mul_const B)).congr_deriv;ring
    have h := (hasDerivAt_id' s).fun_div (hmix.const_mul B) (mul_ne_zero hb.ne' hpos.ne')
    apply h.congr_deriv;field_simp [hb.ne',hpos.ne'];unfold mix;ring
  rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd h0];simp [mix,mul_comm]

theorem arcsine : (∫ s in I,J s)=π := by
  have eq (s:ℝ) (hs:s∈I) : J s=s^((1/2:ℝ)-1)*(1-s)^((1/2:ℝ)-1) := by
    rw [J,sqrt_mul hs.1.le,show (1/2:ℝ)-1= -(1/2) by norm_num,rpow_neg hs.1.le,
      rpow_neg (sub_nonneg.mpr hs.2.le),←sqrt_eq_rpow,←sqrt_eq_rpow];ring
  rw [setIntegral_congr_fun measurableSet_Ioo eq,restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    JacobiNorm.beta_integral (by norm_num) (by norm_num),Gamma_one_half_eq,show (1/2:ℝ)+1/2=1 by norm_num,Gamma_one,div_one,
    ←sq,sq_sqrt pi_pos.le]

theorem J_integrable : IntegrableOn J I := by
  by_contra hh;exact Real.pi_ne_zero (arcsine.symm.trans (integral_undef hh))

theorem centered {m : ℝ} (hm : 0<m) (p : E3) :
    (∫ x:E3,1/(dist x p^2+m^2)^2)=π^2/m := by
  have hh:=boundaryPeak_integral (d:=2) (by norm_num) hm p
  have he (x:E3) : boundaryPeak 2 m p x=(m/π^2)*(1/(dist x p^2+m^2)^2) := by
    rw [boundaryPeak,kernelMass_two,scalarBulkKernel_formula 2 hm,dist_comm p x,
      show (2:ℝ)-3= -1 by norm_num,rpow_neg_one,rpow_two]
    field_simp [hm.ne',pi_pos.ne'] <;>ring
  simp_rw [he] at hh;rw [integral_const_mul] at hh
  field_simp [pi_pos.ne',hm.ne'] at hh ⊢;linear_combination hh

def F (a b : E3) (s : ℝ) (x : E3) := 1/(mix (dist x a^2) (dist x b^2) s)^2

theorem complete_square (a b x : E3) (s : ℝ) :
    mix (dist x a^2) (dist x b^2) s=dist x (s • a+(1-s) • b)^2 +s*(1-s)*dist a b^2 := by
  unfold mix;simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three];ring

theorem spatial {a b : E3} (hab : a≠b) {s : ℝ} (hs : s∈I) :
    (∫ x:E3,F a b s x)=(π^2/dist a b)*J s := by
  have hsq:=mul_pos hs.1 (sub_pos.mpr hs.2)
  have hm := mul_pos (sqrt_pos.mpr hsq) (dist_pos.mpr hab)
  have he x : F a b s x=1/(dist x (s • a+(1-s) • b)^2+(sqrt (s*(1-s))*dist a b)^2)^2 := by
    rw [F,complete_square,mul_pow,sq_sqrt hsq.le]
  simp_rw [he];rw [centered hm];unfold J;ring

theorem abs_fubini {a b : E3} (hab : a≠b) :
    Integrable (Function.uncurry (F a b)) ((volume.restrict I).prod volume) := by
  have hm : Measurable (Function.uncurry (F a b)) := by unfold Function.uncurry F mix;fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr;constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_contra hn;change ¬Integrable (F a b s) at hn;have h:=spatial hab hs;rw [integral_undef hn] at h
    have hp : 0<(π^2/dist a b)*J s:=mul_pos (div_pos (sq_pos_of_pos pi_pos) (dist_pos.mpr hab))
      (one_div_pos.mpr (sqrt_pos.mpr (mul_pos hs.1 (sub_pos.mpr hs.2))))
    linarith
  · apply (J_integrable.const_mul (π^2/dist a b)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have he x : ‖Function.uncurry (F a b) (s,x)‖=F a b s x := by
      rw [Real.norm_eq_abs];apply abs_of_nonneg;unfold Function.uncurry F;positivity
    simp_rw [he];exact (spatial hab hs).symm

/-- The real convolution of the two alternate-quantization kernels is
finite and evaluated at every pair of distinct physical points. -/
theorem integral {a b : E3} (hab : a≠b) :
    (∫ x:E3,1/(dist x a^2*dist x b^2))=π^3/dist a b := by
  calc
    _=∫ x:E3,∫ s in I,F a b s x := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne a,volume.ae_ne b] with x hxa hxb
      simpa only [one_div,F] using (feynman (sq_pos_of_pos (dist_pos.mpr hxa)) (sq_pos_of_pos (dist_pos.mpr hxb))).symm
    _=∫ s in I,∫ x:E3,F a b s x := (integral_integral_swap (abs_fubini hab)).symm
    _=∫ s in I,(π^2/dist a b)*J s := setIntegral_congr_fun measurableSet_Ioo (fun s hs=>spatial hab hs)
    _=_ := by rw [integral_const_mul,arcsine];ring

#print axioms integral
end
end AdS4CFT3.StarConvolution
