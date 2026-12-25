import AdS4CFT3.RealMassScore
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! # Exact Jensen support and Hellmann–Feynman condensate at finite rank
All supporting inequalities concern the physical real integrals themselves. -/
noncomputable section
namespace AdS4CFT3.MassGas.Condensate
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem tangent {k:ℕ} (hk:0<k) (n:ℕ) {s t:ℝ} (hs:0≤s) (ht:0≤t) :
    -log (massQ k n t)+log (massQ k n s)≤(t-s)*chargeQ k n s := by
  let d:=t-s
  let L:=d*chargeQ k n s
  let w:=@W n s (k:ℝ)
  let b:=@B n s (k:ℝ)
  let μ:=ensemble k n
  have hp(x:Vec n):w x*(1+L)-d*(w x*b x)≤exp L*W t k x := by
    have hv:=V_support hs ht (k:ℝ) x
    have hj:=Real.add_one_le_exp (L+V s k x-V t k x)
    have hp':1+L-d*b x≤exp (L+V s k x-V t k x) := by dsimp only [d,b];linarith only [hv,hj]
    have H:=mul_le_mul_of_nonneg_left hp' (show 0≤w x from (exp_pos _).le)
    apply le_trans (le_of_eq (by ring)) (H.trans_eq ?_)
    dsimp only [w,W];rw [←exp_add,←exp_add];congr 1;ring
  have H:=integral_mono (((Wint hk n hs).mul_const (1+L)).sub ((WBint hk n hs).const_mul d)) ((Wint hk n ht).const_mul (exp L)) hp
  change (∫x,w x*(1+L)-d*(w x*b x) ∂μ)≤∫x,exp L*W t k x ∂μ at H
  rw [integral_sub ((Wint hk n hs).mul_const _) ((WBint hk n hs).const_mul _),integral_mul_const,integral_const_mul,integral_const_mul] at H
  change massQ k n s*(1+L)-d*(∫x:Vec n,w x*b x ∂μ)≤exp L*massQ k n t at H
  have he:massQ k n s*L=d*(∫x:Vec n,w x*b x ∂μ) := by dsimp only [L,chargeQ,w,b,μ];field_simp [(mass_posQ hk n hs).ne'] <;> ring
  have hp':massQ k n s≤exp L*massQ k n t := by linarith only [H,he]
  have H':=Real.log_le_log (mass_posQ hk n hs) hp'
  rw [log_mul (exp_pos _).ne' (mass_posQ hk n ht).ne',log_exp] at H';exact (by dsimp only [L,d] at H';linarith only [H'])

lemma physical_support {k:ℕ} (hk:0<k) (n:ℕ) (m y:ℝ) :
    MassGas.free k n y-MassGas.free k n m≤(coord y-coord m)*chargeQ k n (coord m) := by
  unfold MassGas.free
  rw [mass_relation hk,mass_relation hk,log_mul (fredholm_pos hk n).ne' (mass_posQ hk n (q:=coord y) (sq_nonneg _)).ne',
    log_mul (fredholm_pos hk n).ne' (mass_posQ hk n (q:=coord m) (sq_nonneg _)).ne']
  linarith only [tangent hk n (s:=coord m) (t:=coord y) (sq_nonneg _) (sq_nonneg _)]
def coord' (m:ℝ) := π*sinh ((π/2)*m)*cosh ((π/2)*m)
lemma coord_has (m:ℝ) : HasDerivAt coord (coord' m) m := by
  have h:=(((hasDerivAt_id' m).const_mul (π/2)).sinh).fun_pow 2
  apply h.congr_deriv;unfold coord';dsimp;ring
lemma free_diff {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) : DifferentiableAt ℝ (MassGas.free k n) m := by
  let := law_prob hk n
  have hi:MemLp id 1 (law k n) := law_Lp hk n (p:=1) (by decide)
  have hc : DifferentiableAt ℝ (charFun (law k n)) m := (contDiff_charFun hi).differentiable (by norm_num) m
  have hr:= (re_has hc.hasDerivAt).differentiableAt
  have hF:MassGas.free k n=(fun y=> -log ((fredholmCoefficient k n)*(charFun (law k n) y).re)) := by funext y;simp [MassGas.free,char_representation hk,Complex.mul_re]
  have hp:= (RealMass.physical_pos hk n m).1
  rw [char_representation hk] at hp
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp
  rw [hF];exact ((hr.const_mul _).log hp.ne').neg

/-- This finite-rank identity identifies the connected one-point insertion
with a normalized expectation before taking the thermodynamic limit. -/
theorem finite_derivative {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) :
    deriv (MassGas.free k n) m=chargeQ k n (coord m)*coord' m := by
  let b:=chargeQ k n (coord m)
  have hmax:IsLocalMax (fun y=>MassGas.free k n y-b*coord y) m :=
    .of_forall fun y=>by dsimp only;have h:=physical_support hk n m y;unfold b;linarith only [h]
  have h:=hmax.hasDerivAt_eq_zero ((free_diff hk n m).hasDerivAt.sub ((coord_has m).const_mul b))
  linarith only [h]

end AdS4CFT3.MassGas.Condensate
