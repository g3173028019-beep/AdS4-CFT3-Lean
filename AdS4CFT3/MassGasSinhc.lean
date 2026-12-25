import AdS4CFT3.MassGasLogistic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Removable source singularity and its exact Taylor coefficients
The analytic divided difference of sinh, rather than a formal
division by zero, computes the finite-source susceptibility. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open Real MeasureTheory Filter Set
open scoped Topology

def sinhc : ℝ→ℝ := dslope sinh 0
lemma sinhc_analytic (x:ℝ) : AnalyticAt ℝ sinhc x := analyticAt_sinh.dslope 0
lemma sinhc_smooth {n:ℕ} : ContDiff ℝ n sinhc :=
  contDiff_iff_contDiffAt.mpr fun x=>(sinhc_analytic x).contDiffAt
lemma sinhc_zero : sinhc 0=1 := by simp [sinhc,Real.deriv_sinh]
lemma sinhc_off {x:ℝ} (h:x≠0) : sinhc x=sinh x/x := by
  rw [sinhc,dslope_of_ne _ h,slope_def_field];simp
lemma sinhc_pos (x:ℝ) : 0<sinhc x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [sinhc_off h.ne];exact div_pos_of_neg_of_neg (sinh_neg_iff.mpr h) h
  · rw [sinhc_zero];norm_num
  · rw [sinhc_off h.ne'];exact div_pos (sinh_pos_iff.mpr h) h

lemma sinhc_factor : (fun x:ℝ=>x*sinhc x)=sinh := by
  funext x;simpa only [sinhc,sub_zero,sinh_zero,smul_eq_mul] using sub_smul_dslope sinh 0 x

lemma sinhc_jets : deriv sinhc 0=0 ∧ deriv (deriv sinhc) 0=1/3 := by
  have H₂:=iteratedDeriv_fun_mul (n:=2) (x:=0) (f:=fun x:ℝ=>x) (g:=sinhc) contDiffAt_id sinhc_smooth.contDiffAt
  have H₃:=iteratedDeriv_fun_mul (n:=3) (x:=0) (f:=fun x:ℝ=>x) (g:=sinhc) contDiffAt_id sinhc_smooth.contDiffAt
  rw [sinhc_factor] at H₂ H₃
  have i2 (f:ℝ→ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have i3 (f:ℝ→ℝ) : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by rw [show 3=2+(1:ℕ) by decide,iteratedDeriv_succ,i2]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_id_zero,i2,i3,iteratedDeriv_one,
    deriv_id'',Real.deriv_sinh,Real.deriv_cosh,Nat.choose] at H₂ H₃
  constructor <;> linarith

/-- At a positive normalized stationary value, the Hessian of log f is f″. -/
lemma log_jet {f:ℝ→ℝ} (hc:ContDiff ℝ 2 f) (hp:∀x,0<f x)
    (hz:f 0=1) (h₁:deriv f 0=0) :
    iteratedDeriv 2 (fun x=>log (f x)) 0=deriv (deriv f) 0 := by
  have h (x:ℝ) := (hc.differentiable (by decide) x).hasDerivAt
  have h' := (hc.deriv' (n:=1)).differentiable (by decide)
  have he : deriv (fun x=>log (f x))=(fun x=>deriv f x/f x) := funext fun x=>((h x).log (hp x).ne').deriv
  rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one,he,
      ((h' 0).hasDerivAt.fun_div (h 0) (hp 0).ne').deriv,hz,h₁];ring

def LS (a x:ℝ) := log (sinhc (a*x))
def LC (a x:ℝ) := log (cosh (a*x))
lemma smooth_LS (a:ℝ) : ContDiff ℝ 2 (LS a) := by
  have h := (sinhc_smooth (n:=2)).comp ((contDiff_const (c:=a)).mul contDiff_id)
  exact h.log (fun x=>(sinhc_pos _).ne')
lemma smooth_LC (a:ℝ) : ContDiff ℝ 2 (LC a) := by
  have h := (contDiff_cosh (n:=2)).comp ((contDiff_const (c:=a)).mul contDiff_id)
  exact h.log (fun x=>(cosh_pos _).ne')
lemma LS_hessian (a:ℝ) : iteratedDeriv 2 (LS a) 0=a^2/3 := by
  have hh := log_jet sinhc_smooth sinhc_pos sinhc_zero sinhc_jets.1
  rw [sinhc_jets.2] at hh
  change iteratedDeriv 2 (fun x=>(fun z=>log (sinhc z)) (a*x)) 0=_
  have hc : ContDiff ℝ 2 (fun z=>log (sinhc z)) := (sinhc_smooth (n:=2)).log (fun x=>(sinhc_pos x).ne')
  rw [iteratedDeriv_comp_const_mul hc a];simp only [mul_zero,hh];ring
lemma LC_hessian (a:ℝ) : iteratedDeriv 2 (LC a) 0=a^2 := by
  have hh := log_jet contDiff_cosh cosh_pos cosh_zero (by rw [Real.deriv_cosh,sinh_zero])
  rw [Real.deriv_cosh,Real.deriv_sinh,cosh_zero] at hh
  change iteratedDeriv 2 (fun x=>(fun z=>log (cosh z)) (a*x)) 0=_
  have hc : ContDiff ℝ 2 (fun z=>log (cosh z)) := contDiff_cosh.log (fun x=>(cosh_pos x).ne')
  rw [iteratedDeriv_comp_const_mul hc a];simp only [mul_zero,hh,mul_one]

end AdS4CFT3.MassGas.Two
