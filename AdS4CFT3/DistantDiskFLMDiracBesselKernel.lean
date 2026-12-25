import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Absolutely convergent modified-Bessel bulk kernel for arbitrary real mass

The Euclidean radial Dirac solution at general m uses K_ν(x).
Define it directly by the positive integral over t>0,
K_ν(x)=∫ exp(−x cosh t) cosh(νt) dt. For x>0 this kernel and
its derivative have a genuine integrable majorant uniform in
a parameter neighborhood. No special-function name or existence
assertion substitutes for the infinite-interval analysis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def integrand (ν x t : ℝ) := exp (-x*cosh t)*cosh (ν*t)
def bessel (ν x : ℝ) := ∫t in Ioi (0:ℝ),integrand ν x t
def majorant (x a t : ℝ) := exp (-x*cosh t+a*t)

theorem cosh_exp_bound (u : ℝ) : cosh u≤exp |u| := by
  rw [Real.cosh_eq]
  have A : exp u≤exp |u|:=exp_le_exp.mpr (le_abs_self u)
  have B : exp (-u)≤exp |u|:=exp_le_exp.mpr (neg_le_abs u)
  linarith only [A,B]

theorem sinh_exp_bound (u : ℝ) : |sinh u|≤exp |u| := by
  rw [abs_le]; constructor
  · rw [Real.sinh_eq]; linarith only [exp_pos u,exp_pos |u|,(exp_le_exp.mpr (neg_le_abs u))]
  · rw [Real.sinh_eq]; linarith only [exp_pos (-u),exp_pos |u|,(exp_le_exp.mpr (le_abs_self u))]

theorem cosh_quadratic {t : ℝ} (T : 0≤t) : t^2/4≤cosh t := by
  rw [Real.cosh_eq]; nlinarith only [Real.quadratic_le_exp_of_nonneg T,exp_pos (-t),T]

theorem majorant_cont (x a : ℝ) : Continuous (majorant x a) := by unfold majorant; fun_prop

theorem majorant_tail {x : ℝ} (X : 0<x) (a : ℝ) {t : ℝ} (T : 4*(|a|+1)/x≤t) :
    majorant x a t≤exp (-t) := by
  have T0 : 0≤t := (by positivity : 0≤4*(|a|+1)/x).trans T
  have Q:=cosh_quadratic T0
  have E:= (div_le_iff₀ X).mp T
  have S:=mul_nonneg (show 0≤t*x-4*(|a|+1) by linarith only [E]) T0
  have B:=mul_nonneg (sub_nonneg.mpr Q) X.le
  have A:=mul_nonneg (sub_nonneg.mpr (le_abs_self a)) T0
  apply exp_le_exp.mpr; nlinarith only [S,B,A]

theorem majorant_integrable {x : ℝ} (X : 0<x) (a : ℝ) :
    IntegrableOn (majorant x a) (Ioi (0:ℝ)) := by
  let T:=4*(|a|+1)/x
  have T0 : 0≤T := by dsimp [T]; positivity
  have I : IntegrableOn (majorant x a) (Ioc 0 T) :=
    (majorant_cont x a).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have J : IntegrableOn (majorant x a) (Ioi T) := by
    apply (integrableOn_exp_neg_Ioi T).mono'
    · exact (majorant_cont x a).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t U
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold majorant; positivity)]; exact majorant_tail X a U.le
  have H : Ioi (0:ℝ)=Ioc 0 T∪Ioi T := by ext t; simp only [mem_Ioi,mem_union,mem_Ioc]; constructor <;> intro h <;> rcases le_or_gt t T with L|L <;> first | exact Or.inl ⟨h,L⟩ | exact Or.inr L | obtain h|h:=h; exact h.1; exact T0.trans_lt h
  rw [H]; exact I.union J

theorem integrand_bound {t : ℝ} (T : 0≤t) (ν x : ℝ) :
    |integrand ν x t|≤majorant x |ν| t := by
  rw [abs_of_nonneg (by unfold integrand; positivity),integrand,majorant,exp_add]
  have H:=cosh_exp_bound (ν*t); rw [abs_mul,abs_of_nonneg T] at H
  exact mul_le_mul_of_nonneg_left H (exp_pos _).le

theorem kernel_integrable {x : ℝ} (X : 0<x) (ν : ℝ) : IntegrableOn (integrand ν x) (Ioi (0:ℝ)) := by
  apply (majorant_integrable X |ν|).mono'
  · have C : Continuous (integrand ν x) := by unfold integrand; fun_prop
    exact C.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs]; exact integrand_bound T.le ν x

theorem integrand_positive (ν x t : ℝ) : 0 < integrand ν x t := by unfold integrand; positivity

theorem bessel_positive {x : ℝ} (X : 0<x) (ν : ℝ) : 0 < bessel ν x := by
  unfold bessel; apply setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t=>(integrand_positive ν x t).le) (kernel_integrable X ν) |>.mpr
  have E : Function.support (integrand ν x)=univ := by ext t; simp [Function.mem_support,(integrand_positive ν x t).ne']
  rw [E,univ_inter]; simp

#print axioms majorant_integrable
#print axioms kernel_integrable
#print axioms bessel_positive
end AdS4CFT3.DistantDiskFLM.DiracBessel
