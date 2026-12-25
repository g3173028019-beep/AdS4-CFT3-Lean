import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Positive finite-cut kernel on the AdS₄ vacuum light cone

For physical depth t and latitude a=√(1−t²), the inverse boundary
radius is extended by K=t³/(1−a cos θ)². Unlike the ordinary circle
Poisson kernel this is a *squared* pole. The distorted stereographic
coordinate θ=2 atan(qx), q=t/(1+a), regularizes the narrow rim peak.
The exact rational pullback and its primitive compute the zeroth and
first angular moments without interchanging a divergent series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

def latitude (q : ℝ) := (1-q^2)/(1+q^2)
def depth (q : ℝ) := 2*q/(1+q^2)
def K (q θ : ℝ) := depth q^3/(1-latitude q*cos θ)^2
def chart (q x : ℝ) := 2*arctan (q*x)
def velocity (q x : ℝ) := 2*q/(1+(q*x)^2)
def projected (q A B θ : ℝ) := K q θ*(A+B*cos θ)
def peaked (q A B x : ℝ) := 2*((A+B*latitude q)/(1+x^2)+(A*latitude q+B)*(1-x^2)/(1+x^2)^2)
def primitive (q A B x : ℝ) := 2*((A+B*latitude q)*arctan x+(A*latitude q+B)*x/(1+x^2))

theorem foliation {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) :
    0≤latitude q ∧ latitude q<1 ∧ 0<depth q ∧ latitude q^2+depth q^2=1 := by
  have n : 0<1+q^2 := by positivity
  have r : q^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr Q.2) (show 0≤1+q by linarith only [Q.1])]
  unfold latitude depth; refine ⟨div_nonneg (sub_nonneg.mpr r) n.le,(div_lt_one n).mpr (by nlinarith only [sq_pos_of_pos Q.1]),div_pos (mul_pos two_pos Q.1) n,?_⟩
  field_simp [n.ne'] <;> ring

theorem pole_pos {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (θ : ℝ) : 0<1-latitude q*cos θ := by
  obtain ⟨a,b,_,_⟩:=foliation Q
  exact sub_pos.mpr ((mul_le_of_le_one_right a (cos_le_one _)).trans_lt b)

theorem kernel_pos {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (θ : ℝ) : 0<K q θ :=
  div_pos (pow_pos (foliation Q).2.2.1 _) (sq_pos_of_pos (pole_pos Q θ))

theorem chart_jet (q x : ℝ) : HasDerivAt (chart q) (velocity q x) x := by
  apply (((hasDerivAt_arctan (q*x)).comp x ((hasDerivAt_id' x).const_mul q)).const_mul 2).congr_deriv
  unfold velocity; ring

theorem coordinate_cos (q x : ℝ) : cos (chart q x)=(1-(q*x)^2)/(1+(q*x)^2) := by
  unfold chart; rw [cos_two_mul,cos_sq_arctan]
  field_simp [show 1+(q*x)^2≠0 by positivity] <;> ring

theorem coordinate_pole {q : ℝ} (P : 0<q) (x : ℝ) :
    1-latitude q*cos (chart q x)=2*q^2*(1+x^2)/((1+q^2)*(1+(q*x)^2)) := by
  rw [coordinate_cos]; unfold latitude
  field_simp [show 1+q^2≠0 by positivity,show 1+(q*x)^2≠0 by positivity] <;> ring

theorem actual_projection {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (A B x : ℝ) :
    projected q A B (chart q x)*velocity q x=peaked q A B x := by
  have u : 1+q^2≠0 := by positivity
  have v : 1+x^2≠0 := by positivity
  have w : 1+(q*x)^2≠0 := by positivity
  unfold projected K; rw [coordinate_pole Q.1,coordinate_cos]; unfold depth velocity peaked latitude
  field_simp [u,v,w,Q.1.ne'] <;> ring

theorem primitive_jet (q A B x : ℝ) : HasDerivAt (primitive q A B) (peaked q A B x) x := by
  have d:=hasDerivAt_id' x
  have p:=((d.const_mul (A*latitude q+B)).fun_div ((d.fun_pow 2).const_add 1) (by positivity))
  apply ((((hasDerivAt_arctan x).const_mul (A+B*latitude q)).fun_add p).const_mul 2).congr_deriv
  unfold peaked; field_simp [show 1+x^2≠0 by positivity] <;> ring

theorem continuous_projected {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (A B : ℝ) : Continuous (projected q A B) := by
  have C : Continuous (K q) := continuous_const.div
    ((continuous_const.sub (continuous_const.mul continuous_cos)).pow 2) (fun θ=>pow_ne_zero 2 (pole_pos Q θ).ne')
  exact C.mul (continuous_const.add (continuous_const.mul continuous_cos))

theorem finite_projection {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (A B X : ℝ) :
    (∫θ in 0..chart q X,projected q A B θ)=primitive q A B X := by
  have C : Continuous (velocity q) := by unfold velocity; fun_prop (disch:=first | positivity | intro x; positivity)
  have E:=intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=X)
    (fun y _=>chart_jet q y) C.continuousOn (continuous_projected Q A B)
  have I : Continuous (peaked q A B) := by unfold peaked; fun_prop (disch:=first | positivity | intro x; positivity)
  have P:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=X) (fun y _=>primitive_jet q A B y) (I.intervalIntegrable _ _)
  simp only [Function.comp_apply] at E; simp_rw [actual_projection Q] at E
  rw [P] at E
  simpa [primitive,chart] using E.symm

#print axioms actual_projection
#print axioms finite_projection
end AdS4CFT3.DiskQES.ConeKernel
