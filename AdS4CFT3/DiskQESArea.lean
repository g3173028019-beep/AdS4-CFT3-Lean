import AdS4CFT3.AnnularRTCoareaJacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disk quantum extremality: area functional on actual normal graphs

In the time-reflection plane of Poincaré AdS₄ use t=z/√(z²+ρ²)
and the log-radius u. The unperturbed disk has u constant.  A graph
u=u₀+h(t,φ) has jets p=∂ₜh and q=∂φh. Its area and boundary shape
Hessian below are obtained from the *three-dimensional metric*, not
postulated Jacobi data. The shape gradient of renormalized bulk
entropy is independent physical input in the later QES problem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def K (t p q : ℝ) := ang t*p^2+q^2/ang t
def gramRoot (t p q : ℝ) := sqrt (1+K t p q)
def density (t p q : ℝ) := gramRoot t p q/t^2
def subDensity (t p q : ℝ) := density t p q-density t 0 0
def radialWeight (t : ℝ) := ang t/t^2
def angularWeight (t : ℝ) := 1/(t^2*ang t)
def flux (t p : ℝ) := radialWeight t*p/gramRoot t p 0

theorem geometry {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u φ p q : ℝ) :
    areaGram (polarPoint t u φ) (polarTangent t u φ 1 p 0) (polarTangent t u φ 0 q 1)=density t p q := by
  rw [true_full_polar_area I]; simp [density,gramRoot,K,fullPolarGram,polarMinor,add_assoc]

theorem K_nonneg {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q : ℝ) : 0≤K t p q :=
  add_nonneg (mul_nonneg (ang_pos I).le (sq_nonneg _)) (div_nonneg (sq_nonneg _) (ang_pos I).le)

theorem root_pos {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q : ℝ) : 0<gramRoot t p q :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (K_nonneg I _ _))

theorem root_sq {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q : ℝ) : gramRoot t p q^2=1+K t p q :=
  sq_sqrt (by linarith only [K_nonneg I p q])

@[simp] theorem base_root (t : ℝ) : gramRoot t 0 0=1 := by simp [gramRoot,K]

theorem exact_second_difference {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q η : ℝ) :
    subDensity t (η*p) (η*q)=η^2*K t p q/(t^2*(1+gramRoot t (η*p) (η*q))) := by
  have W:=root_sq I (η*p) (η*q)
  have D:=root_pos I (η*p) (η*q)
  have C : K t (η*p) (η*q)=η^2*K t p q := by unfold K; ring
  rw [C] at W
  unfold subDensity density; rw [base_root]
  field_simp [I.1.ne',(by linarith only [D] : 1+gramRoot t (η*p) (η*q)≠0)]
  nlinarith only [W]

theorem weighted_Hessian {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    Tendsto (fun η:ℝ=>subDensity t (η*p) (η*q)/η^2) (𝓝[≠] (0:ℝ))
      (𝓝 ((radialWeight t*p^2+angularWeight t*q^2)/2)) := by
  have H : Continuous (fun η:ℝ=>gramRoot t (η*p) (η*q)) := by unfold gramRoot K; fun_prop
  have C : ContinuousAt (fun η:ℝ=>K t p q/(t^2*(1+gramRoot t (η*p) (η*q)))) 0 := by
    apply continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add H.continuousAt))
    simp [I.1.ne']
  have L:=C.continuousWithinAt (s:={0}ᶜ)
  have val : K t p q/(t^2*(1+gramRoot t (0*p) (0*q)))=(radialWeight t*p^2+angularWeight t*q^2)/2 := by
    simp only [zero_mul,base_root]; unfold K radialWeight angularWeight
    field_simp [I.1.ne',(ang_pos I).ne']; ring
  rw [←val]
  apply L.tendsto.congr'; filter_upwards [self_mem_nhdsWithin] with η hη
  have ne : η≠0 := by simpa using hη
  rw [exact_second_difference I]; field_simp [ne] 

/-- Quantitative strict support for the area, including all angular gradients. -/
theorem support_square {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q b : ℝ) :
    (gramRoot t b 0*gramRoot t p q)^2-(1+ang t*b*p)^2=
      ang t*(p-b)^2+q^2/ang t*(1+ang t*b^2) := by
  rw [mul_pow,root_sq I,root_sq I]; simp only [K,zero_pow (by decide : 2≠0),zero_div,add_zero]
  ring

theorem support {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q b : ℝ) :
    1+ang t*b*p ≤ gramRoot t b 0*gramRoot t p q := by
  have a:=ang_pos I
  have g:=mul_pos (root_pos I b 0) (root_pos I p q)
  have H:=support_square I p q b
  have N : 0≤ang t*(p-b)^2+q^2/ang t*(1+ang t*b^2) := by positivity
  by_contra! D
  nlinarith only [H,N,mul_self_lt_mul_self g.le D]

theorem support_equal {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q b : ℝ) :
    1+ang t*b*p=gramRoot t b 0*gramRoot t p q ↔ p=b ∧ q=0 := by
  constructor
  · intro H
    have F:=support_square I p q b; rw [←H,sub_self] at F
    have a:=ang_pos I
    have C : 0≤ang t*(p-b)^2 := by positivity
    have d : 0<1+ang t*b^2 := by positivity
    have D : 0≤q^2/ang t*(1+ang t*b^2) := by positivity
    have C0 : (p-b)^2=0 := (mul_eq_zero.mp (by linarith only [C,D,F] : ang t*(p-b)^2=0)).resolve_left a.ne'
    have D0 : q^2/ang t=0 := (mul_eq_zero.mp (by linarith only [C,D,F] : q^2/ang t*(1+ang t*b^2)=0)).resolve_right d.ne'
    have q0 : q^2=0 := (div_eq_zero_iff.mp D0).resolve_right a.ne'
    exact ⟨by nlinarith only [C0,sq_nonneg (p-b)],by simpa using q0⟩
  · rintro ⟨rfl,rfl⟩; rw [←sq,root_sq I]; simp [K]; ring

theorem tangent_gap {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q b : ℝ) :
    0≤subDensity t p q-subDensity t b 0-flux t b*(p-b) := by
  have W:=root_sq I b 0
  simp only [K,zero_pow (by decide : 2≠0),zero_div,add_zero] at W
  have F:=support I p q b
  have H : (t^2*gramRoot t b 0)*(subDensity t p q-subDensity t b 0-flux t b*(p-b))=
      gramRoot t b 0*gramRoot t p q-gramRoot t b 0^2-ang t*b*(p-b) := by
    unfold subDensity density flux radialWeight
    field_simp [I.1.ne',(root_pos I b 0).ne']; ring
  apply (mul_nonneg_iff_of_pos_left (mul_pos (sq_pos_of_pos I.1) (root_pos I b 0))).mp
  rw [H]; nlinarith only [F,W]

#print axioms geometry
#print axioms weighted_Hessian
#print axioms tangent_gap
end AdS4CFT3.DiskQES
