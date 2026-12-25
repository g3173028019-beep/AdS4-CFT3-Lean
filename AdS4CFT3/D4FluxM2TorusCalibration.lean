import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Rotating M2 giant torus: pullback metric and division-free calibration

In global AdS₄×S⁷/Zₖ take a common internal phase y and fixed flavor
direction, in units of the AdS radius. In coordinates (t,r,θ,φ,y)
the metric is diag(−g,1/g,r²,r²sin²θ,4), g=1+r². Embed
(t,σ,ϕ)↦(t,r(σ),θ(σ),ϕ−v t,wϕ+ωt). Unlike the graph r(θ),
this gives a good calibration identity at the turning latitudes,
where θ'(σ) may vanish. The positive orientation has ω=w+1/2.
The differential equation and its BPS energy bound are derived directly
from the induced metric; no spinor or quantum supersymmetry claim.
Reference: Nishioka–Takayanagi, arXiv:0808.2691, (4.6), (4.18)–(4.25). -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCalibration
open Matrix Real
def g (r:ℝ):ℝ:=1+r^2
def metric (r θ:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![-g r,(g r)⁻¹,r^2,r^2*(sin θ)^2,4]
def jac (u h w ω v:ℝ):Matrix (Fin 5) (Fin 3) ℝ:=
  !![1,0,0; 0,u,0; 0,h,0; -v,0,1; ω,0,w]
def pull (r θ u h w ω v:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  (jac u h w ω v).transpose*metric r θ*jac u h w ω v
def lineSq (r u h:ℝ):ℝ:=u^2/(g r)+r^2*h^2
def az (r θ:ℝ):ℝ:=r^2*(sin θ)^2
def localMetric (r θ u h w ω v:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![-g r+az r θ*v^2+4*ω^2,0,-az r θ*v+4*ω*w;
     0,lineSq r u h,0;
     -az r θ*v+4*ω*w,0,az r θ+4*w^2]
def radicand (r θ u h w Ω:ℝ):ℝ:=
  lineSq r u h*((g r)*(az r θ+4*w^2)-4*Ω^2*az r θ)
def density (r θ u h w Ω:ℝ):ℝ:=Real.sqrt (radicand r θ u h w Ω)
def potential (r θ h:ℝ):ℝ:=r^3*h*sin θ
def primitiveSlope (r θ u h:ℝ):ℝ:=u*cos θ-r*h*sin θ
def calibration (r θ u h w:ℝ):ℝ:=2*w*primitiveSlope r θ u h+potential r θ h
def defect (r θ u h w:ℝ):ℝ:=(r^2-2*w)*sin θ*u-2*w*r*g r*cos θ*h
theorem positive_g (r:ℝ):0<g r:=by unfold g;positivity

theorem metric_pullback (r θ u h w ω v:ℝ) : pull r θ u h w ω v=localMetric r θ u h w ω v := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [pull,localMetric,metric,jac,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal_apply,az,lineSq] <;> ring
theorem determinant (r θ u h w ω v:ℝ) :
    -(pull r θ u h w ω v).det=radicand r θ u h w (ω+w*v) := by
  rw [metric_pullback,Matrix.det_fin_three];simp [localMetric,radicand];ring
theorem square (r θ u h w:ℝ) :
    radicand r θ u h w (w+1/2)=
      calibration r θ u h w^2+defect r θ u h w^2/g r := by
  have trig:=Real.sin_sq_add_cos_sq θ
  have b:g r*(az r θ+4*w^2)-4*(w+1/2)^2*az r θ=
      4*w^2*g r*(cos θ)^2+(r^2-2*w)^2*(sin θ)^2:=by
    unfold az g;linear_combination -(4*w^2*(1+r^2))*trig
  rw [radicand,b];unfold lineSq calibration primitiveSlope potential defect
  field_simp [(positive_g r).ne'];ring
theorem bound (r θ u h w:ℝ) :
    |calibration r θ u h w|≤density r θ u h w (w+1/2) := by
  rw [density,square,← Real.sqrt_sq_eq_abs];apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (positive_g r).le)
theorem saturated (r θ u h w:ℝ) :
    density r θ u h w (w+1/2)=calibration r θ u h w ↔
      defect r θ u h w=0 ∧ 0≤calibration r θ u h w := by
  have zero:0≤radicand r θ u h w (w+1/2):=by rw [square];positivity [positive_g r]
  constructor
  · intro e
    have s:=Real.sq_sqrt zero
    change density r θ u h w (w+1/2)^2=_ at s
    rw [e,square] at s
    have v:defect r θ u h w^2/g r=0:=by linarith
    have d:=(div_eq_zero_iff.mp v).resolve_right (positive_g r).ne'
    exact ⟨eq_zero_of_pow_eq_zero d,e ▸ Real.sqrt_nonneg _⟩
  · rintro ⟨d,c⟩;rw [density,square,d];simp [Real.sqrt_sq c]
theorem graph {r θ u h w:ℝ} (sep:r^2≠2*w) (ang:sin θ≠0) :
    defect r θ u h w=0 ↔ u=(2*w*r*g r*cos θ*h)/((r^2-2*w)*sin θ) := by
  rw [eq_div_iff (mul_ne_zero (sub_ne_zero.mpr sep) ang)];unfold defect;constructor <;>intro e <;> nlinarith
theorem fold {r θ u h w:ℝ} (w0:w≠0) (r0:r≠0) (c0:cos θ≠0) (turn:r^2=2*w) :
    defect r θ u h w=0 ↔ h=0 := by
  simp [defect,turn,w0,r0,c0,(positive_g r).ne']
theorem axis_exclusion {r θ u h w:ℝ} (w0:w≠0) (r0:r≠0) (axis:sin θ=0)
    (z:defect r θ u h w=0) : h=0 := by
  have c:cos θ≠0:=by intro v;have e:=Real.sin_sq_add_cos_sq θ;rw [axis,v] at e;norm_num at e
  simpa [defect,axis,w0,r0,c,(positive_g r).ne'] using z
end AdS4CFT3.D4FluxM2TorusCalibration
#print axioms AdS4CFT3.D4FluxM2TorusCalibration.metric_pullback
#print axioms AdS4CFT3.D4FluxM2TorusCalibration.saturated
