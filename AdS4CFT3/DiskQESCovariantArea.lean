import AdS4CFT3.DiskQESArea
import AdS4CFT3.AnnularHRTLorentzGram

/-!
# Lorentzian joint spatial/temporal normal graphs over the AdS₄ disk

At log-radius u+h(t,φ) use Poincaré time T=eᵘ τ(t,φ).
Both normal polarizations are retained in the *actual* covariant
induced metric. Its area is not the sum of two scalar graph
functionals: a mixed square enters at fourth order. Cutting a null
boundary of the vacuum Rindler wedge by τ=±(eʰ−1) cancels both
normal jets exactly, including finite non-axisymmetric displacement.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def centerEvent (t u h τ φ : ℝ) : Event := ⟨exp u*τ,polarPoint t (u+h) φ⟩
def jet (t u h φ v w k A : ℝ) : Event := ⟨exp u*A,polarTangent t (u+h) φ v w k⟩
def redshift (h : ℝ) := (exp (-h))^2

theorem induced_inner {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u h τ φ v w k A x y j B : ℝ) :
    adsMetric (centerEvent t u h τ φ) (jet t u h φ v w k A) (jet t u h φ x y j B)=
      polarInner t v w k x y j-redshift h*A*B/t^2 := by
  have X:=polar_metric I (u+h) φ v w k x y j
  unfold adsMetric centerEvent jet; dsimp only [Event.spatial,Event.time]
  rw [sub_div]; change hyperMetric _ _ _-_=_; rw [X]; congr 1
  change exp u*A*(exp u*B)/(exp (u+h)*t)^2=redshift h*A*B/t^2
  unfold redshift; rw [exp_add,exp_neg]; field_simp [(exp_pos u).ne',(exp_pos h).ne',I.1.ne']

def minor (p q a b : ℝ) := p*b-q*a

def determinant (t h p q a b : ℝ) :=
  1+K t p q-redshift h*K t a b-redshift h*(minor p q a b)^2

def surfaceArea (t u h τ φ p q a b : ℝ) :=
  adsArea (centerEvent t u h τ φ) (jet t u h φ 1 p 0 a) (jet t u h φ 0 q 1 b)

theorem pullback_determinant {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u h τ φ p q a b : ℝ) :
    let X:=centerEvent t u h τ φ; let v:=jet t u h φ 1 p 0 a; let w:=jet t u h φ 0 q 1 b
    adsMetric X v v*adsMetric X w w-(adsMetric X v w)^2=determinant t h p q a b/(t^2)^2 := by
  dsimp only; simp only [induced_inner I]
  unfold determinant polarInner K minor
  field_simp [(ang_pos I).ne',I.1.ne'] <;> ring

theorem true_area {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u h τ φ p q a b : ℝ) (spacelike : 0≤determinant t h p q a b) :
    surfaceArea t u h τ φ p q a b=sqrt (determinant t h p q a b)/t^2 := by
  unfold surfaceArea adsArea; rw [pullback_determinant I,sqrt_div spacelike,sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem static_limit (t h p q : ℝ) : determinant t h p q 0 0=1+K t p q := by
  simp [determinant,K,minor]

def nullTime (σ h : ℝ) := σ*(exp h-1)

theorem null_time_jet {f : ℝ→ℝ} {x k : ℝ} (D : HasDerivAt f k x) (σ : ℝ) :
    HasDerivAt (fun y=>nullTime σ (f y)) (σ*exp (f x)*k) x := by
  apply ((D.exp.sub_const 1).const_mul σ).congr_deriv; ring

theorem null_isometry {σ : ℝ} (unit : σ^2=1) (h p q : ℝ) :
    redshift h*(σ*exp h*p)*(σ*exp h*q)=p*q := by
  unfold redshift; rw [exp_neg]; field_simp [(exp_pos h).ne']; linear_combination (p*q)*unit

theorem null_induced {σ t : ℝ} (unit : σ^2=1) (I : t∈Ioo (0:ℝ) 1) (u h φ v w k x y j : ℝ) :
    adsMetric (centerEvent t u h (nullTime σ h) φ)
      (jet t u h φ v w k (σ*exp h*w)) (jet t u h φ x y j (σ*exp h*y))=polarInner t v 0 k x 0 j := by
  rw [induced_inner I,null_isometry unit]; unfold polarInner; ring

theorem null_area {σ t : ℝ} (unit : σ^2=1) (I : t∈Ioo (0:ℝ) 1) (u h φ p q : ℝ) :
    surfaceArea t u h (nullTime σ h) φ p q (σ*exp h*p) (σ*exp h*q)=1/t^2 := by
  unfold surfaceArea adsArea; rw [null_induced unit I,null_induced unit I,null_induced unit I]
  unfold polarInner; simp only [zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,zero_div,sub_zero,zero_pow two_ne_zero]
  rw [show (1/ang t/t^2)*(ang t/t^2)=1/(t^2)^2 by field_simp [(ang_pos I).ne',I.1.ne'] ]
  rw [sqrt_div zero_le_one,sqrt_one,sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]

#print axioms pullback_determinant
#print axioms null_area
end AdS4CFT3.DiskQES.Covariant
