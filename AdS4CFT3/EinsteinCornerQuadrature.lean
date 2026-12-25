import AdS4CFT3.EinsteinCornerWedge

/-!
# Opening-angle and physical area quadratures of the AdS₄ wedge

The turning height is H and the positive boundary distance along a ray
is ρ. The UV surface z=ε truncates h at ε/ρ. The nonsingular
integration variable y=√(1/h²−1/H²) removes the turning-point square
root from the area calculation. All densities here are derived from
the conserved angular charge and the embedded area, not postulated
as an expression for the corner charge.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.EinsteinCorner

def turning (H : ℝ) := sqrt (1+H^2)/H^2
def radicand (H h : ℝ) := (1+h^2)*(H^2-h^2)*(H^2+(1+H^2)*h^2)
def slopeAbs (H h : ℝ) := sqrt (radicand H h)/(h^2*sqrt (1+H^2))
def angleDensity (H h : ℝ) := h^2*sqrt (1+H^2)/sqrt (radicand H h)

theorem axle {H : ℝ} (P : 0<H) : charge H 0=turning H := by
  unfold charge turning speed; rw [zero_pow (by decide : (2:ℕ)≠0),add_zero]
  have D : 0<1+H^2 := by positivity
  field_simp [P.ne',(sqrt_pos.mpr D).ne']; rw [sq_sqrt D.le]

theorem slope_polynomial {h H v : ℝ} (P : 0<h) (A : 0<H) (Q : charge h v=turning H) :
    v^2*h^4*(1+H^2)=radicand H h := by
  have pos : 0<h^2*speed h v := mul_pos (sq_pos_of_pos P) (speed_pos h v)
  have R : (1+h^2)*H^2=sqrt (1+H^2)*(h^2*speed h v) :=
    (div_eq_div_iff pos.ne' (pow_ne_zero 2 A.ne')).mp Q
  have E:=congrArg (fun q:ℝ=>q^2) R
  change ((1+h^2)*H^2)^2=(sqrt (1+H^2)*(h^2*speed h v))^2 at E
  simp only [mul_pow,sq_sqrt (show 0≤1+H^2 by positivity),speed_sq] at E
  unfold radicand; linear_combination (norm:=ring_nf) -E

theorem radicand_pos {H h : ℝ} (P : 0<h) (O : h<H) : 0<radicand H h := by
  have D : h^2<H^2 := by nlinarith only [mul_pos (sub_pos.mpr O) (show 0<H+h by linarith only [P,O])]
  unfold radicand; positivity

theorem descending_slope {H h v : ℝ} (P : 0<h) (O : h<H) (V : v≤0) (Q : charge h v=turning H) :
    -v=slopeAbs H h ∧ -(1/v)=angleDensity H h := by
  have A:=P.trans O; have D : 0<1+H^2 := by positivity
  have F:=slope_polynomial P A Q
  have Z : 0<slopeAbs H h := div_pos (sqrt_pos.mpr (radicand_pos P O)) (by positivity)
  have S : slopeAbs H h^2=v^2 := by
    unfold slopeAbs; rw [div_pow,sq_sqrt (radicand_pos P O).le,mul_pow,sq_sqrt D.le,←F]
    field_simp [P.ne',D.ne'] <;> ring
  have R : -v=slopeAbs H h := by nlinarith only [S,Z,V,sq_nonneg (v+slopeAbs H h)]
  refine ⟨R,?_⟩
  rw [show v= -slopeAbs H h by linarith only [R] ]
  simp [slopeAbs,angleDensity,div_eq_mul_inv]

def height (H y : ℝ) := H/sqrt (1+(H*y)^2)
def angularArea (H y : ℝ) := sqrt ((1+H^2*(1+y^2))/(2+H^2*(1+y^2)))

theorem height_law {H : ℝ} (A : 0<H) (y : ℝ) :
    0<height H y ∧ (height H y)^2*(1+(H*y)^2)=H^2 := by
  have P : 0<1+(H*y)^2 := by positivity
  refine ⟨div_pos A (sqrt_pos.mpr P),?_⟩
  unfold height; rw [div_pow,sq_sqrt P.le]; field_simp [P.ne']

theorem height_deriv {H : ℝ} (A : 0<H) (y : ℝ) : HasDerivAt (height H) (-y*(height H y)^3) y := by
  have d:=((((hasDerivAt_id' y).const_mul H).fun_pow 2).const_add 1).sqrt (by positivity)
  apply ((hasDerivAt_const y H).fun_div d (by positivity)).congr_deriv
  unfold height; field_simp [(show sqrt (1+(H*y)^2)≠0 by positivity)]; ring

/-- An algebraic change of density with h²=t, H²=T, y²t=(T-t)/T. -/
theorem change_square {T t w k : ℝ} (E : w*t^2*(1+T)=(1+t)*(T-t)*(T+(1+T)*t))
    (Y : k*t*T=T-t) :
    (1+t+w)*(k*t)*(T+(1+T)*t)*T=T^2*(1+t)*w := by
  linear_combination (norm:=ring_nf) (1+t+w)*(T+(1+T)*t)*Y-E

theorem traded_area {H h y v : ℝ} (A : 0<H) (P : 0<h) (V : v<0) (Y : 0≤y)
    (heightLaw : h^2*(1+(H*y)^2)=H^2) (Q : charge h v=turning H) :
    lag h v*(y*h^3/(-v))=angularArea H y := by
  have E0:=slope_polynomial P A Q
  have E : v^2*(h^2)^2*(1+H^2)=(1+h^2)*(H^2-h^2)*(H^2+(1+H^2)*h^2) := by
    unfold radicand at E0; linear_combination E0
  have J:=change_square E (show y^2*h^2*H^2=H^2-h^2 by linarith only [heightLaw])
  let K:=H^2+(1+H^2)*h^2
  have K0 : 0<K := by dsimp [K]; positivity
  have n0 : 0<2+H^2*(1+y^2) := by positivity
  have nd : 0<1+H^2*(1+y^2) := by positivity
  have val : (1+H^2*(1+y^2))*h^2=H^2*(1+h^2) := by linear_combination heightLaw
  have den : (2+H^2*(1+y^2))*h^2=K := by unfold K; linear_combination heightLaw
  have frac : (1+H^2*(1+y^2))/(2+H^2*(1+y^2))=H^2*(1+h^2)/K := by
    rw [←val,←den]; field_simp [P.ne',n0.ne']
  have pos : 0≤lag h v*(y*h^3/(-v)) := by
    exact mul_nonneg (div_nonneg (speed_pos _ _).le (sq_nonneg _))
      (div_nonneg (mul_nonneg Y (pow_nonneg P.le _)) (neg_nonneg.mpr V.le))
  unfold angularArea; rw [frac]
  apply (sq_eq_sq₀ pos (sqrt_nonneg _)).mp
  rw [sq_sqrt (div_nonneg (by positivity) K0.le)]
  unfold lag; simp only [mul_pow,div_pow,speed_sq,neg_sq]
  field_simp [P.ne',V.ne,K0.ne']
  dsimp [K]
  have JJ : (1+h^2+v^2)*(y^2*h^2)*(H^2+(1+H^2)*h^2)=(H^2)*(1+h^2)*v^2 := by
    apply (mul_right_cancel₀ (pow_ne_zero 2 A.ne'))
    linear_combination J
  linear_combination (norm:=ring_nf) JJ

#print axioms descending_slope
#print axioms traded_area
end AdS4CFT3.EinsteinCorner
