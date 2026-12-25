import AdS4CFT3.D4FluxActualTensorRoughLaplacian

/-! # Actual internal TT metric scalar mass from the round curvature and Freund–Rubin Einstein equation

On radius R sphere, the Riemann contraction in the
Lichnerowicz operator is (g_ij tr T−T_ji)/R². For the
genuine transverse-traceless tensor it is −T/R² and the two
Ricci contractions add 12 T/R². Thus the actual positive
rough eigenvalue ℓ(ℓ+6)−2 shifts to Lichnerowicz ℓ(ℓ+6)+12.
The standard linearized eleven-dimensional Einstein equation
in transverse traceless gauge with purely external FR flux
is δRic=(f²/6)h, f=6/R; tracefree internal perturbation
does not vary the external form norm. Subtracting this source
from half the Lichnerowicz equation leaves precisely
m²=ℓ(ℓ+6)/R². We explicitly expose that standard local
11D input and do not claim a nonlinear consistency theorem.
The AdS scalar boundary equation gives Δ=3+ℓ/2. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorFreundRubinMass
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorIntrinsicConnection (ev ev_add ev_sub ev_mul ev_neg ev_two ev_twelve)
open D4FluxActualTensorRoughLaplacian (roughTrace physical_rough_eigen)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MvPolynomial

def curvatureContract (T:Field):Field:=fun ij=>(if ij.1=ij.2 then traceField T else 0)-T (ij.2,ij.1)
theorem actual_curvature {n:ℕ} {T:Field} (h:tensorTT n T) (ij:Axis×Axis):
    curvatureContract T ij= -T ij:=by
  rcases ij with ⟨i,j⟩
  simp [curvatureContract,h.2.2.1,h.2.1 j i]
def lichnerowicz (T:Field):Field:=fun ij=>-roughTrace T ij-2*curvatureContract T ij+12*T ij
theorem physical_lichnerowicz {n:ℕ} {T:Field} (h:tensorTT n T) (x:Sphere) (i j:Axis):
    ev x (lichnerowicz T (i,j))=((n:ℂ)*(n+6)+12)*ev x (T (i,j)):=by
  unfold lichnerowicz
  rw [actual_curvature h]
  simp only [ev_add,ev_sub,ev_mul,ev_neg,ev_two,ev_twelve]
  rw [physical_rough_eigen h]
  ring

def massSq (n:ℕ):ℝ:=(n:ℝ)*(n+6)/4
def delta (n:ℕ):ℝ:=3+(n:ℝ)/2
theorem mass_boundary (n:ℕ):delta n*(delta n-3)=massSq n:=by unfold delta massSq;ring
theorem mass_positive {n:ℕ} (hn:2≤n):0 < massSq n:=by
  unfold massSq
  have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  positivity
theorem boundary_iff (n:ℕ) (d:ℝ) (h:3/2≤d):d*(d-3)=massSq n↔d=delta n:=by
  constructor
  · intro E
    have F:(d-delta n)*(d+(n:ℝ)/2)=0:=by unfold delta massSq at *;linear_combination E
    rcases mul_eq_zero.mp F with L|R
    · exact sub_eq_zero.mp L
    · linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rintro rfl;exact mass_boundary n
theorem einstein_flux_shift (R:ℝ) (hR:R≠0):
    (6/R)^2/6=6/R^2:=by field_simp [hR] <;>ring
theorem ads_ratio (n:ℕ) (L:ℝ) (hL:L≠0):
    (n:ℝ)*(n+6)/(2*L)^2=massSq n/L^2:=by
  unfold massSq;field_simp [hL];ring

/-- Standard local TT linearized Einstein residual on an actual tensor
mode: -□_AdS, the internal Lichnerowicz, and the FR Einstein source.
The external scalar profile and its actual wave operator value are
inputs; the formula is a precise explicit local physics premise. -/
def residual (T:Field) (R:ℝ) (phi boxphi:ℂ) (x:Sphere) (ij:Axis×Axis):ℂ:=
    (-(boxphi)*ev x (T ij)+phi/(R:ℂ)^2*ev x (lichnerowicz T ij))/2-
      ((6/(R:ℂ))^2/6)*phi*ev x (T ij)
theorem exact_residual {n:ℕ} {T:Field} (h:tensorTT n T) (R:ℝ) (hR:R≠0)
    (phi boxphi:ℂ) (x:Sphere) (ij:Axis×Axis):
    residual T R phi boxphi x ij=
      ((-boxphi+((n:ℂ)*(n+6)/(R:ℂ)^2)*phi)/2)*ev x (T ij):=by
  rcases ij with ⟨i,j⟩
  rw [residual,physical_lichnerowicz h]
  have E:(R:ℂ)≠0:=by exact_mod_cast hR
  field_simp [E];ring
theorem physical_mode {n:ℕ} {T:Field} (h:tensorTT n T) (R:ℝ) (hR:R≠0)
    (phi boxphi:ℂ) (hn:∃x:Sphere,∃ij:Axis×Axis,ev x (T ij)≠0):
    (∀x:Sphere,∀ij:Axis×Axis,residual T R phi boxphi x ij=0)↔
      boxphi=((n:ℂ)*(n+6)/(R:ℂ)^2)*phi:=by
  constructor
  · intro H
    obtain ⟨x,ij,hn⟩:=hn
    have E:=H x ij
    rw [exact_residual h R hR] at E
    have K:((-boxphi+((n:ℂ)*(n+6)/(R:ℂ)^2)*phi)/2)=0:=(mul_eq_zero.mp E).resolve_right hn
    have J:= (div_eq_zero_iff.mp K).resolve_right (by norm_num: (2:ℂ)≠0)
    linear_combination -J
  · intro H x ij
    rw [exact_residual h R hR,H];ring
end D4FluxActualTensorFreundRubinMass
#print axioms AdS4CFT3.D4FluxActualTensorFreundRubinMass.physical_mode
