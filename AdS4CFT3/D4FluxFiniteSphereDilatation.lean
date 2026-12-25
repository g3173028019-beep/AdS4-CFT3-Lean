import AdS4CFT3.D4FluxFiniteSphereCurrentWard

/-! # Dilation current of the stress-tensor/scalar three-point function

For a sphere centered on the first insertion, u=cos θ and separation R,
the radial dilation flux of the separated conformal tensor is
(R+ru)²/s⁵−1/(3s³), s²=R²+2rRu+r². Integrate on a *finite* sphere:
the flux jumps from 8π/(3R³) to zero on enclosing both insertions.
In the Ward convention ∮n·(Tx)=−Δ on a scalar at the origin the tensor
coefficient is −3Δ C_O/(8π). The local conformal tensor and dilation Ward
law are standard CFT inputs (Osborn–Petkou, hep-th/9307010); no cubic
coupling is extracted from a scalar-harmonic overlap alone. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteSphereDilatation
open MeasureTheory Set
open D4FluxChargedScalarWardGeometry (separated)
abbrev squared (R r u:ℝ):ℝ:=D4FluxChargedScalarWardGeometry.sq R r u
def s (R r u:ℝ):ℝ:=Real.sqrt (squared R r u)
def reduced (R r u:ℝ):ℝ:=(R+r*u)^2/(s R r u)^5-1/(3*(s R r u)^3)
def kernel (R r y:ℝ):ℝ:=
  (y/(4*R^2)-((R^2-r^2)/(2*R^2)-1/3)*y⁻¹-((R^2-r^2)^2/(12*R^2))*(y⁻¹)^3)/(r*R)
def slope (R r y:ℝ):ℝ:=
  (1/(4*R^2)+((R^2-r^2)/(2*R^2)-1/3)/y^2+((R^2-r^2)^2/(4*R^2))/y^4)/(r*R)
theorem kernel_d (R r y:ℝ) (Y:y≠0) (H:R≠0) (P:r≠0):HasDerivAt (kernel R r) (slope R r y) y := by
  have I:=(hasDerivAt_id' y).inv Y
  have A:=((((hasDerivAt_id' y).div_const (4*R^2)).sub (I.const_mul ((R^2-r^2)/(2*R^2)-1/3))).sub
    ((I.pow 3).const_mul ((R^2-r^2)^2/(12*R^2)))).div_const (r*R)
  convert A using 1 <;>first | (funext t <;>rfl) | (unfold slope;simp only [Pi.inv_apply,Nat.reduceSub,inv_pow];field_simp [Y,H,P] <;>ring_nf <;>field_simp [Y,H,P] <;>ring)
theorem s_d (R r u:ℝ) (N:0<squared R r u):HasDerivAt (s R r) (r*R/s R r u) u := by
  have D:HasDerivAt (squared R r) (2*r*R) u:=by
    unfold squared D4FluxChargedScalarWardGeometry.sq
    convert (((hasDerivAt_id u).const_mul (2*r*R)).const_add (R^2)).add_const (r^2) using 1
      <;>first | (funext t <;>rfl) | (norm_num <;>ring)
  have Z:(s R r u)≠0:=(Real.sqrt_pos.mpr N).ne'
  convert D.sqrt N.ne' using 1 <;>first |rfl |(change _=_/(2*s R r u);field_simp [Z] <;>ring)
def primitive (R r u:ℝ):ℝ:=kernel R r (s R r u)
theorem primitive_d (R r u:ℝ) (H:0<R) (P:0<r) (N:0<squared R r u):
    HasDerivAt (primitive R r) (reduced R r u) u := by
  let y:=s R r u
  have Y:y≠0:=(Real.sqrt_pos.mpr N).ne'
  have E:y^2=R^2+2*r*R*u+r^2:=Real.sq_sqrt N.le
  have W:R+r*u=(y^2+(R^2-r^2))/(2*R):=by rw [E];field_simp [H.ne'] <;>ring
  have B:=(kernel_d R r y Y H.ne' P.ne').comp u (s_d R r u N)
  convert B using 1 <;>try rfl
  change (R+r*u)^2/y^5-1/(3*y^3)=slope R r y*(r*R/y)
  rw [W];unfold slope;field_simp [Y,H.ne',P.ne'];ring
theorem continuous_s (R r:ℝ):Continuous (s R r):=by unfold s squared D4FluxChargedScalarWardGeometry.sq;fun_prop
theorem integrated (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R):
    (∫u in (-1:ℝ)..1,reduced R r u)=primitive R r 1-primitive R r (-1) := by
  have S (u:ℝ) (U:u∈uIcc (-1:ℝ) 1):0<squared R r u:=by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at U;exact separated R r H P N u U.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u U=>primitive_d R r u H P (S u U))
  apply ContinuousOn.intervalIntegrable;intro u U
  have Y:s R r u≠0:=(Real.sqrt_pos.mpr (S u U)).ne'
  have X:Continuous (fun u:ℝ=>(R+r*u)^2):=by fun_prop
  have den:(3:ℝ)*(s R r u)^3≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 3 Y)
  have cA:ContinuousAt (fun v:ℝ=>3*(s R r v)^3) u:=
    (continuous_const.mul ((continuous_s R r).pow 3)).continuousAt
  have cB:ContinuousAt (fun v:ℝ=>1/(3*(s R r v)^3)) u:=
    continuousAt_const.div cA den
  exact ((X.continuousAt.div ((continuous_s R r).pow 5).continuousAt (pow_ne_zero 5 Y)).sub cB).continuousWithinAt
theorem odd (R r y:ℝ):kernel R r (-y)= -kernel R r y := by simp [kernel];ring
theorem plus (R r:ℝ) (H:0<R) (P:0<r):kernel R r (R+r)=2/(3*R^3) := by
  unfold kernel;field_simp [H.ne',P.ne',(add_pos H P).ne'];ring
theorem minus (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R):kernel R r (R-r)= -2/(3*R^3) := by
  unfold kernel;field_simp [H.ne',P.ne',sub_ne_zero.mpr N.symm];ring
theorem poles (R r:ℝ) (H:0<R) (P:0<r):s R r 1=R+r ∧s R r (-1)=|R-r| := by
  have A:squared R r 1=(R+r)^2:=by unfold squared D4FluxChargedScalarWardGeometry.sq;ring
  have B:squared R r (-1)=(R-r)^2:=by unfold squared D4FluxChargedScalarWardGeometry.sq;ring
  simp [s,A,B,Real.sqrt_sq_eq_abs,abs_of_pos (add_pos H P)]
def flux (R r:ℝ):ℝ:=2*Real.pi*∫u in (-1:ℝ)..1,reduced R r u
theorem inside (R r:ℝ) (P:0<r) (L:r<R):flux R r=8*Real.pi/(3*R^3) := by
  have H:=P.trans L;rw [flux,integrated _ _ H P L.ne,primitive,primitive,(poles R r H P).1,(poles R r H P).2,
    abs_of_pos (sub_pos.mpr L),plus R r H P,minus R r H P L.ne];ring
theorem outside (R r:ℝ) (H:0<R) (L:R<r):flux R r=0 := by
  have P:=H.trans L;rw [flux,integrated _ _ H P L.ne',primitive,primitive,(poles R r H P).1,(poles R r H P).2,
    abs_of_neg (sub_neg.mpr L),odd,plus R r H P,minus R r H P L.ne'];ring
def amplitude (R Δ c:ℝ):ℝ:=c*R^(3-2*Δ)
theorem coefficient (R r Δ c C:ℝ) (P:0<r) (L:r<R):
    amplitude R Δ c*flux R r= -Δ*D4FluxFiniteSphereCurrentWard.twoPoint R Δ C ↔c= -3*Δ*C/(8*Real.pi) := by
  have H:=P.trans L
  have Rp:R^(3-2*Δ)=R^3*R^(-2*Δ):=by
    rw [show (3:ℝ)-2*Δ=3+(-2*Δ) by ring,Real.rpow_add H,show R^(3:ℝ)=R^3 by norm_num]
  have E:amplitude R Δ c*flux R r=(c*(8*Real.pi)/3)*R^(-2*Δ):=by
    rw [amplitude,inside R r P L,Rp];field_simp [H.ne'] <;>ring
  have Z:R^(-2*Δ)≠0:=(Real.rpow_pos_of_pos H _).ne'
  rw [E,D4FluxFiniteSphereCurrentWard.twoPoint,←mul_assoc (-Δ) C _,mul_left_inj' Z]
  constructor <;>intro A <;>field_simp [Real.pi_ne_zero] at A ⊢ <;>linarith
end AdS4CFT3.D4FluxFiniteSphereDilatation
#print axioms AdS4CFT3.D4FluxFiniteSphereDilatation.coefficient
