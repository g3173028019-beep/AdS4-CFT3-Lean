import AdS4CFT3.D4FluxChargedScalarWardGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Compact-surface Ward normalization of the charged KK scalar three-point function

The charge integral is evaluated over a finite sphere, not inferred by
power counting at infinitesimal radius. The parity-even conformal structure
for two equal-dimension scalar primaries is an explicit CFT input; the
Noether Ward charge fixes its one free coefficient. For a sphere enclosing
only the first insertion the unnormalized flux is 4π/R; for a sphere
enclosing both insertions it is zero. With the scalar two-point coefficient
C_O, one obtains C_JOO=q C_O/(4π) in the convention of positive outward
charge at the first insertion. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteSphereCurrentWard
open MeasureTheory Set
open D4FluxChargedScalarWardGeometry (surfaceFlux current unit pos rel dot radial separated)
def primitive (R r u:ℝ):ℝ:=(R*u+r)/(R*Real.sqrt (D4FluxChargedScalarWardGeometry.sq R r u))
theorem derived (R r u:ℝ) (H:0<R) (N:0<D4FluxChargedScalarWardGeometry.sq R r u):HasDerivAt (primitive R r) (surfaceFlux R r u) u:=by
  have D:HasDerivAt (D4FluxChargedScalarWardGeometry.sq R r) (2*r*R) u:=by
    unfold D4FluxChargedScalarWardGeometry.sq;convert (((hasDerivAt_id u).const_mul (2*r*R)).const_add (R^2)).add_const (r^2) using 1 <;>first | (funext t <;>rfl) | (norm_num <;>ring)
  have P:HasDerivAt (fun x:ℝ=>R*x+r) R u:=by simpa using ((hasDerivAt_id u).const_mul R).add_const r
  have S:0<Real.sqrt (D4FluxChargedScalarWardGeometry.sq R r u):=Real.sqrt_pos.mpr N
  have A:=(P.div ((D.sqrt N.ne').const_mul R) (mul_ne_zero H.ne' S.ne'))
  change HasDerivAt (fun x:ℝ=>(R*x+r)/(R*Real.sqrt (D4FluxChargedScalarWardGeometry.sq R r x))) _ u
  convert A using 1 <;>try rfl
  let s:=Real.sqrt (D4FluxChargedScalarWardGeometry.sq R r u)
  have E:s^2=R^2+2*r*R*u+r^2:=Real.sq_sqrt N.le
  have B:R^2+r*R*u=s^2-r*(R*u+r):=by rw [E];ring
  unfold surfaceFlux;rw [B];dsimp only [s]
  field_simp [H.ne',S.ne'] <;>ring
theorem integral (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R):
    (∫u in (-1:ℝ)..1,surfaceFlux R r u)=primitive R r 1-primitive R r (-1) := by
  have sqc:Continuous (D4FluxChargedScalarWardGeometry.sq R r):=by unfold D4FluxChargedScalarWardGeometry.sq;fun_prop
  have D (x:ℝ) (U:x∈uIcc (-1:ℝ) 1):0<D4FluxChargedScalarWardGeometry.sq R r x:=by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at U
    exact separated R r H P N x U.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x U=>derived R r x H (D x U))
  apply ContinuousOn.intervalIntegrable
  intro x U
  change ContinuousWithinAt (fun u:ℝ=>(R^2+r*R*u)/(Real.sqrt (D4FluxChargedScalarWardGeometry.sq R r u))^3) _ x
  have A:Continuous (fun u:ℝ=>R^2+r*R*u):=by fun_prop
  exact A.continuousAt.continuousWithinAt.div
    ((Real.continuous_sqrt.comp sqc).pow 3).continuousAt.continuousWithinAt
    (pow_ne_zero _ (Real.sqrt_pos.mpr (D x U)).ne')
theorem endpoints (R r:ℝ) (H:0<R) (P:0<r):
    primitive R r 1=1/R ∧primitive R r (-1)=(r-R)/(R*|r-R|) := by
  have plus:D4FluxChargedScalarWardGeometry.sq R r 1=(r+R)^2:=by unfold D4FluxChargedScalarWardGeometry.sq;ring
  have minus:D4FluxChargedScalarWardGeometry.sq R r (-1)=(r-R)^2:=by unfold D4FluxChargedScalarWardGeometry.sq;ring
  simp only [primitive,plus,minus,Real.sqrt_sq_eq_abs,abs_of_pos (add_pos P H),mul_one,mul_neg_one]
  constructor
  · field_simp <;>ring
  · congr 1;ring
def flux (R r:ℝ):ℝ:=2*Real.pi*∫u in (-1:ℝ)..1,surfaceFlux R r u
theorem inside (R r:ℝ) (H:0<r) (small:r<R):flux R r=4*Real.pi/R := by
  have pos:=H.trans small
  rw [flux,integral R r pos H small.ne,(endpoints R r pos H).1,(endpoints R r pos H).2,abs_of_neg (sub_neg.mpr small)]
  have z:r-R≠0:=sub_ne_zero.mpr small.ne;field_simp <;>ring
theorem outside (R r:ℝ) (H:0<R) (large:R<r):flux R r=0 := by
  have pos:=H.trans large
  rw [flux,integral R r H pos large.ne',(endpoints R r H pos).1,(endpoints R r H pos).2,abs_of_pos (sub_pos.mpr large)]
  have z:r-R≠0:=(sub_pos.mpr large).ne';field_simp <;>ring
/-- φ integral has already given 2π; as in spherical surface integration
u=cos θ, r² dot(n,J) is the angular area density. -/
def tensorFlux (R r φ:ℝ):ℝ:=2*Real.pi*∫u in (-1:ℝ)..1,
  r^2*dot (unit u φ) (current (pos r u φ) (rel R r u φ))
theorem actual (R r φ:ℝ) (H:0<R) (P:0<r) (N:r≠R):tensorFlux R r φ=flux R r := by
  unfold tensorFlux flux;congr 1
  apply intervalIntegral.integral_congr;intro u U
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at U
  exact radial R r H P N u φ (abs_le.mpr U)
def twoPoint (R Δ C:ℝ):ℝ:=C*R^(-2*Δ)
def threeAmplitude (R Δ coeff:ℝ):ℝ:=coeff*R^(1-2*Δ)
theorem normalization (R r Δ coeff q C:ℝ) (H:0<r) (small:r<R):
    threeAmplitude R Δ coeff*flux R r=q*twoPoint R Δ C ↔ coeff=q*C/(4*Real.pi) := by
  have P:=H.trans small
  have E:R^(1-2*Δ)=R*R^(-2*Δ):=by rw [sub_eq_add_neg,Real.rpow_add P,Real.rpow_one];congr 2;ring
  have Z:R^(-2*Δ)≠0:=(Real.rpow_pos_of_pos P _).ne'
  have K:threeAmplitude R Δ coeff*flux R r=coeff*(4*Real.pi)*R^(-2*Δ):=by
    rw [inside R r H small,threeAmplitude,E];field_simp [P.ne'] <;>ring
  rw [K,twoPoint,←mul_assoc q C _,mul_left_inj' Z,eq_div_iff (by positivity : (4:ℝ)*Real.pi≠0)]
theorem charge_cancels (R r Δ coeff:ℝ) (H:0<R) (large:R<r):threeAmplitude R Δ coeff*flux R r=0:=by rw [outside R r H large,mul_zero]
end AdS4CFT3.D4FluxFiniteSphereCurrentWard
#print axioms AdS4CFT3.D4FluxFiniteSphereCurrentWard.normalization
