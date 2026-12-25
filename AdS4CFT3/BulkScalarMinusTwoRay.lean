import AdS4CFT3.BulkScalarCurrentJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Δ=1 and Δ=2 pair at m²L²=−2: a fully evaluable AdS₄ energy ray

Φ=αz+βz² solves the homogeneous static KG equation exactly. Its raw
Killing energy has *no αβ cross term*. The finite cross term in the
Hardy-improved energy comes from the actual local UV surface term, not
from bulk stress. Subtracting only the leading UV divergence instead
gives a different finite part for mixed data; neither prescription is
silently identified with an arbitrary designer boundary condition.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.MinusTwoDisk
open BulkDiskModular ScalarModularCurrent

def profile (A B z : ℝ) := A*z+B*z^2
def slope (A B z : ℝ) := A+2*B*z
def raw (A B H z : ℝ) := (H^2-z^2)*(-A^2/z^2+2*B^2)
def square (A B H z : ℝ) := (H^2-z^2)*B^2+2*(A+B*z)^2
def face (A B H z : ℝ) := (H^2-z^2)*(A+B*z)^2/z
def onlyDivergent (A H ε : ℝ) := H^2*A^2/ε
def improvedPrimitive (A B H z : ℝ) :=
  (H^2*B^2+2*A^2)*z+2*A*B*z^2+B^2*z^3/3
def energyRay (A B H : ℝ) := 2*A^2*H+2*A*B*H^2+(4/3)*B^2*H^3
def minimalRay (A B H : ℝ) := 2*A^2*H+(4/3)*B^2*H^3

theorem profile_jet (A B z : ℝ) : HasDerivAt (profile A B) (slope A B z) z := by
  apply (((hasDerivAt_id' z).const_mul A).fun_add (((hasDerivAt_id' z).fun_pow 2).const_mul B)).congr_deriv
  unfold slope; ring

theorem slope_jet (A B z : ℝ) : HasDerivAt (slope A B) (2*B) z := by
  apply (((hasDerivAt_id' z).const_mul (2*B)).const_add A).congr_deriv; ring

theorem bulk_equation (A B z : ℝ) :
    z^2*deriv (slope A B) z-2*z*deriv (profile A B) z+2*profile A B z=0 := by
  rw [(slope_jet A B z).deriv,(profile_jet A B z).deriv]; unfold profile slope; ring

theorem physical_raw (L R A B H x y z : ℝ) (rp : 0<R) (zp : 0<z) (cap : H^2=R^2-x^2-y^2) :
    current L (-2) R (profile A B z) (v4 0 x y z) (v4 0 0 0 (slope A B z)) 0=
      π*L^2/(2*R)*raw A B H z := by
  simp [current,massLag,pairing,mink,sign,boost,radiusSq,v4,conformal,profile,slope,raw,cap]
  field_simp [rp.ne',zp.ne'] <;> ring

theorem primitive_jet (A B H z : ℝ) : HasDerivAt (improvedPrimitive A B H) (square A B H z) z := by
  have X:=hasDerivAt_id' z
  apply (((X.const_mul (H^2*B^2+2*A^2)).fun_add ((X.fun_pow 2).const_mul (2*A*B))).fun_add
    (((X.fun_pow 3).const_mul (B^2)).div_const 3)).congr_deriv
  unfold square; ring

theorem surface_derivative (A B H : ℝ) {z : ℝ} (zp : 0<z) :
    HasDerivAt (face A B H) (raw A B H z-square A B H z) z := by
  have X:=hasDerivAt_id' z
  have f:=((X.const_mul B).const_add A).fun_pow 2
  apply ((((X.fun_pow 2).const_sub (H^2)).fun_mul f).fun_div X zp.ne').congr_deriv
  unfold raw square; field_simp [zp.ne'] <;> ring

theorem completed_integral (A B H w : ℝ) :
    (∫z in w..H,square A B H z)=energyRay A B H-improvedPrimitive A B H w := by
  have C : Continuous (square A B H) := by unfold square; fun_prop
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=H) (fun z _=>primitive_jet A B H z) (C.intervalIntegrable ..)
  rw [J]; unfold energyRay improvedPrimitive; ring

theorem finite_bare (A B : ℝ) {H ε : ℝ} (ep : 0<ε) (cap : ε≤H) :
    (∫z in ε..H,raw A B H z)+face A B H ε=energyRay A B H-improvedPrimitive A B H ε := by
  have C : ContinuousOn (raw A B H) (Icc ε H) := by
    unfold raw; fun_prop (disch := intro z hz; exact pow_ne_zero 2 (ep.trans_le hz.1).ne')
  have S : Continuous (square A B H) := by unfold square; fun_prop
  have r:=C.intervalIntegrable_of_Icc (μ:=volume) cap; have sq:=S.intervalIntegrable (μ:=volume) ε H
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=ε) (b:=H) (fun z hz=>by
    rw [uIcc_of_le cap] at hz; exact surface_derivative A B H (ep.trans_le hz.1)) (r.sub sq)
  rw [intervalIntegral.integral_sub r sq,completed_integral] at K
  have fh : face A B H H=0 := by simp [face]
  rw [fh,zero_sub] at K; linarith only [K]

theorem cutoff_counterterm (A B H : ℝ) {ε : ℝ} (ep : 0<ε) :
    face A B H ε-onlyDivergent A H ε=
      2*A*B*H^2+(B^2*H^2-A^2)*ε-2*A*B*ε^2-B^2*ε^3 := by
  unfold face onlyDivergent; field_simp [ep.ne']; ring

theorem two_schemes (A B : ℝ) {H : ℝ} (hp : 0<H) :
    Tendsto (fun ε=>(∫z in ε..H,raw A B H z)+face A B H ε) (𝓝[>] 0) (𝓝 (energyRay A B H)) ∧
    Tendsto (fun ε=>(∫z in ε..H,raw A B H z)+onlyDivergent A H ε) (𝓝[>] 0) (𝓝 (minimalRay A B H)) := by
  have V : Continuous (fun ε=>energyRay A B H-improvedPrimitive A B H ε) := by unfold improvedPrimitive; fun_prop
  have J : Tendsto (fun ε=>(∫z in ε..H,raw A B H z)+face A B H ε) (𝓝[>] 0) (𝓝 (energyRay A B H)) := by
    have K:=V.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
    simp [improvedPrimitive] at K
    apply K.congr'; filter_upwards [Ioo_mem_nhdsGT hp] with ε e
    simpa [improvedPrimitive] using (finite_bare A B e.1 e.2.le).symm
  refine ⟨J,?_⟩
  have V2 : Continuous (fun ε:ℝ=>2*A*B*H^2+(B^2*H^2-A^2)*ε-2*A*B*ε^2-B^2*ε^3) := by fun_prop
  have K:=V2.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  simp only [mul_zero,add_zero,zero_pow two_ne_zero,zero_pow (by decide : (3:ℕ)≠0),sub_zero] at K
  have T:=J.sub K
  rw [show energyRay A B H-2*A*B*H^2=minimalRay A B H by unfold energyRay minimalRay; ring] at T
  apply T.congr'; filter_upwards [self_mem_nhdsWithin] with ε e
  rw [←cutoff_counterterm A B H (show 0<ε from e)]; ring

theorem ray_coercivity (A B H : ℝ) :
    energyRay A B H=2*H*(A+B*H/2)^2+(5/6)*B^2*H^3 := by unfold energyRay; ring

#print axioms physical_raw
#print axioms two_schemes
end AdS4CFT3.MinusTwoDisk
