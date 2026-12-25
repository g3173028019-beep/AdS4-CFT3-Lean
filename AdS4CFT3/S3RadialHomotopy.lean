import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! # Smooth radial primitives and nonabelian Fock–Schwinger reconstruction
These are constructive identities for a connection 1-form in an affine
coordinate chart. No global gauge or path-independence hypothesis is asserted. -/
noncomputable section
namespace AdS4CFT3.OneLoop.RadialGauge
open MeasureTheory Set
open scoped Topology ContDiff
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
abbrev Form (E F:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E→E→L[ℝ]F
def primitive (A:Form E F)(x:E):F:=∫t in (0:ℝ)..1,A (t • x) x
def extD (A:Form E F)(x v w:E):F:=fderiv ℝ A x v w-fderiv ℝ A x w v
private theorem joint {A:Form E F}{n:ℕ∞}(hA:ContDiff ℝ n A):
    ContDiff ℝ n (fun p:E×ℝ=>A (p.2 • p.1) p.1) :=
  (hA.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
theorem smooth_primitive {A:Form E F}{n:ℕ∞}(hA:ContDiff ℝ n A):ContDiff ℝ n (primitive A):=by
  exact ContDiff.parametric_intervalIntegral (μ:=volume) (a:=0) (b:=1) (joint hA)
private def L (A:Form E F)(x:E)(t:ℝ):E→L[ℝ]F :=
  A (t • x)+t • (ContinuousLinearMap.apply ℝ F x).comp (fderiv ℝ A (t • x))
private theorem integrand_diff {A:Form E F}(hA:ContDiff ℝ 1 A)(t:ℝ)(x:E):
    HasFDerivAt (fun y=>A (t • y) y) (L A x t) x := by
  let D:E→L[ℝ]E:=t • ContinuousLinearMap.id ℝ E
  have hh:HasFDerivAt (fun y:E=>A (D y) y) _ x:=
    (((hA.differentiable (by norm_num) _).hasFDerivAt.comp x D.hasFDerivAt).clm_apply (hasFDerivAt_id x))
  convert hh using 1
  · rfl
  · ext1 v
    change A (t • x) v + t • (fderiv ℝ A (t • x) v) x = A (t • x) v+(fderiv ℝ A (t • x) (t • v)) x
    rw [map_smul];rfl
private theorem continuous_L {A:Form E F}(hA:ContDiff ℝ 1 A)(x:E):Continuous (L A x) := by
  have htx:Continuous (fun t:ℝ=>t • x):=continuous_id.smul continuous_const
  have hd:=hA.continuous_fderiv (by norm_num)
  exact (hA.continuous.comp htx).add (continuous_id.smul (continuous_const.clm_comp (hd.comp htx)))
theorem fderiv_primitive {A:Form E F}(hA:ContDiff ℝ 1 A)(x v:E) :
    fderiv ℝ (primitive A) x v=∫t in (0:ℝ)..1,A (t • x) v+t • (fderiv ℝ A (t • x) v) x := by
  have h:=intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume) (x₀:=x) (a:=0) (b:=1)
    (f:=fun y:E=>fun t:ℝ=>A (t • y) y) (u:=univ) (by simp) (joint hA).contDiffOn
  change HasFDerivAt (primitive A) _ x at h
  rw [h.fderiv]
  simp_rw [(integrand_diff hA _ _).fderiv]
  rw [ContinuousLinearMap.intervalIntegral_apply ((continuous_L hA x).intervalIntegrable 0 1)]
  rfl
private theorem radial_ftc {A:Form E F}(hA:ContDiff ℝ 1 A)(x v:E):
    (∫t in (0:ℝ)..1,A (t • x) v+t • (fderiv ℝ A (t • x) x) v)= A x v := by
  have hd (t:ℝ) : HasDerivAt (fun t:ℝ=>A (t • x) v) ((fderiv ℝ A (t • x) x) v) t:=by
    have htx:HasDerivAt (fun t:ℝ=>t • x) x t:=by simpa using (hasDerivAt_id t).smul_const x
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t
      ((hA.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t htx)
  have h1 (t:ℝ) : HasDerivAt (fun t:ℝ=>t • A (t • x) v) (A (t • x) v+t • (fderiv ℝ A (t • x) x) v) t:=by
    have hh:=(hasDerivAt_id t).smul (hd t)
    change HasDerivAt (fun s:ℝ=>s • A (s • x) v) _ t at hh
    simpa [add_comm] using hh
  have hc:Continuous (fun t:ℝ=>A (t • x) v+t • (fderiv ℝ A (t • x) x) v):=by
    have htx:Continuous (fun t:ℝ=>t • x):=continuous_id.smul continuous_const
    exact ((hA.continuous.comp htx).clm_apply continuous_const).add
      (continuous_id.smul ((((hA.continuous_fderiv (by norm_num)).comp htx).clm_apply continuous_const).clm_apply continuous_const))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>h1 t) (hc.intervalIntegrable 0 1)
/-- In coordinates, every smooth closed abelian 1-form has its *explicit*
radial primitive, with exactly its original Fréchet derivative. -/
theorem abelian_primitive {A:Form E F}(hA:ContDiff ℝ 1 A)
    (hc:∀x v w,extD A x v w=0)(x:E):fderiv ℝ (primitive A) x=A x := by
  ext1 v
  rw [fderiv_primitive hA]
  simp_rw [show ∀t:ℝ,(fderiv ℝ A (t • x) v) x=(fderiv ℝ A (t • x) x) v from fun t=>sub_eq_zero.mp (hc _ _ _)]
  exact radial_ftc hA x v
section Nonabelian
variable {R:Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
def curvature (A:Form E R)(x v w:E):R:=extD A x v w + (A x v*A x w - A x w*A x v)
def IsRadial (A:Form E R):Prop:=∀x,A x x=0
private theorem radial_tangent {A:Form E R}(hA:ContDiff ℝ 1 A)(hr:IsRadial A)(x v:E):
    (fderiv ℝ A x v) x= -A x v := by
  have h0:(fun y=>A y y)=fun _ :E=>(0:R):=funext hr
  have hh:=((hA.differentiable (by norm_num) x).hasFDerivAt.clm_apply (hasFDerivAt_id x)).fderiv
  change fderiv ℝ (fun y=>A y y) x=_ at hh
  rw [h0,(hasFDerivAt_const (𝕜:=ℝ) (x:=x) (c:=(0:R))).fderiv] at hh
  have hv:=congrArg (fun D:E→L[ℝ]R=>D v) hh
  change 0=A x v+(fderiv ℝ A x v) x at hv
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hv.symm)
/-- Exact nonabelian Fock–Schwinger formula. Unlike the abelian primitive,
this requires radial gauge, not commutativity or flatness. -/
theorem reconstruct {A:Form E R}(hA:ContDiff ℝ 1 A)(hr:IsRadial A)(x v:E):
    A x v = ∫t in (0:ℝ)..1,t • curvature A (t • x) x v := by
  rw [←radial_ftc hA x v]
  apply intervalIntegral.integral_congr;intro t _
  have hrx:t • A (t • x) x=0:=by rw [←map_smul];exact hr _
  have hd:t • (fderiv ℝ A (t • x) v) x= -A (t • x) v:=by rw [←map_smul];exact radial_tangent hA hr _ _
  simp only [curvature,extD,smul_add,smul_sub,←Algebra.smul_mul_assoc,←Algebra.mul_smul_comm _ _ (A (t • x) x),hrx,
    zero_mul,mul_zero,sub_zero,add_zero,hd]
  abel
theorem flat_radial_eq_zero {A:Form E R}(hA:ContDiff ℝ 1 A)(hr:IsRadial A)(hF:∀x v w,curvature A x v w=0):
    A=0 := by
  funext x;ext1 v
  rw [reconstruct hA hr x v]
  simp [hF]
end Nonabelian
#print axioms abelian_primitive
#print axioms reconstruct
#print axioms flat_radial_eq_zero
end AdS4CFT3.OneLoop.RadialGauge
