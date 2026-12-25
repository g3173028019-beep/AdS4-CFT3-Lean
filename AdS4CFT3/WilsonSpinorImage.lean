import AdS4CFT3.WilsonTwoLoop
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Boundary image spinor for the wrapped M2 two-loop coefficient
A direct upper-half-plane image computation fixes the *value* of the
massless propagator from the imposed boundary projector. The two possible
domains yield opposite numbers although the massless bulk operator is the
same. The physical input is that the conjugate Dirichlet chiral partner
selects the plus projector (arXiv:2609.14497v3, (2.12), (4.12), Appendix I).
We do not silently set the zero mode equal to the branch needed to match the
answer. We prove uniqueness of the reflection matrix from its boundary
equation and evaluate the subtracted trace of the image propagator. -/
noncomputable section
namespace AdS4CFT3.Wilson.TwoLoop
open Matrix
abbrev Spin := Matrix (Fin 2) (Fin 2) ℝ
def gt:Spin:=!![1,0;0,-1]
def gz:Spin:=!![0,1;1,0]
def chir:Spin:=gz*gt
inductive Domain where | plus | minus deriving DecidableEq
def sign:Domain→ℝ | .plus=>1 | .minus=> -1
def proj:Domain→Spin | .plus=>!![1,0;0,0] | .minus=>!![0,0;0,1]
def reflection (d:Domain):Spin:=(-sign d) • gt
/-- Free two-dimensional Euclidean massless Dirac kernel in an orthonormal frame. -/
def plane (t z:ℝ):Spin:=(1/(2*Real.pi*(t^2+z^2))) • (t • gt+z • gz)
def hasDomain (d:Domain)(B:Spin):Prop:=∀t z:ℝ,0<z→
  proj d*(plane t (-z)+plane t z*B)=0
theorem reflected_kernel_has_domain (d:Domain):hasDomain d (reflection d):=by
  intro t z hz
  cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [proj,reflection,sign,plane,gz,gt,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring
private theorem row1 {B:Spin}{d:Domain}(h:hasDomain d B)(i j:Fin 2):
    (proj d*(plane 0 (-1)+plane 0 1*B)) i j=0:=congrFun (congrFun (h 0 1 zero_lt_one) i) j
private theorem row2 {B:Spin}{d:Domain}(h:hasDomain d B)(i j:Fin 2):
    (proj d*(plane 1 (-1)+plane 1 1*B)) i j=0:=congrFun (congrFun (h 1 1 zero_lt_one) i) j
/-- Merely requiring the Green image to obey the homogeneous boundary
projector at all tangential separations determines *every* matrix entry. -/
theorem reflection_unique {d:Domain}{B:Spin}(h:hasDomain d B):B=reflection d:=by
  cases d
  · have ha:=row1 h 0 0;have hb:=row1 h 0 1;have hc:=row2 h 0 0;have hd:=row2 h 0 1
    simp [proj,plane,gz,gt,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Function.comp_def] at ha hb hc hd
    try field_simp [Real.pi_ne_zero] at ha
    try field_simp [Real.pi_ne_zero] at hb
    try field_simp [Real.pi_ne_zero] at hc
    try field_simp [Real.pi_ne_zero] at hd
    ext i j;fin_cases i <;> fin_cases j <;> simp [reflection,sign,gt] <;> linarith
  · have ha:=row1 h 1 0;have hb:=row1 h 1 1;have hc:=row2 h 1 0;have hd:=row2 h 1 1
    simp [proj,plane,gz,gt,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,Matrix.vecHead,Matrix.vecTail,Matrix.vecMul,dotProduct,Function.comp_def] at ha hb hc hd
    try field_simp [Real.pi_ne_zero] at ha
    try field_simp [Real.pi_ne_zero] at hb
    try field_simp [Real.pi_ne_zero] at hc
    try field_simp [Real.pi_ne_zero] at hd
    ext i j;fin_cases i <;> fin_cases j <;> simp [reflection,sign,gt] <;> linarith
theorem direct_trace (t z:ℝ):Matrix.trace (chir*plane t z)=0:=by
  simp [chir,gz,gt,plane,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,Matrix.diag]
/-- The conformal factors √z√z' at coincident positive radial coordinate
yield z, while the image is separated by the finite normal distance 2z. -/
def imageValue (z:ℝ)(B:Spin):ℝ:= (1/2)*Matrix.trace (chir*(z • (plane 0 (2*z)*B)))
theorem image_trace {d:Domain}{B:Spin}(h:hasDomain d B){z:ℝ}(hz:0<z):
    imageValue z B=sign d/(4*Real.pi) := by
  rw [reflection_unique h]
  cases d <;> simp [imageValue,reflection,sign,chir,gz,gt,plane,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,Matrix.diag] <;>
    field_simp [hz.ne',Real.pi_ne_zero] <;> ring
theorem dirichlet_two_loop {k:ℕ}(hk:2<k){B:Spin}(hB:hasDomain .plus B){z:ℝ}(hz:0<z)
    (U b f:ℝ)(M:ℕ)(H:b-f=traceCut k U (imageValue z B) M):twoLoop k b f=0:=by
  rw [image_trace hB hz] at H;exact susy_two_loop_zero hk U b f M H
theorem opposite_two_loop {k:ℕ}(hk:2<k){B:Spin}(hB:hasDomain .minus B){z:ℝ}(hz:0<z)
    (U b f:ℝ)(M:ℕ)(H:b-f=traceCut k U (imageValue z B) M):
    twoLoop k b f=3*k/(2*Real.pi^2):=by
  rw [two_loop_cut hk U _ b f M H,image_trace hB hz];simp [sign];field_simp [Real.pi_ne_zero] <;> ring
/-- Actual individual symmetric KK sums, with arbitrary common regularization;
no premise asserts boson–fermion equality or the numerical zero mode. -/
theorem wrapped_probe_two_loop {k:ℕ}(hk:2<k)(M:ℕ)(U c:ℝ){B:Spin}
    (hB:hasDomain .plus B){z:ℝ}(hz:0<z):
    twoLoop k (bosonCut k M U c) (fermionCut k M U (imageValue z B) c)=0:=by
  rw [individual_two_loop hk,image_trace hB hz];simp [sign]
#print axioms wrapped_probe_two_loop
#print axioms reflection_unique
#print axioms image_trace
#print axioms dirichlet_two_loop
end AdS4CFT3.Wilson.TwoLoop
