import AdS4CFT3.DibaryonAdSChart
import AdS4CFT3.DibaryonNormalDBI
/-! Three transverse motions in AdS₄ are uncharged over the bead's CP².
The Lorentzian worldvolume determinant and vanishing RR six-form force
are evaluated before separating modes. -/
noncomputable section
namespace AdS4CFT3.DibaryonAdSTransverse
open Geometry Geometry.GlobalTime DibaryonAdSChart DibaryonNormalDBI Matrix
open scoped BigOperators
def G (y:W) (v:Axis→W) (i j:Axis):ℝ:=
  wt i/4*(-normSq3 y*temporal i*temporal j+spatialDot (v i) (v j))
def correction (y:W) (v:Axis→W) (i j:Axis):ℝ:=
  -(wt i)/4*spatialDot y (v i)*spatialDot y (v j)
def N (y:W) (v:Axis→W) (s:ℝ):M5:=fun i j=>
  (1:M5) i j+s*G y v i j+(s^2/(1+s*normSq3 y))*correction y v i j
def actual (y:W) (v:Axis→W) (s:ℝ):M5:=diagonal diag0*N y v s
theorem scale_dot (a b:ℝ) (v w:W):spatialDot (a • v) (b • w)=a*b*spatialDot v w:=by simp [spatialDot];ring
theorem scale_norm (a:ℝ) (v:W):normSq3 (a • v)=a^2*normSq3 v:=by simp [normSq3];ring
theorem christoffel_free (t r:ℝ) (y:W) (v:Axis→W) (i j:Axis):
    actual y v (r^2) i j=spatialP i*(1:M5) i j+
    B (velocity t (r • y) (temporal i) (r • v i)) (velocity t (r • y) (temporal j) (r • v j))/4:=by
  rw [actual,Matrix.diagonal_mul,DibaryonAdSChart.metric,g,scale_norm,scale_dot,scale_dot,scale_dot]
  have h:1+r^2*normSq3 y≠0:=by unfold normSq3;positivity
  unfold N G correction
  rcases i with i|i <;> rcases j with j|j <;>
    try (fin_cases i)
    <;> try (fin_cases j)
    <;> simp [diag0,temporal,wt,spatialP,Matrix.one_apply] <;> field_simp <;> ring
set_option backward.isDefEq.respectTransparency.types false in
theorem jet (y:W) (v:Axis→W) (i j:Axis):HasDerivAt (fun s:ℝ=>N y v s i j) (G y v i j) 0:=by
  let d:=normSq3 y
  have den:HasDerivAt (fun s:ℝ=>1+s*d) d 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const d).const_add 1
  have zz:HasDerivAt (fun s:ℝ=>s^2/(1+s*d)) 0 0:=by simpa using ((hasDerivAt_id (0:ℝ)).fun_pow 2).fun_div den (by simp)
  simpa [N,d] using ((((hasDerivAt_id (0:ℝ)).mul_const (G y v i j)).const_add ((1:M5) i j)).fun_add (zz.mul_const (correction y v i j)))
def traceV (y v:W) (d:Fin 4→W):ℝ:=normSq3 y-spatialDot v v+(∑i,spatialDot (d i) (d i))/4
def fieldJet (v:W) (d:Fin 4→W):Axis→W:=Sum.elim (fun _=>v) d
theorem trace (y v:W) (d:Fin 4→W):
    Matrix.trace (G y (fieldJet v d))=traceV y v d:=by
  simp [G,fieldJet,wt,temporal,traceV,Matrix.trace,Matrix.diag,Fintype.sum_sum_type,←Finset.mul_sum,div_eq_inv_mul];ring
theorem dbi (y v:W) (d:Fin 4→W):
    HasDerivAt (fun s:ℝ=> -Real.sqrt (-4*(actual y (fieldJet v d) s).det))
      ((spatialDot v v-normSq3 y-(∑i,spatialDot (d i) (d i))/4)/2) 0:=by
  let u:=fieldJet v d
  have Z:N y u 0=1:=by ext i j;simp [N]
  have D:=DeterminantJet.derivative (N y u) (G y u) Z (jet y u)
  have eq (s:ℝ): -4*(actual y u s).det=(N y u s).det:=by
    rw [actual,Matrix.det_mul,Matrix.det_diagonal,Fintype.prod_sum_type];simp [diag0];ring
  have z0:(N y u 0).det=1:=by rw [Z,Matrix.det_one]
  simp_rw [show fieldJet v d=u by rfl,eq]
  rw [show Matrix.trace (G y u)=traceV y v d from trace y v d] at D
  convert (D.sqrt (by rw [z0];norm_num)).neg using 1 <;> rw [z0] <;> norm_num [traceV] <;> ring
/-- The leading background RR six-form is entirely internal.
Insertion of two external variations in its product-space pullback vanishes. -/
theorem no_magnetic_force (c d e f:ToricLift.E 3):
    DibaryonModuliWZ.volume6 0 0 c d e f=0:=by simp [DibaryonModuliWZ.volume6,DibaryonModuliWZ.J]
end AdS4CFT3.DibaryonAdSTransverse
#print axioms AdS4CFT3.DibaryonAdSTransverse.christoffel_free
#print axioms AdS4CFT3.DibaryonAdSTransverse.dbi
