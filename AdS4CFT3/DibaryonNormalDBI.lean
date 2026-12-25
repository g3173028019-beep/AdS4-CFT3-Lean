import AdS4CFT3.DeterminantJet
import AdS4CFT3.DibaryonNormalDynamics
/-! Full Lorentzian DBI second variation for a time-dependent CP² normal
graph. All mixed time–space entries of the induced metric are retained
before taking its determinant; they make no contribution at quadratic order. -/
noncomputable section
namespace AdS4CFT3.DibaryonNormalDBI
open DibaryonHyperplanes DibaryonNormalGraph DibaryonNormalJacobi DibaryonModuliMotion ToricLift Complex Matrix
open scoped BigOperators ComplexConjugate
abbrev Axis:=Fin 1⊕Fin 4
abbrev M5:=Matrix Axis Axis ℝ
def diag0:Axis→ℝ:=Sum.elim (fun _=> -1/4) (fun _=>1)
def wt:Axis→ℝ:=Sum.elim (fun _=> -4) (fun _=>1)
def temporal:Axis→ℝ:=Sum.elim (fun _=>1) (fun _=>0)
def spatialP:Axis→ℝ:=Sum.elim (fun _=>0) (fun _=>1)
def flight (v:ℂ) (d:Fin 4→ℂ):Axis→ℂ:=Sum.elim (fun _=>v) d
def tangents (V:Fin 4→E 2):Axis→E 2:=Sum.elim (fun _=>0) V
def h (a:ℂ) (s:ℝ):ℝ:=(1+s*‖a‖^2)⁻¹
def row (i:Axis) (a:ℂ) (s:ℝ):ℝ:=temporal i+spatialP i*h a s
def Gram (u:Axis→ℂ) (i j:Axis):ℝ:=(conj (u i)*u j).re
/-- Covariant Gram after left-multiplying by the inverse static metric.
No symmetry of this normalized matrix in ordinary coordinates is asserted. -/
def normalized (a:ℂ) (u:Axis→ℂ) (s:ℝ):M5:=fun i j=>
    (1:M5) i j*row i a s+wt i*(s*h a s^2)*Gram u i j
def raw (a:ℂ) (u:Axis→ℂ) (s:ℝ):M5:=diagonal diag0*normalized a u s
theorem initial_basis (V:Fin 4→E 2) (H:∀i j,(inner ℂ (V i) (V j)).re=(1:DibaryonNormalJacobi.M) i j) (i j:Axis):
    (inner ℂ (tangents V i) (tangents V j)).re=spatialP i*(1:M5) i j:=by
  rcases i with i|i <;> rcases j with j|j <;> simp [tangents,spatialP,H,Matrix.one_apply]
theorem physical_pullback {x:Mods} (F:Frame x) (w:E 2) (V:Fin 4→E 2) (hw:‖w‖=1)
    (P:∀i,inner ℂ w (V i)=0) (H:∀i j,(inner ℂ (V i) (V j)).re=(1:DibaryonNormalJacobi.M) i j)
    (a:ℂ) (u:Axis→ℂ) (r:ℝ) (i j:Axis):
    raw a u (r^2) i j = -temporal i*(1:M5) i j/4+
      (metric (lift F w ((r:ℂ)*a)) (lift F (tangents V i) ((r:ℂ)*u i)) (lift F (tangents V j) ((r:ℂ)*u j))).re:=by
  have O (k:Axis):inner ℂ w (tangents V k)=0:=by cases k <;> simp [tangents,P]
  rw [pair _ _ _ _ hw (O i) (O j)]
  let B:ℝ:=1+r^2*‖a‖^2
  change raw a u (r^2) i j=_+(inner ℂ (tangents V i) (tangents V j)/(B:ℂ)+(r:ℂ)^2*(conj (u i)*u j)/(B:ℂ)^2).re
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,Complex.add_re,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,initial_basis V H]
  rw [raw,Matrix.diagonal_mul];unfold normalized row Gram h B
  cases i <;> simp [diag0,temporal,spatialP,wt,div_eq_mul_inv] <;> ring
def variation (a:ℂ) (u:Axis→ℂ):M5:=fun i j=>
    (1:M5) i j*(spatialP i*(-‖a‖^2))+wt i*Gram u i j
set_option backward.isDefEq.respectTransparency.types false in
theorem entry (a:ℂ) (u:Axis→ℂ) (i j:Axis):
    HasDerivAt (fun s:ℝ=>normalized a u s i j) (variation a u i j) 0:=by
  let c:=‖a‖^2
  have dd:HasDerivAt (fun s:ℝ=>1+s*c) c 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add 1
  have dh:HasDerivAt (h a) (-c) 0:=by unfold h;simpa [c] using dd.fun_inv (by simp : 1+0*c≠0)
  have circle:HasDerivAt (fun s:ℝ=>s*h a s^2) 1 0:=by simpa [h] using (hasDerivAt_id (0:ℝ)).fun_mul (dh.fun_pow 2)
  have base:HasDerivAt (row i a) (spatialP i*(-c)) 0:=((dh.const_mul _).const_add _)
  simpa only [normalized,variation,c,one_mul,mul_one] using (base.const_mul ((1:M5) i j)).fun_add ((circle.const_mul (wt i)).mul_const (Gram u i j))
theorem trace (a v:ℂ) (d:Fin 4→ℂ):
    (variation a (flight v d)).trace=(∑i,‖d i‖^2)-4*‖a‖^2-4*‖v‖^2:=by
  simp [Matrix.trace,Matrix.diag,variation,flight,Gram,wt,spatialP,Fintype.sum_sum_type,Finset.sum_add_distrib,DibaryonDBIInertia.conj_self,←Complex.ofReal_pow];ring
theorem raw_determinant (a:ℂ) (u:Axis→ℂ) (s:ℝ):
    -4*(raw a u s).det=(normalized a u s).det:=by
  rw [raw,Matrix.det_mul,Matrix.det_diagonal,Fintype.prod_sum_type]
  simp [diag0];ring
theorem full_density (a v:ℂ) (d:Fin 4→ℂ):
    HasDerivAt (fun s:ℝ=> -Real.sqrt (-4*(raw a (flight v d) s).det))
      (2*‖v‖^2-((∑i,‖d i‖^2)-4*‖a‖^2)/2) 0:=by
  let u:=flight v d
  have Z:normalized a u 0=1:=by ext i j;cases i <;> simp [normalized,row,temporal,spatialP,h]
  have D:=DeterminantJet.derivative (normalized a u) (variation a u) Z (entry a u)
  rw [show (variation a u).trace=(∑i,‖d i‖^2)-4*‖a‖^2-4*‖v‖^2 from trace a v d] at D
  have z0:(normalized a u 0).det=1:=by rw [Z,Matrix.det_one]
  simp only [raw_determinant]
  convert (D.sqrt (by rw [z0];norm_num)).neg using 1 <;> rw [z0] <;> norm_num <;> ring
end AdS4CFT3.DibaryonNormalDBI
#print axioms AdS4CFT3.DibaryonNormalDBI.physical_pullback
#print axioms AdS4CFT3.DibaryonNormalDBI.full_density
