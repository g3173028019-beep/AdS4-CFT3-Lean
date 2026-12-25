import AdS4CFT3.DibaryonNormalGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! Second variation of the actual Fubini–Study volume of the CP²
normal graph. The −4 potential is the trace of the four-dimensional
spatial metric variation, not an input chosen to protect a zero mode. -/
noncomputable section
set_option maxHeartbeats 950000
namespace AdS4CFT3.DibaryonNormalJacobi
open DibaryonNormalGraph DibaryonHyperplanes DibaryonModuliMotion ToricLift Complex Matrix Polynomial
open scoped BigOperators ComplexConjugate Polynomial
abbrev M:=Matrix (Fin 4) (Fin 4) ℝ
def jetGram (d:Fin 4→ℂ):M:=fun i j=>(conj (d i)*d j).re
def spatial (a:ℂ) (d:Fin 4→ℂ) (s:ℝ):M:=
  (1+s*‖a‖^2)⁻¹ • (1+(s/(1+s*‖a‖^2)) • jetGram d)
theorem fitted {x:Mods} (F:Frame x) (w:E 2) (V:Fin 4→E 2) (hw:‖w‖=1)
    (orth:∀i,inner ℂ w (V i)=0) (orthon:∀i j,(inner ℂ (V i) (V j)).re=(1:M) i j)
    (a:ℂ) (d:Fin 4→ℂ) (r:ℝ) (i j:Fin 4):
    (metric (lift F w ((r:ℂ)*a)) (lift F (V i) ((r:ℂ)*d i)) (lift F (V j) ((r:ℂ)*d j))).re=spatial a d (r^2) i j:=by
  rw [pair _ _ _ _ hw (orth i) (orth j)]
  let b:ℝ:=1+r^2*‖a‖^2
  have h:b≠0:=by dsimp [b];positivity
  change (inner ℂ (V i) (V j)/(b:ℂ)+(r:ℂ)^2*(conj (d i)*d j)/(b:ℂ)^2).re=b⁻¹*((1:M) i j+(r^2/b)*(conj (d i)*d j).re)
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,Complex.add_re,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,orthon]
  field_simp <;> ring
theorem traceJet (d:Fin 4→ℂ):(jetGram d).trace=∑i,‖d i‖^2:=by
  simp only [Matrix.trace,Matrix.diag,jetGram,DibaryonDBIInertia.conj_self,Complex.ofReal_re]
theorem det_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] (A:Matrix ι ι ℝ):
    HasDerivAt (fun x:ℝ=>(1+x • A).det) A.trace 0:=by
  let p:=((1+(X:ℝ[X]) • A.map C).det).divX.divX
  have T:HasDerivAt (fun r:ℝ=>1+A.trace*r+p.eval r*r^2) A.trace 0:=by
    convert (((hasDerivAt_id (0:ℝ)).const_mul A.trace).const_add 1).fun_add ((p.hasDerivAt 0).fun_mul ((hasDerivAt_id (0:ℝ)).fun_pow 2)) using 1 <;> simp
  rw [show (fun x:ℝ=>(1+x • A).det)=(fun r:ℝ=>1+A.trace*r+p.eval r*r^2) from funext (fun r=>Matrix.det_one_add_smul r A)];exact T
theorem ratio (c τ:ℝ) (f:ℝ→ℝ) (F:HasDerivAt f τ 0) (F0:f 0=1):
    HasDerivAt (fun s:ℝ=>(1+s*c)⁻¹^4*f (s/(1+s*c))) (τ-4*c) 0:=by
  have den:HasDerivAt (fun s:ℝ=>1+s*c) c 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add 1
  have frac:HasDerivAt (fun s:ℝ=>s/(1+s*c)) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).fun_div den (by simp)
  have D:HasDerivAt (fun s:ℝ=>f (s/(1+s*c))) τ 0:=by
    have E:HasDerivAt f τ ((0:ℝ)/(1+0*c)):=by simpa using F
    simpa only [Function.comp_def,mul_one] using E.comp 0 frac
  have S:HasDerivAt (fun s:ℝ=>(1+s*c)⁻¹^4) (-4*c) 0:=by
    convert (den.fun_inv (by simp)).fun_pow 4 using 1 <;> simp <;> ring
  convert S.fun_mul D using 1 <;> simp [F0] <;> ring
theorem metric_det_variation (a:ℂ) (d:Fin 4→ℂ):
    HasDerivAt (fun s:ℝ=>(spatial a d s).det) ((∑i,‖d i‖^2)-4*‖a‖^2) 0:=by
  let A:=jetGram d
  let f:=fun s:ℝ=>(1+s • A).det
  have f0:f 0=1:=by simp [f]
  have Q:=ratio (‖a‖^2) A.trace f (det_derivative A) f0
  simpa only [spatial,Matrix.det_smul,Fintype.card_fin,smul_eq_mul,A,f,traceJet] using Q
theorem density_derivative (a:ℂ) (d:Fin 4→ℂ):
    HasDerivAt (fun s:ℝ=>Real.sqrt (spatial a d s).det) (((∑i,‖d i‖^2)-4*‖a‖^2)/2) 0:=by
  have one:(spatial a d 0).det=1:=by simp [spatial]
  convert (metric_det_variation a d).sqrt (by rw [one];norm_num) using 1 <;> rw [one] <;> norm_num
end AdS4CFT3.DibaryonNormalJacobi
#print axioms AdS4CFT3.DibaryonNormalJacobi.fitted
#print axioms AdS4CFT3.DibaryonNormalJacobi.density_derivative
