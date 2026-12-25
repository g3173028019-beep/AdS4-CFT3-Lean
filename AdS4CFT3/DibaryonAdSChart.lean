import AdS4CFT3.GlobalTime
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Regular Cartesian coordinates at the global AdS₄ center and their
induced Lorentz metric. These are smooth at the wrapped brane, unlike
the radial spherical coordinates there. -/
noncomputable section
namespace AdS4CFT3.DibaryonAdSChart
open Geometry Geometry.GlobalTime
abbrev W:=Spatial
def rho (y:W):ℝ:=toradius 1 y
def point (t:ℝ) (y:W):Ambient:=![rho y*Real.cos t,rho y*Real.sin t,y 0,y 1,y 2]
theorem projection (t:ℝ) (y:W):(globalProjection 1 (t,y)).val=point t y:=by
  ext i;fin_cases i <;> simp [globalProjection,globalPoint,point,rho,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
def line (y v:W) (s:ℝ):W:=fun i=>y i+s*v i
def slope (y v:W):ℝ:=spatialDot y v/rho y
def velocity (t:ℝ) (y:W) (a:ℝ) (v:W):Ambient:=
  ![slope y v*Real.cos t-rho y*Real.sin t*a,slope y v*Real.sin t+rho y*Real.cos t*a,v 0,v 1,v 2]
theorem rho_jet (y v:W):HasDerivAt (fun s:ℝ=>rho (line y v s)) (slope y v) 0:=by
  have l (i:Fin 3):HasDerivAt (fun s:ℝ=>line y v s i) (v i) 0:=by simpa [line] using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (y i)
  have D:HasDerivAt (fun s:ℝ=>1+normSq3 (line y v s)) (2*spatialDot y v) 0:=by
    convert (((l 0).fun_pow 2).fun_add ((l 1).fun_pow 2)|>.fun_add ((l 2).fun_pow 2)).const_add 1 using 1 <;> simp [normSq3,spatialDot,line] <;> ring
  have h:0<1+normSq3 (line y v 0):=by unfold normSq3;positivity
  convert D.sqrt h.ne' using 1
  · funext s;simp [rho,toradius]
  · have init:line y v 0=y:=by ext i;simp [line]
    rw [init];simp [slope,rho,toradius];ring
theorem derivative (t:ℝ) (y:W) (a:ℝ) (v:W):
    HasDerivAt (fun s:ℝ=>point (t+s*a) (line y v s)) (velocity t y a v) 0:=by
  have ht:HasDerivAt (fun s:ℝ=>t+s*a) a 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add t
  have c:=(Real.hasDerivAt_cos t).comp_of_eq 0 ht (by simp)
  have k:=(Real.hasDerivAt_sin t).comp_of_eq 0 ht (by simp)
  have r:=rho_jet y v
  have init:line y v 0=y:=by ext i;simp [line]
  have l (i:Fin 3):HasDerivAt (fun s:ℝ=>line y v s i) (v i) 0:=by simpa [line] using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (y i)
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · convert r.fun_mul c using 1 <;> simp [point,velocity,Function.comp_def,init] <;> ring
  · convert r.fun_mul k using 1 <;> simp [point,velocity,Function.comp_def,init] <;> ring
  · exact l 0
  · exact l 1
  · exact l 2
def g (y:W) (a b:ℝ) (v w:W):ℝ:=
    -(1+normSq3 y)*a*b+spatialDot v w-spatialDot y v*spatialDot y w/(1+normSq3 y)
theorem metric (t:ℝ) (y:W) (a b:ℝ) (v w:W):
    B (velocity t y a v) (velocity t y b w)=g y a b v w:=by
  have S:(rho y)^2=1+normSq3 y:=by simpa [rho] using toradius_sq 1 y
  have non:rho y≠0:=(toradius_pos 1 (by norm_num) y).ne'
  have A:B (velocity t y a v) (velocity t y b w)=
      -(slope y v*slope y w+(rho y)^2*a*b)+spatialDot v w:=by
    simp [B,velocity,spatialDot]
    linear_combination -(slope y v*slope y w+(rho y)^2*a*b)*Real.sin_sq_add_cos_sq t
  rw [A,g,←S,slope,slope];field_simp;ring
end AdS4CFT3.DibaryonAdSChart
#print axioms AdS4CFT3.DibaryonAdSChart.projection
#print axioms AdS4CFT3.DibaryonAdSChart.derivative
#print axioms AdS4CFT3.DibaryonAdSChart.metric
