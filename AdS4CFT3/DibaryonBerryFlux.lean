import AdS4CFT3.DibaryonHyperplanes
import AdS4CFT3.TypeIIAFlux
/-! Transgression of RR six-flux through the incidence family of wrapped CP²'s.
The pencil sweeps CP³ once, except on its fixed projective line. We derive
the effective Berry curvature and its period by a positive real Jacobian
and a fiber integral, not by assigning degree N to the moduli space. -/
noncomputable section
namespace AdS4CFT3.DibaryonBerryFlux
open ToricGram ToricLift ToricVolume DibaryonHyperplanes TypeIIAScales TypeIIAFlux Complex MeasureTheory Set
open scoped BigOperators
def mom (r:ℝ) (t:Vec 2):Vec 3:=![r*head t,t 0,t 1]
def ang (a:ℝ) (p:Vec 2):Vec 3:=![a,p 0,p 1]
theorem first (r:ℝ) (t:Vec 2):head (mom r t)=(1-r)*head t:=by simp [head,mom,Fin.sum_univ_three,Fin.sum_univ_two];ring
theorem single (r:ℝ):head ![r]=1-r:=by simp [head]
theorem phase0 (x:ℝ):W x 0=(Real.sqrt x:ℂ):=by simp [W,HopfMetric.expz]
theorem swept_lift (r a:ℝ) (t p:Vec 2) (hr:0≤r) (h₁:r≤1):
    fiberVector (z ![r] ![a]) (z t p)=z (mom r t) (ang a p):=by
  apply PiLp.ext;intro i;fin_cases i
  · change W (head ![r]) 0*W (head t) 0=W (head (mom r t)) 0
    rw [first,single,phase0,phase0,phase0,Real.sqrt_mul (by linarith),Complex.ofReal_mul]
  · change W r a*W (head t) 0=W (r*head t) a
    rw [phase0,W,W,Real.sqrt_mul hr,Complex.ofReal_mul];ring
  · rfl
  · rfl
def jacM (r:ℝ) (t:Vec 2):Matrix (Fin 3) (Fin 3) ℝ:=!![head t,-r,-r;0,1,0;0,0,1]
theorem moments_deriv (r:ℝ) (t:Vec 2) (v:Vec 3):
    HasDerivAt (fun h:ℝ=>mom (r+h*v 0) ![t 0+h*v 1,t 1+h*v 2]) ((jacM r t).mulVec v) 0:=by
  have line (x y:ℝ):HasDerivAt (fun h:ℝ=>x+h*y) y 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const y).const_add x
  have H:HasDerivAt (fun h:ℝ=>head ![t 0+h*v 1,t 1+h*v 2]) (-(v 1+v 2)) 0:=by simpa [head,Fin.sum_univ_two] using (hasDerivAt_const (0:ℝ) 1).fun_sub ((line (t 0) (v 1)).fun_add (line (t 1) (v 2)))
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · convert (line r (v 0)).fun_mul H using 1
    · rfl
    · simp [jacM,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two,head];ring
  · simpa [mom,jacM,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using line (t 0) (v 1)
  · simpa [mom,jacM,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using line (t 1) (v 2)
theorem jacobian (r:ℝ) (t:Vec 2):(jacM r t).det=head t:=by simp [jacM,Matrix.det_fin_three]
def density (r:ℝ) (t:Vec 2):ℝ:=(jacM r t).det*jac (mom r t)
theorem pullback (r:ℝ) (t:Vec 2) (hr:r∈Ioo (0:ℝ) 1) (ht:∀i,0<t i) (h0:0<head t):
    density r t=head t/8:=by
  have e:∀i,0<mom r t i:=by intro i;fin_cases i;exact mul_pos hr.1 h0;exact ht 0;exact ht 1
  have b:0<head (mom r t):=by rw [first];exact mul_pos (sub_pos.mpr hr.2) h0
  rw [density,jacobian,jac,ToricGram.density _ e b];norm_num;ring
/-- Fiber pushforward. The angular periods are the two 2π cycles in the full
CP² torus, not the angle of the moduli pencil itself. -/
def fiberIntegral (r:ℝ):ℝ:=(2*Real.pi)^2*∫x in Ioo (0:ℝ) 1,∫y in Ioo (0:ℝ) (1-x),density r ![x,y]
theorem fiber_value {r:ℝ} (hr:r∈Ioo (0:ℝ) 1):fiberIntegral r=Real.pi^2/12:=by
  have cut (x:ℝ) (hx:x∈Ioo (0:ℝ) 1): (∫y in Ioo (0:ℝ) (1-x),density r ![x,y])=(1-x)^2/16:=by
    have H (y:ℝ) (hy:y∈Ioo (0:ℝ) (1-x)):density r ![x,y]=(1-x-y)^1*(1/8):=by
      have pos:∀i,0<(![x,y]:Vec 2) i:=by intro i;fin_cases i;exact hx.1;exact hy.1
      have h:0<head ![x,y]:=by simp [head,Fin.sum_univ_two];linarith [hy.2]
      rw [pullback _ _ hr pos h];simp [head,Fin.sum_univ_two];ring
    rw [setIntegral_congr_fun measurableSet_Ioo H,integral_mul_const,ToricVolume.slice _ (by linarith [hx.2]) 1];norm_num;ring
  rw [fiberIntegral,setIntegral_congr_fun measurableSet_Ioo cut,show (fun x:ℝ=>(1-x)^2/16)=(fun x=>(1-x)^2*(1/16)) by funext x;ring,integral_mul_const,ToricVolume.slice 1 (by norm_num) 2];norm_num;ring
/-- The wrapped D4 WZ transgression convention: F_Berry is 2π times the
fiber integral of the *normalized* RR six-form. -/
def berry {k N:ℕ} (v:Data k N) (r:ℝ):ℝ:=2*Real.pi*magnetic v/(2*Real.pi)^5*fiberIntegral r
theorem moduli_curvature {k N:ℕ} [NeZero k] (v:Data k N) {r:ℝ} (hr:r∈Ioo (0:ℝ) 1):
    berry v r=(N:ℝ):=by
  have h:=D2_flux v;rw [fluxPeriod,ToricVolume.volume_three] at h
  rw [berry,fiber_value hr];convert h using 1;ring
def chern {k N:ℕ} (v:Data k N):ℝ:=(∫r in Ioo (0:ℝ) 1,∫_a:ℝ in Ioo 0 (2*Real.pi),berry v r)/(2*Real.pi)
theorem chern_number {k N:ℕ} [NeZero k] (v:Data k N):chern v=N:=by
  have e (r:ℝ) (hr:r∈Ioo (0:ℝ) 1): (∫_a:ℝ in Ioo 0 (2*Real.pi),berry v r)=2*Real.pi*N:=by rw [moduli_curvature v hr,ToricVolume.flat _ (by positivity)]
  rw [chern,setIntegral_congr_fun measurableSet_Ioo e,ToricVolume.flat _ (by norm_num)];field_simp [Real.pi_ne_zero]
end AdS4CFT3.DibaryonBerryFlux
#print axioms AdS4CFT3.DibaryonBerryFlux.swept_lift
#print axioms AdS4CFT3.DibaryonBerryFlux.moments_deriv
#print axioms AdS4CFT3.DibaryonBerryFlux.chern_number
