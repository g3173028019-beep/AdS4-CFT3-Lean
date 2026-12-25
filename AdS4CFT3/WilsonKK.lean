import AdS4CFT3.OneLoopZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
/-! # KK one-loop determinant of the wrapped M2 at k>2
The input to this last determinant step is the published paired AdS₂ spectral
zeta evaluation, not the Wilson prefactor. We prove the actual ultraviolet
mass balance and scaled zeta normalization, then take Euler's convergent
infinite product. No zeta prescription is applied to the convergent remainder.
Reference: Giombi–Tseytlin, arXiv:2303.15207, equations (2.10)–(2.33). -/
noncomputable section
namespace AdS4CFT3.Wilson
open AdS4CFT3.OneLoop Filter Complex
open scoped Topology
def etaMass (x:ℝ):ℝ:=(x-1)*(x-2)
def cpMass (x:ℝ):ℝ:=x*(x+1)
/-- x=kn/2: two AdS bosons, six internal bosons, and 3+3+2 spinors. -/
theorem kk_mass_balance (x:ℝ) :
    2*etaMass x+6*cpMass x-(3*(x+1)^2+3*(x-1)^2+2*x^2)= -2:=by unfold etaMass cpMass;ring
theorem kk_uv_level (x:ℝ):
    2*(etaMass x/2+1/6)+6*(cpMass x/2+1/6)+3*(-(x+1)^2/2+1/12)+
    3*(-(x-1)^2/2+1/12)+2*(-x^2/2+1/12)=1 := by unfold etaMass cpMass;ring
theorem kk_uv_reg : (1:ℂ)+2*riemannZeta 0=0:=by rw [riemannZeta_zero];ring
def scaledZeta (a:ℝ)(s:ℂ):ℂ:=Complex.exp (-(2:ℂ)*s*(Real.log a:ℂ))*riemannZeta (2*s)
theorem scaled_deriv (a:ℝ):deriv (scaledZeta a) 0=(Real.log a:ℂ)+2*deriv riemannZeta 0 := by
  have hex:HasDerivAt (fun s:ℂ=> -(2:ℂ)*s*(Real.log a:ℂ)) (-(2:ℂ)*(Real.log a:ℂ)) 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (-(2:ℂ))).mul_const (Real.log a:ℂ)
  have hd:HasDerivAt (fun s:ℂ=>riemannZeta (2*s)) (deriv riemannZeta 0*2) 0:=by
    have hz:HasDerivAt riemannZeta (deriv riemannZeta 0) (2*(0:ℂ)):=by simpa using (differentiableAt_riemannZeta (show (0:ℂ)≠1 by norm_num)).hasDerivAt
    have h₂:HasDerivAt (fun s:ℂ=>2*s) 2 0:=by simpa using (hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)
    exact hz.comp 0 h₂
  have h:=(hex.cexp.mul hd).deriv
  change deriv (scaledZeta a) 0=_ at h
  rw [h];simp [riemannZeta_zero];ring
def leadingDet (a:ℝ):ℝ:=Real.exp (-(deriv (scaledZeta a) 0).re)
theorem leading_det {a:ℝ}(ha:0<a):leadingDet a=2*Real.pi/a := by
  rw [leadingDet,scaled_deriv]
  calc
    _ = Real.exp (-2*(deriv riemannZeta 0).re)/Real.exp (Real.log a) := by
      rw [←Real.exp_sub];congr 1;simp [Complex.mul_re];ring
    _ = _ := by rw [Real.exp_log ha];change vectorZero/a=_;rw [vectorZero_eq]
/-- Relative factor left after removing the integer-frequency backbone of
the paired n and −n AdS₂ determinants; n is one-based in the paper. -/
def relativeKK (k:ℝ)(j:ℕ):ℝ:=1-(2/k)^2/((j:ℝ)+1)^2
theorem kk_pair (k:ℝ)(hk:0<k)(j:ℕ):
    ((k*((j:ℝ)+1)/2)^2-1)=((k/2)*((j:ℝ)+1))^2*relativeKK k j := by
  unfold relativeKK;field_simp [hk.ne',(by positivity:((j:ℝ)+1)≠0)] <;> ring
def m2LoopCut (k:ℝ)(M:ℕ):ℝ:=(leadingDet (k/2)*∏j∈Finset.range M,relativeKK k j)⁻¹
def loopFactor (k:ℝ):ℝ:=(2*Real.sin (2*Real.pi/k))⁻¹
theorem loop_positive {k:ℝ}(hk:2<k):0<loopFactor k:=by
  have hk0:0<k:=by linarith
  exact inv_pos.mpr (mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hk0).mpr (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hk)]))))
theorem m2_one_loop {k:ℝ}(hk:2<k):Tendsto (m2LoopCut k) atTop (𝓝 (loopFactor k)) := by
  have hk0:0<k:=by linarith
  have hz:2*Real.sin (2*Real.pi/k)≠0:=by
    have h:=loop_positive hk;unfold loopFactor at h;exact (inv_pos.mp h).ne'
  have he:= (Real.tendsto_euler_sin_prod (2/k)).const_mul 2
  have h:Tendsto (fun M=>leadingDet (k/2)*∏j∈Finset.range M,relativeKK k j) atTop (𝓝 (2*Real.sin (2*Real.pi/k))) := by
    convert he using 1
    · funext M;rw [leading_det (by positivity:0<k/2)];unfold relativeKK;ring
    · rw [show Real.pi*(2/k)=2*Real.pi/k by ring]
  exact h.inv₀ hz
#print axioms kk_mass_balance
#print axioms scaled_deriv
#print axioms m2_one_loop
end AdS4CFT3.Wilson
