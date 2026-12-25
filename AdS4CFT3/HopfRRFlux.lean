import AdS4CFT3.HopfProjectiveLine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The quantized RR two-flux, obtained from the actual geometric
Hopf-circle connection on both gauges of the embedded CP¹. The U(1)
curvature uses complex orientation (positive dθ∧dφ). Identification
with the type-IIA RR field is the usual Kaluza--Klein reduction rule. -/
noncomputable section
namespace AdS4CFT3.HopfRRFlux
open Gravity LensCover HopfReduction HopfMetric HopfProjectiveLine Complex
open scoped ComplexConjugate Interval
def thetaV (θ φ:ℝ):Transverse:=pair (-s θ/2) (c θ/2*expz φ)
def phiV (θ φ:ℝ):Transverse:=pair 0 (s θ*(I*expz φ))
theorem cos_der (θ:ℝ):HasDerivAt c (-s θ/2) θ:=by
  have h:=(((hasDerivAt_id θ).div_const 2).cos).ofReal_comp
  convert h using 1
  · rfl
  · dsimp [c,s,id];push_cast;ring
theorem sin_der (θ:ℝ):HasDerivAt s (c θ/2) θ:=by
  have h:=(((hasDerivAt_id θ).div_const 2).sin).ofReal_comp
  convert h using 1
  · rfl
  · dsimp [c,s,id];push_cast;ring
theorem pair_der {a b:ℝ→ℂ} {A B:ℂ} {x:ℝ} (ha:HasDerivAt a A x) (hb:HasDerivAt b B x):
    HasDerivAt (fun u=>pair (a u) (b u)) (pair A B) x:=(ha.smul_const (E 0)).add (hb.smul_const (E 1))
theorem north_theta (θ φ:ℝ):HasDerivAt (fun t=>northV t φ) (thetaV θ φ) θ:=pair_der (cos_der θ) ((sin_der θ).mul_const _)
theorem north_phi (θ φ:ℝ):HasDerivAt (fun t=>northV θ t) (phiV θ φ) φ:=pair_der (hasDerivAt_const _ _) ((expz_deriv φ).const_mul _)
theorem north_Aθ (θ φ:ℝ):connection (northV θ φ) (thetaV θ φ)=0:=by
  have h:inner ℂ (northV θ φ) (thetaV θ φ)=0:=by
    rw [northV,thetaV,pair_inner,map_mul];simp only [c,s,Complex.conj_ofReal]
    linear_combination ((Real.sin (θ/2):ℂ)*Real.cos (θ/2)/2)*(phase_unit φ)
  simp [connection,h]
theorem north_Aφ (θ φ:ℝ):connection (northV θ φ) (phiV θ φ)=Real.sin (θ/2)^2:=by
  have h:inner ℂ (northV θ φ) (phiV θ φ)=(s θ)^2*I:=by
    rw [northV,phiV,pair_inner,map_mul];simp only [mul_zero,zero_add,s,Complex.conj_ofReal]
    linear_combination (Real.sin (θ/2):ℂ)^2*I*(phase_unit φ)
  rw [connection,h,Complex.mul_I_im];change (((Real.sin (θ/2):ℝ):ℂ)^2).re=_;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem gauge (u:SevenSphere) (v:Transverse) (g:Circle) (a:ℝ):
    connection ((g:ℂ) • u.val) ((g:ℂ) • (v+((a:ℂ)*I) • u.val))=connection u.val v+a:=by
  have G:conj (g:ℂ)*(g:ℂ)=1:=by rw [Complex.conj_mul',Circle.norm_coe];norm_num
  have hh:inner ℂ ((g:ℂ) • u.val) ((g:ℂ) • (v+((a:ℂ)*I) • u.val))=inner ℂ u.val v+(a:ℂ)*I:=by
    rw [inner_smul_left,inner_smul_right,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_one]
    change conj (g:ℂ)*((g:ℂ)*(inner ℂ u.val v+(a:ℂ)*I*(1:ℂ)^2))=_
    rw [←mul_assoc,G];ring
  unfold connection;rw [hh,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
theorem south_val (θ φ:ℝ):(south θ φ).val=expz (-φ) • northV θ φ:=rfl
theorem south_theta (θ φ:ℝ):HasDerivAt (fun v=>(south v φ).val) (expz (-φ) • thetaV θ φ) θ:=by
  simp only [south_val];exact (north_theta θ φ).const_smul (expz (-φ))
theorem south_phi (θ φ:ℝ):HasDerivAt (fun v=>(south θ v).val)
    (expz (-φ) • (phiV θ φ+((-1:ℂ)*I) • northV θ φ)) φ:=by
  have H:HasDerivAt (fun t=>expz (-t)) (-I*expz (-φ)) φ:=by
    convert (expz_deriv (-φ)).scomp φ (hasDerivAt_neg φ) using 1
    · rfl
    · change -I*expz (-φ)=(-1:ℝ) • (I*expz (-φ));rw [Complex.real_smul];push_cast;ring
  have h:=H.smul (north_phi θ φ)
  convert h using 1
  · rfl
  · simp [smul_add,smul_smul];module
theorem south_Aθ (θ φ:ℝ):connection (south θ φ).val (expz (-φ) • thetaV θ φ)=0:=by
  have h:=gauge (north θ φ) (thetaV θ φ) (Circle.exp (-φ)) 0
  rw [south_val]
  simp only [Complex.ofReal_zero,zero_mul,zero_smul,add_zero] at h
  exact h.trans (north_Aθ θ φ)
theorem south_Aφ (θ φ:ℝ):connection (south θ φ).val (expz (-φ) • (phiV θ φ+((-1:ℂ)*I) • northV θ φ))=Real.sin (θ/2)^2-1:=by
  have h:=gauge (north θ φ) (phiV θ φ) (Circle.exp (-φ)) (-1)
  change _=connection (northV θ φ) (phiV θ φ)+(-1) at h;rw [north_Aφ] at h;exact h

def Aθ (k:ℕ) (northGauge:Bool) (θ φ:ℝ):ℝ:=(k:ℝ)*(if northGauge then connection (northV θ φ) (thetaV θ φ)
  else connection (south θ φ).val (expz (-φ) • thetaV θ φ))
def Aφ (k:ℕ) (northGauge:Bool) (θ φ:ℝ):ℝ:=(k:ℝ)*(if northGauge then connection (northV θ φ) (phiV θ φ)
  else connection (south θ φ).val (expz (-φ) • (phiV θ φ+((-1:ℂ)*I) • northV θ φ)))
theorem azimuth_transition (k:ℕ) (θ φ:ℝ):Aφ k true θ φ-Aφ k false θ φ=k:=by simp only [Aφ,if_true,if_false,Bool.false_eq_true,north_Aφ,south_Aφ];ring
def field (k:ℕ) (g:Bool) (θ φ:ℝ):ℝ:=deriv (fun y=>Aφ k g y φ) θ-deriv (fun y=>Aθ k g θ y) φ
theorem curvature (k:ℕ) (g:Bool) (θ φ:ℝ):field k g θ φ=(k:ℝ)/2*Real.sin θ:=by
  have d:HasDerivAt (fun y:ℝ=>Real.sin (y/2)^2) (Real.sin θ/2) θ:=by
    convert (((hasDerivAt_id θ).div_const 2).sin.pow 2) using 1
    · rfl
    · have S:Real.sin θ=2*Real.sin (θ/2)*Real.cos (θ/2):=by rw [←Real.sin_two_mul];congr 1;ring
      rw [S];dsimp only [id_eq];norm_num <;> ring
  cases g
  · simp only [field,Aθ,Aφ,Bool.false_eq_true,if_false,south_Aθ,south_Aφ,mul_zero,deriv_const,sub_zero]
    rw [((d.sub_const 1).const_mul (k:ℝ)).deriv];ring
  · simp only [field,Aθ,Aφ,if_true,north_Aθ,north_Aφ,mul_zero,deriv_const,sub_zero]
    rw [(d.const_mul (k:ℝ)).deriv];ring
theorem integral (k:ℕ) (g:Bool):
    (∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,field k g θ φ)=2*Real.pi*k:=by
  simp_rw [curvature];simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,_root_.integral_sin,Real.cos_zero,Real.cos_pi];ring
theorem RR_two_period (k:ℕ) (g:Bool):
    (∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,field k g θ φ)/(2*Real.pi)=k:=by
  rw [integral];field_simp [Real.pi_ne_zero]
end AdS4CFT3.HopfRRFlux
#print axioms AdS4CFT3.HopfRRFlux.north_phi
#print axioms AdS4CFT3.HopfRRFlux.south_phi
#print axioms AdS4CFT3.HopfRRFlux.RR_two_period
