import AdS4CFT3.HopfRRFlux
/-! Induced Fubini--Study metric and once-covered area of the coordinate
projective line. The area is derived from the sphere metric rather
than inferred from a cohomology normalization. -/
noncomputable section
namespace AdS4CFT3.HopfLineArea
open Gravity HopfReduction HopfMetric HopfProjectiveLine HopfRRFlux Complex
open scoped ComplexConjugate Interval
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
theorem polar_injective {θ η φ ψ:ℝ} (ht:θ∈Set.Ioo 0 Real.pi) (he:η∈Set.Ioo 0 Real.pi)
    (h:base (north θ φ)=base (north η ψ)):θ=η ∧ Circle.exp φ=Circle.exp ψ:=by
  obtain ⟨g,H⟩:=(fiber _ _).1 h
  have h0:((g:ℂ)*c η)=c θ:=by have a:=congrArg (fun x:SevenSphere=>x.val 0) H;change (g:ℂ)*pair _ _ 0=pair _ _ 0 at a;simpa only [pair_0] using a
  have h1:((g:ℂ)*(s η*expz ψ))=s θ*expz φ:=by have a:=congrArg (fun x:SevenSphere=>x.val 1) H;change (g:ℂ)*pair _ _ 1=pair _ _ 1 at a;simpa only [pair_1] using a
  have p:=Real.pi_pos
  have ct:0<Real.cos (θ/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ce:0<Real.cos (η/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [he.1],by linarith [he.2]⟩
  have eq:=congrArg norm h0
  simp only [norm_mul,Circle.norm_coe,one_mul,c,Complex.norm_real,Real.norm_of_nonneg ct.le,Real.norm_of_nonneg ce.le] at eq
  have angle:θ/2=η/2:=Real.strictAntiOn_cos.injOn ⟨by linarith [ht.1],by linarith [ht.2]⟩ ⟨by linarith [he.1],by linarith [he.2]⟩ eq.symm
  have same:θ=η:=by linarith
  subst η
  have gc:(g:ℂ)=1:=mul_right_cancel₀ (show c θ≠0 by exact Complex.ofReal_ne_zero.mpr ct.ne') (h0.trans (one_mul _).symm)
  rw [gc,one_mul] at h1
  refine ⟨rfl,Circle.ext ((mul_left_cancel₀ (a:=s θ) ?_ h1).symm)⟩
  change (Real.sin (θ/2):ℂ)≠0;exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'

theorem nθ (θ φ:ℝ):inner ℂ (northV θ φ) (thetaV θ φ)=0:=by
  rw [northV,thetaV,pair_inner,map_mul];simp only [c,s,Complex.conj_ofReal]
  linear_combination ((Real.sin (θ/2):ℂ)*Real.cos (θ/2)/2)*(phase_unit φ)
theorem nφ (θ φ:ℝ):inner ℂ (northV θ φ) (phiV θ φ)=s θ^2*I:=by
  rw [northV,phiV,pair_inner,map_mul];simp only [mul_zero,zero_add,s,Complex.conj_ofReal]
  linear_combination (Real.sin (θ/2):ℂ)^2*I*(phase_unit φ)
theorem θ_self (θ φ:ℝ):inner ℂ (thetaV θ φ) (thetaV θ φ)=1/4:=by
  rw [thetaV,pair_inner,map_mul,map_div₀,map_div₀,map_neg];simp only [c,s,Complex.conj_ofReal,map_ofNat]
  have T:=trig θ;unfold c s at T
  linear_combination (Real.cos (θ/2):ℂ)^2/4*(phase_unit φ)+T/4
theorem φ_self (θ φ:ℝ):inner ℂ (phiV θ φ) (phiV θ φ)=s θ^2:=by
  rw [phiV,pair_inner,map_mul,map_mul];simp only [mul_zero,zero_add,s,Complex.conj_ofReal,Complex.conj_I];
  linear_combination (Real.sin (θ/2):ℂ)^2*(phase_unit φ)-(Real.sin (θ/2):ℂ)^2*(conj (expz φ)*expz φ)*(Complex.I_sq)
theorem cross0 (θ φ:ℝ):inner ℂ (thetaV θ φ) (phiV θ φ)=c θ*s θ/2*I:=by
  rw [thetaV,phiV,pair_inner,map_mul,map_div₀];simp only [mul_zero,zero_add,c,s,map_div₀,Complex.conj_ofReal,map_ofNat]
  linear_combination ((Real.cos (θ/2):ℂ)*Real.sin (θ/2)/2*I)*(phase_unit φ)
private theorem norm_from (v:Transverse) {a:ℝ} (h:inner ℂ v v=(a:ℂ)):‖v‖^2=a:=by
  rw [inner_self_eq_norm_sq_to_K] at h;apply Complex.ofReal_injective
  rw [Complex.ofReal_pow];exact h
theorem gθθ (θ φ:ℝ):fs (northV θ φ) (thetaV θ φ)=1/4:=by
  rw [fs,north_norm,nθ,norm_zero,norm_from _ (a:=1/4) (by rw [θ_self];norm_num)];norm_num
theorem gφφ (θ φ:ℝ):fs (northV θ φ) (phiV θ φ)=Real.sin θ^2/4:=by
  have h:‖phiV θ φ‖^2=Real.sin (θ/2)^2:=norm_from _ (by rw [φ_self,s,Complex.ofReal_pow])
  have D:Real.sin θ=2*Real.sin (θ/2)*Real.cos (θ/2):=by rw [←Real.sin_two_mul];congr 1;ring
  rw [fs,north_norm,nφ,h,s,norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs,D]
  linear_combination -(Real.sin (θ/2)^2)*(Real.cos_sq_add_sin_sq (θ/2))
theorem gθφ (θ φ:ℝ):(inner ℂ (hor (northV θ φ) (thetaV θ φ)) (hor (northV θ φ) (phiV θ φ))).re=0:=by
  have hh:inner ℂ (thetaV θ φ) (northV θ φ)=0:=by rw [←inner_conj_symm,nθ,map_zero]
  simp only [hor,coeff,nθ,zero_div,zero_smul,sub_zero,inner_sub_right,inner_smul_right,hh,mul_zero,sub_zero,cross0]
  have eq:c θ*s θ/2=((Real.cos (θ/2)*Real.sin (θ/2)/2:ℝ):ℂ):=by rw [Complex.ofReal_div,Complex.ofReal_mul];norm_num [c,s]
  rw [eq,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
def areaElement (θ φ:ℝ):ℝ:=Real.sqrt (fs (northV θ φ) (thetaV θ φ)*fs (northV θ φ) (phiV θ φ)-
  (inner ℂ (hor (northV θ φ) (thetaV θ φ)) (hor (northV θ φ) (phiV θ φ))).re^2)
theorem jacobian {θ:ℝ} (h:θ∈Set.Icc 0 Real.pi) (φ:ℝ):areaElement θ φ=Real.sin θ/4:=by
  rw [areaElement,gθθ,gφφ,gθφ,show 1/4*(Real.sin θ^2/4)-(0:ℝ)^2=(Real.sin θ/4)^2 by ring,Real.sqrt_sq (by linarith [Real.sin_nonneg_of_mem_Icc h])]
theorem geometric_area:(∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,areaElement θ φ)=Real.pi:=by
  have H:(∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,areaElement θ φ)=
      ∫θ in (0:ℝ)..Real.pi,(2*Real.pi/4)*Real.sin θ:=by
    apply intervalIntegral.integral_congr;intro θ h
    have Hθ:θ∈Set.Icc 0 Real.pi:=by rwa [Set.uIcc_of_le Real.pi_pos.le] at h
    simp_rw [jacobian Hθ];rw [intervalIntegral.integral_const];simp;ring
  rw [H,intervalIntegral.integral_const_mul,_root_.integral_sin,Real.cos_zero,Real.cos_pi];ring
theorem calibrated_flux (k:ℕ) (g:Bool) {θ:ℝ} (h:θ∈Set.Icc 0 Real.pi) (φ:ℝ):field k g θ φ=2*k*areaElement θ φ:=by
  rw [curvature,jacobian h];ring
end AdS4CFT3.HopfLineArea
#print axioms AdS4CFT3.HopfLineArea.polar_injective
#print axioms AdS4CFT3.HopfLineArea.geometric_area
#print axioms AdS4CFT3.HopfLineArea.calibrated_flux
