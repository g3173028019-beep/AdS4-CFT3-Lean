import AdS4CFT3.SphereBallKernel

/-! Stereographic round measure and angular Witten projection at finite depth. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- A zonal function integrated with the normalized round S³ density, in
stereographic coordinates. The Jacobian is part of the theorem. -/
theorem stereographic_zonal_integral (f:ℝ→ℝ):
    (4/π^2)*(∫y:E3,f (poleArg ‖y‖)/(1+‖y‖^2)^3)=2/π*∫t in 0..π,sin t^2*f (cos t):=by
  let R:=fun r:ℝ=>r^2*(f (poleArg r)/(1+r^2)^3)
  have H:=integral_fun_norm_addHaar (volume:Measure E3) (fun r:ℝ=>f (poleArg r)/(1+r^2)^3)
  have HB:(volume:Measure E3).real (Metric.ball 0 1)=π*4/3:=by
    rw[Measure.real,EuclideanSpace.volume_ball_fin_three];simp[ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)]
  simp only[show Module.finrank ℝ E3 = 3 by simp[E3],HB,show 3-1=2 by decide,nsmul_eq_mul,smul_eq_mul] at H
  have I:tan '' Ioo (0:ℝ) (π/2)=Ioi 0:=by
    ext r;constructor
    · rintro ⟨x,hx,rfl⟩;exact tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    · intro hr;exact ⟨arctan r,⟨arctan_pos.mpr hr,arctan_lt_pi_div_two _⟩,tan_arctan _⟩
  have T:InjOn tan (Ioo (0:ℝ) (π/2)):=by
    intro a ha b hb e;have E:=congrArg arctan e
    simpa only[arctan_tan (show -(π/2)<a by linarith[ha.1,pi_pos]) ha.2,arctan_tan (show -(π/2)<b by linarith[hb.1,pi_pos]) hb.2] using E
  have M:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo 0 (π/2)) (f:=tan) measurableSet_Ioo (fun x hx=>(hasDerivAt_tan (cos_pos_of_mem_Ioo (show x∈Ioo (-(π/2)) (π/2) from ⟨by linarith[hx.1,pi_pos],hx.2⟩)).ne').hasDerivWithinAt) T R
  rw[I] at M
  have V:(∫r in Ioi (0:ℝ),R r)= (1/4)*∫x in 0..π/2,sin (2*x)^2*f (cos (2*x)):=by
    rw[M,intervalIntegral.integral_of_le pi_div_two_pos.le,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo;intro x hx
    have C:=cos_pos_of_mem_Ioo (show x∈Ioo (-(π/2)) (π/2) from ⟨by linarith[hx.1,pi_pos],hx.2⟩)
    have E:0<1+tan x^2:=by positivity
    have W:poleArg (tan x)=cos (2*x):=by
      rw[poleArg,cos_two_mul_eq_one_sub,←tan_sq_div_one_add_tan_sq C.ne'];field_simp[E.ne'];ring
    dsimp only[R];rw[smul_eq_mul,abs_of_pos (by positivity : 0<1/cos x^2),W,sin_two_mul]
    have A:1+tan x^2=(cos x^2)⁻¹:=by apply inv_injective;simpa only[inv_inv] using inv_one_add_tan_sq C.ne'
    rw[A,tan_eq_sin_div_cos];field_simp[C.ne'] <;> ring
  have U:=intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=π/2) (fun t=>sin t^2*f (cos t)) (2:ℝ)
  simp only[mul_zero,show (2:ℝ)*(π/2)=π by ring,smul_eq_mul] at U
  rw[H];change 4/π^2*(3*(π*4/3*(∫r in Ioi (0:ℝ),R r)))=_
  rw[V,←U];field_simp[pi_ne_zero];ring

def angularLinear (l:ℕ)(g:ℝ→ℝ):ℝ:=2/(π*((l:ℝ)+1))*∫t in 0..π,sin (((l:ℝ)+1)*t)*(sin t*g t)
def angularMode (d:ℝ)(l:ℕ)(r:ℝ):ℝ:=angularLinear l (fun θ=>ballPoint d r (cos θ))

theorem ballHarmonic_projection (d:ℝ)(l:ℕ){z:ℝ}(hz:0<z):
    z^d*ballHarmonic d l z=angularMode d l (radius z):=by
  have E:=stereographic_zonal_integral (fun t=>ballPoint d (radius z) t*zonal l t)
  rw[ballHarmonic_geometric d l hz,E,angularMode,angularLinear]
  have M:(∫x in 0..π,sin x^2*(ballPoint d (radius z) (cos x)*zonal l (cos x)))=
      (1/((l:ℝ)+1))*∫x in 0..π,sin (((l:ℝ)+1)*x)*(sin x*ballPoint d (radius z) (cos x)):=by
    rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x _
    have U:=Polynomial.Chebyshev.U_real_cos x (l:ℤ);push_cast at U;dsimp only;unfold zonal;rw[←U];ring
  rw[M];field_simp[pi_ne_zero,show (l:ℝ)+1≠0 by positivity] <;> ring

#print axioms ballHarmonic_projection
end
end AdS4CFT3.Scalar.SphereFlow
