import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearReality
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentReality
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundPair
/-!
# Separation of the four actual hot RN hydrodynamic poles
The two true purely damped rates have different thermodynamic
coefficients Dη and D_inc, separated by (2+a)/c₀. The two
actual acoustic frequencies have opposite nonzero imaginary
parts at small physical momentum, with real damping. This
proves the four distinct hydrodynamic poles without claiming
that no other gapped poles can occur.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro

lemma incoherent_shear_diffusion_gap {a:ℝ} (ha:0≤a):
    incoherentD a-shearD a=(2+a)/c0 a:=by
  rw [incoherentD_value ha]
  unfold shearD
  ring

lemma incoherent_shear_diffusion_strict {a:ℝ} (ha:0≤a):shearD a < incoherentD a:=by
  have C:0<c0 a:=by unfold c0;linarith
  have H:0<(2+a)/c0 a:=div_pos (by linarith) C
  rw [←incoherent_shear_diffusion_gap ha] at H
  linarith

lemma diffusion_disk_centers_disjoint {a r q:ℝ} (ha:0≤a)
    (H:r+q < incoherentD a-shearD a) {x y:ℂ}
    (X:x∈ball (shearQNMCenter a) r) (Y:y∈ball (incoherentQNMCenter a) q):x≠y:=by
  intro E;subst y
  have X0:‖x-shearQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using X
  have Y0:‖x-incoherentQNMCenter a‖<q:=by simpa only [mem_ball,dist_eq_norm] using Y
  have C:‖shearQNMCenter a-incoherentQNMCenter a‖=incoherentD a-shearD a:=by
    unfold shearQNMCenter incoherentQNMCenter
    rw [show -(shearD a:ℂ)- -(incoherentD a:ℂ)=((incoherentD a-shearD a:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (incoherent_shear_diffusion_strict ha))]
  have T:=norm_sub_le (shearQNMCenter a-x) (incoherentQNMCenter a-x)
  rw [show shearQNMCenter a-x-(incoherentQNMCenter a-x)=
    shearQNMCenter a-incoherentQNMCenter a by ring,C,norm_sub_rev (shearQNMCenter a) x,
    norm_sub_rev (incoherentQNMCenter a) x] at T
  linarith

lemma sound_ell_plus_im:0<soundEllPlus.im:=by
  have R:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  unfold soundEllPlus
  rw [show I/((Real.sqrt 2:ℝ):ℂ)=I*((Real.sqrt 2)⁻¹:ℝ) by rw [div_eq_mul_inv,ofReal_inv]]
  simpa [mul_im] using inv_pos.mpr R

lemma sound_ell_minus_im:soundEllMinus.im<0:=by
  simp [soundEllMinus,sound_ell_plus_im]

theorem actual_sound_disk_im_signs {a r:ℝ} (r0:0<r):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀d∈ball (soundQNMCenter a) r,
      0<(soundContinuedFrequency ε soundEllPlus d).im∧
      (soundContinuedFrequency ε soundEllMinus d).im<0:=by
  have E:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have Z:0<soundEllPlus.im/r:=div_pos sound_ell_plus_im r0
  filter_upwards [self_mem_nhdsWithin,E.eventually (Iio_mem_nhds Z)] with ε EP EL
  intro d D
  have R:‖d-soundQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using D
  have I:|d.im|≤‖d-soundQNMCenter a‖:=by
    simpa only [sub_im,soundQNMCenter,neg_im,ofReal_im,neg_zero,sub_zero] using
      Complex.abs_im_le_norm (d-soundQNMCenter a)
  have T:ε*r<soundEllPlus.im:=(lt_div_iff₀ r0).mp EL
  have ε0:0<ε:=EP
  have U:ε*|d.im|<soundEllPlus.im:=(mul_lt_mul_of_pos_left (I.trans_lt R) ε0).trans T
  have P:-(soundEllPlus.im)<d.im*ε:=by nlinarith [abs_nonneg d.im,neg_abs_le d.im]
  have N:d.im*ε<soundEllPlus.im:=by nlinarith [le_abs_self d.im]
  unfold soundContinuedFrequency
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,add_im,mul_zero,
    zero_add,soundEllMinus,neg_im]
  exact ⟨mul_pos ε0 (by linarith),mul_neg_of_pos_of_neg ε0 (by linarith)⟩

/-- Joint four distinct actual poles for the same physical
K=ε². The radii are any strictly separated positive
diffusion disks and positive acoustic attenuation disk. -/
theorem actual_hot_four_distinct_hydro_poles {a r q w:ℝ} (ha:0<a) (hot:a<3)
    (r0:0<r) (q0:0<q) (w0:0<w) (rh:r<shearD a) (qh:q < incoherentD a)
    (wh:w<soundAttenuation a) (H:r+q < incoherentD a-shearD a):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃x∈ball (shearQNMCenter a) r,∃y∈ball (incoherentQNMCenter a) q,
      ∃dp∈ball (soundQNMCenter a) w,∃dm∈ball (soundQNMCenter a) w,
      let K:=ε^2
      let sS:=x*(K:ℂ)
      let sI:=y*(K:ℂ)
      let sP:=soundContinuedFrequency ε soundEllPlus dp
      let sM:=soundContinuedFrequency ε soundEllMinus dm
      x.im=0∧y.im=0∧0<sP.im∧sM.im<0∧
      sS≠sI∧sS≠sP∧sS≠sM∧sI≠sP∧sI≠sM∧sP≠sM∧
      sS.re<0∧sI.re<0∧sP.re<0∧sM.re<0∧
      meromorphicOrderAt (shearContinuedGreen a K ha.le hot) sS=(-1)∧
      meromorphicOrderAt (incoherentContinuedPolar a K ha.le hot) sI=(-1)∧
      meromorphicOrderAt (soundContinuedPolar a K ha.le hot) sP=(-1)∧
      meromorphicOrderAt (soundContinuedPolar a K ha.le hot) sM=(-1):=by
  have Kt:Tendsto (fun ε:ℝ=>ε^2) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have H:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
      simpa only [zero_pow (by norm_num:2≠0)] using H.pow 2
    · filter_upwards [self_mem_nhdsWithin] with ε E
      exact sq_pos_of_pos (show 0<ε from E)
  have S:=Kt.eventually (actual_hot_shear_QNM_real_ratio ha.le hot r0 rh)
  have I:=Kt.eventually (actual_incoherent_QNM_real_ratio ha hot q0 qh)
  filter_upwards [S,I,actual_hot_sound_two_poles ha hot w0 wh,actual_sound_disk_im_signs (a:=a) w0,
    self_mem_nhdsWithin] with ε ES EI A N EP
  obtain ⟨x,X,XI,XS,_,XO⟩:=ES
  obtain ⟨y,Y,YI,YS,_,YO⟩:=EI
  obtain ⟨dp,DP,dm,DM,Pneq,Pneg,Mneg,PO,MO,_,_⟩:=A
  have K0:0<ε^2:=sq_pos_of_pos (show 0<ε from EP)
  have SX: (x*((ε^2:ℝ):ℂ)).im=0:=by simp only [mul_im,ofReal_im,ofReal_re,XI,mul_zero,zero_mul,zero_add]
  have SY: (y*((ε^2:ℝ):ℂ)).im=0:=by simp only [mul_im,ofReal_im,ofReal_re,YI,mul_zero,zero_mul,zero_add]
  have PN:0<(soundContinuedFrequency ε soundEllPlus dp).im:=(N dp DP).1
  have MN:(soundContinuedFrequency ε soundEllMinus dm).im<0:=(N dm DM).2
  refine ⟨x,X,y,Y,dp,DP,dm,DM,XI,YI,PN,MN,?_,?_,?_,?_,?_,Pneq,XS,YS,Pneg,Mneg,XO,YO,PO,MO⟩
  · intro E
    exact diffusion_disk_centers_disjoint ha.le H X Y
      (mul_right_cancel₀ (ofReal_ne_zero.mpr K0.ne') E)
  · intro E
    have T:=congrArg Complex.im E
    linarith
  · intro E
    have T:=congrArg Complex.im E
    linarith
  · intro E
    have T:=congrArg Complex.im E
    linarith
  · intro E
    have T:=congrArg Complex.im E
    linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
