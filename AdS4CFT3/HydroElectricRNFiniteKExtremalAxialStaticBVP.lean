import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticOuter
/-!
# Actual zero-frequency nonzero-momentum extremal axial BVP

At K>0 the static axial boundary data pick the genuine
decaying AdS₂ branch. Its ordinary derivative is not
required at the horizon; only the field and canonical
momentum decay. Strict S-deformed energy excludes any
other solution with the prescribed Dirichlet source.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

structure AxialStaticRegular (K c:ℝ) (Y D P:ℝ→ℂ):Prop where
  wave:Wave 3 K c 0 Y D P
  fieldC:ContinuousOn Y (Ico 0 1)
  slopeC:ContinuousOn D (Ico 0 1)
  uvP:Tendsto P (𝓝[>](0:ℝ)) (𝓝 (P 0))
  irY:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0)
  irP:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0)

lemma axial_static_uv_cont {Z:ℝ→ℂ} (C:ContinuousOn Z (Ico 0 1)):
    Tendsto Z (𝓝[>](0:ℝ)) (𝓝 (Z 0)):=
  (C 0 (by norm_num)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self)))

lemma axial_static_UV_derivative {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    HasDerivWithinAt Y (D 0) (Ici 0) 0:=by
  have T:Tendsto (deriv Y) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
    apply (axial_static_uv_cont A.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (A.wave.field u U).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun u U=>(A.wave.field u U).differentiableAt.differentiableWithinAt)
    ((A.fieldC 0 (by norm_num)).mono Ioo_subset_Ico_self)
    (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) T

lemma axial_static_uvP_eq {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    P 0=D 0:=by
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have T:=F.mul (axial_static_uv_cont A.slopeC)
  simp only [one_mul] at T
  apply tendsto_nhds_unique A.uvP
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  exact (A.wave.momentum u U).symm

lemma axial_static_uv_flux {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:AxialStaticRegular K c Y D P) (src:Y 0=0):
    Tendsto (zeroFlux 3 Y P) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have Y0:=axial_static_uv_cont A.fieldC
  rw [src] at Y0
  have D0:=axial_static_UV_derivative A
  have Q:Tendsto (fun u=>Y u/(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
    have T:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp
      (D0.mono Ioi_subset_Ici_self)
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    simp [slope,src,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have P0:=A.uvP
  rw [axial_static_uvP_eq A] at P0
  have H:=P0.sub (F.mul Q)
  simp only [one_mul,sub_self] at H
  have T:Tendsto (fun u=>dot (Y u) (P u-(f 3 u:ℂ)*(Y u/(u:ℂ)))) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa [dot] using dot_limit Y0 H
  apply T.congr'
  filter_upwards [] with u
  unfold zeroFlux d
  congr 1
  push_cast
  ring

lemma axial_static_ir_flux {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    Tendsto (zeroFlux 3 Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have d0:Tendsto (fun u:ℝ=>(d 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have p:HasDerivAt (d 3) (dd 3 1) 1:=dD (by norm_num)
    have e:(d 3 1:ℂ)=0:=by norm_num [d,f]
    simpa only [e] using p.ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[<](1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have H:=A.irP.sub (d0.mul A.irY)
  simp only [zero_mul,sub_zero] at H
  unfold zeroFlux
  simpa [dot] using dot_limit A.irY H

lemma AxialStaticRegular.sub {K c:ℝ} {Y D P X E Q:ℝ→ℂ}
    (A:AxialStaticRegular K c Y D P) (B:AxialStaticRegular K c X E Q):
    AxialStaticRegular K c (fun u=>Y u-X u) (fun u=>D u-E u) (fun u=>P u-Q u):=by
  refine ⟨?_,A.fieldC.sub B.fieldC,A.slopeC.sub B.slopeC,A.uvP.sub B.uvP,?_,?_⟩
  · constructor
    · intro u U;exact (A.wave.field u U).fun_sub (B.wave.field u U)
    · intro u U;rw [A.wave.momentum u U,B.wave.momentum u U];ring
    · intro u U;apply ((A.wave.equation u U).fun_sub (B.wave.equation u U)).congr_deriv;ring
  · simpa only [sub_zero] using A.irY.sub B.irY
  · simpa only [sub_zero] using A.irP.sub B.irP

theorem axial_static_unique {K c:ℝ} {Y D P X E Q:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:AxialStaticRegular K c Y D P)
    (B:AxialStaticRegular K c X E Q) (src:Y 0=X 0):
    EqOn Y X (Ico 0 1)∧EqOn D E (Ico 0 1)∧EqOn P Q (Ico 0 1):=by
  let L:=A.sub B
  have zero:=no_extreme_static_dirichlet K0 rt L.wave
    (axial_static_uv_flux L (by change Y 0-X 0=0;exact sub_eq_zero.mpr src)) (axial_static_ir_flux L)
  have fd:∀u∈Ioo (0:ℝ) 1,D u=E u:=by
    intro u U
    apply sub_eq_zero.mp
    have hz:HasDerivAt (fun v=>Y v-X v) 0 u:=by
      apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
      exact zero v V
    exact (L.wave.field u U).unique hz
  have d0:D 0=E 0:=tendsto_nhds_unique (axial_static_uv_cont A.slopeC)
    ((axial_static_uv_cont B.slopeC).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
      exact (fd u U).symm))
  refine ⟨?_,?_,?_⟩
  · intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u;exact src
    · exact sub_eq_zero.mp (zero u ⟨h,U.2⟩)
  · intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u;exact d0
    · exact fd u ⟨h,U.2⟩
  · intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u;rw [axial_static_uvP_eq A,axial_static_uvP_eq B,d0]
    · rw [A.wave.momentum u ⟨h,U.2⟩,B.wave.momentum u ⟨h,U.2⟩,fd u ⟨h,U.2⟩]

theorem actual_axial_static_outer {K c l:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (h:0<l) (mass:V 3 K c 1=6*l*(l+1)) (R:ℂ):
    ∃Y D P:ℝ→ℂ,∃C:ℂ,AxialStaticRegular K c Y D P ∧ Y 0=R∧
      HasDerivWithinAt Y (D 0) (Ici 0) 0∧
      Tendsto (fun u=>Y u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 C)∧
      (C=0↔R=0)∧
      (∀X E Q:ℝ→ℂ,AxialStaticRegular K c X E Q→X 0=R→EqOn X Y (Ico 0 1)):=by
  let g:=R/(uY (c:=c) h.le 0)
  let Y:=fun u=>g*uY (c:=c) h.le u
  let D:=fun u=>g*uD (c:=c) h.le u
  let P:=fun u=>g*uP (c:=c) h.le u
  have A:=actual_outer_wave h.le mass
  obtain ⟨_,J,L,M⟩:=Polar.Extremal.static_outer_data (c:=c) h mass
  have U:AxialStaticRegular K c Y D P:=by
    refine ⟨?_,((uY_continuous h.le).mono Ico_subset_Icc_self).const_mul g,
      (uD_continuous h.le).const_mul g,J.const_mul g,?_,?_⟩
    · constructor
      · intro u U;exact (A.field u U).const_mul _
      · intro u U;unfold P D;rw [A.momentum u U];ring
      · intro u U;apply ((A.equation u U).const_mul g).congr_deriv;unfold Y;ring
    · simpa only [mul_zero] using L.const_mul g
    · simpa only [mul_zero] using M.const_mul g
  have n:=outer_source_nonzero h K0 rt mass
  have src:Y 0=R:=by dsimp [Y,g];field_simp [n]
  refine ⟨Y,D,P,g,U,src,axial_static_UV_derivative U,?_,?_,?_⟩
  · have T:= (Polar.Extremal.static_outer_Y_power (c:=c) h).const_mul g
    simp only [mul_one] at T
    apply T.congr'
    filter_upwards [] with u
    unfold Y;ring
  · exact div_eq_zero_iff.trans (or_iff_left n)
  · intro X E Q A H
    exact (axial_static_unique K0 rt A U (H.trans src.symm)).1

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
