import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFJets
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialMixedEnergy
/-!
# Strict actual extremal static transverse magnetic susceptibility

The static field/momentum-decaying class at K>0 is not
the strong ordinary EF horizon class. Apply the genuine
unweighted mixed S-deformed energy identity directly on
this decaying class. With zero metric Dirichlet source
and unit transverse gauge-potential source, its boundary
flux is Re Q₀ and its throat flux is zero. Strict positive
interior mixed energy excludes Q₀=0. This is the actual
static magnetic-potential coefficient, not a divided
nonzero-frequency admittance.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def extStaticMixedFlux (Y P A Q:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (Y u) (P u-(d 3 u:ℂ)*Y u)+dot (A u) (Q u)

theorem ext_static_mixed_energyD {K m:ℝ} (K0:0<K) (ch:m^2=4*3*K)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (extStaticMixedFlux Y P A Q) (mixedEnergyDensity 3 K m u 0 (Y u) (P u) (A u) (Q u)) u:=by
  have F:=Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩
  have dY:=B.equation.fieldY u U
  have dA:=B.equation.fieldA u U
  have D:= (B.equation.momY u U).fun_sub ((dD (a:=3) U.1.ne').ofReal_comp.fun_mul dY)
  apply ((dotD dY D).fun_add (dotD dA (B.equation.momA u U))).congr_deriv
  unfold mixedEnergyDensity dot d dd mixY mixA V c0
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_div,pow_two]
  norm_num
  push_cast
  field_simp [F.ne',U.1.ne',K0.ne']
  unfold fp
  linear_combination (norm:=ring) -(f 3 u)*u^4*((A u).re^2+(A u).im^2)*ch

lemma ext_static_mixed_flux_mono {K m:ℝ} (K0:0<K) (ch:m^2=4*3*K)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q):
    MonotoneOn (extStaticMixedFlux Y P A Q) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro u U;exact (ext_static_mixed_energyD K0 ch B U).continuousAt.continuousWithinAt
  · intro u U;exact (ext_static_mixed_energyD K0 ch B (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U
    rw [interior_Ioo] at U
    rw [(ext_static_mixed_energyD K0 ch B U).deriv]
    exact mixedEnergy_nonneg (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩) K0

lemma ext_static_mixed_UV_flux {K m:ℝ} {Y P A Q:ℝ→ℂ}
    (B:StaticMixedPair K m Y P A Q) (ys:Y 0=0) (as:A 0=1):
    Tendsto (extStaticMixedFlux Y P A Q) (𝓝[>](0:ℝ)) (𝓝 (Q 0).re):=by
  have y:=axial_static_uv_cont B.yC
  have a:=axial_static_uv_cont B.aC
  have p:=axial_static_uv_cont B.pC
  have q:=axial_static_uv_cont B.qC
  rw [ys] at y
  rw [as] at a
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have YD:HasDerivWithinAt Y (P 0) (Ici 0) 0:=(static_axial_actual_UV_slopes B).1
  have R:Tendsto (fun u:ℝ=>Y u/(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (P 0)):=by
    have E:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi:(0:ℝ)∉Ioi 0)).mp (YD.mono Ioi_subset_Ici_self)
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    simp [slope,ys,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have H:Tendsto (fun u=>P u-(d 3 u:ℂ)*Y u) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have T:=p.sub (F.mul R)
    simp only [one_mul,sub_self] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    unfold d;push_cast;ring
  have W:=dot_limit y H
  have V:=dot_limit a q
  unfold extStaticMixedFlux
  simpa [dot] using W.add V

lemma ext_static_mixed_IR_flux {K m:ℝ} {Y P A Q:ℝ→ℂ}
    (B:StaticMixedPair K m Y P A Q):
    Tendsto (extStaticMixedFlux Y P A Q) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have d0:Tendsto (fun u:ℝ=>(d 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have p:HasDerivAt (d 3) (dd 3 1) 1:=dD (by norm_num)
    have z:(d 3 1:ℂ)=0:=by norm_num [d,f]
    simpa only [z] using p.ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[<](1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have H:=B.pIR.sub (d0.mul B.yIR)
  simp only [zero_mul,sub_zero] at H
  unfold extStaticMixedFlux
  simpa [dot] using (dot_limit B.yIR H).add (dot_limit B.aIR B.qIR)

theorem actual_ext_static_transverse_strict {K m:ℝ} (K0:0<K) (ch:m^2=4*3*K)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q) (ys:Y 0=0) (as:A 0=1):
    (Q 0).re<0:=by
  have U:=ext_static_mixed_UV_flux B ys as
  have I:=ext_static_mixed_IR_flux B
  have M:=ext_static_mixed_flux_mono K0 ch B
  have lo:∀u∈Ioo (0:ℝ) 1,(Q 0).re≤extStaticMixedFlux Y P A Q u:=by
    intro u A
    apply le_of_tendsto U
    filter_upwards [Ioo_mem_nhdsGT A.1] with v V
    exact M ⟨V.1,V.2.trans A.2⟩ A V.2.le
  have hi:∀u∈Ioo (0:ℝ) 1,extStaticMixedFlux Y P A Q u≤0:=by
    intro u A
    apply ge_of_tendsto I
    filter_upwards [Ioo_mem_nhdsLT A.2] with v V
    exact M A ⟨A.1.trans V.1,V.2⟩ V.1.le
  have mid:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have nonpos: (Q 0).re≤0:=(lo _ mid).trans (hi _ mid)
  by_contra H
  have z:(Q 0).re=0:=le_antisymm nonpos (le_of_not_gt H)
  rw [z] at U
  have E:=zero_from_endpoints M U I
  have A0:∀u∈Ioo (0:ℝ) 1,A u=0:=by
    intro u U
    by_contra n
    have D:HasDerivAt (extStaticMixedFlux Y P A Q) 0 u:=by
      apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
      exact E v V
    have P:=mixedEnergy_strict (m:=m) (s:=0) (y:=Y u) (p:=P u) (A:=A u) (q:=Q u)
      (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩) K0 (Or.inr n)
    exact P.ne' ((ext_static_mixed_energyD K0 ch B U).unique D)
  have A1:Tendsto A (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (A0 u U).symm
  exact one_ne_zero (as.symm.trans (tendsto_nhds_unique (axial_static_uv_cont B.aC) A1))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
