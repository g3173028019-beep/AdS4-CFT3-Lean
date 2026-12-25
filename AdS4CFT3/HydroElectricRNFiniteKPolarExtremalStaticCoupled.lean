import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticBVP
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUVJet
/-!
# Actual physical static extremal coupled invariant response

Both physical roots have uniquely selected decaying static
throat branches. The exact same inverse master mixing
yields both original physical invariants and their actual UV
derivatives and Ward normal data. No continuous ordinary
slope is required at the double-zero horizon.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremeOuter

structure StaticInvariantPair (K c e:ℝ) (ψ ψd v vd:ℝ→ℂ):Prop where
  psiC:ContinuousOn ψ (Ico 0 1)
  psiSlopeC:ContinuousOn ψd (Ico 0 1)
  vC:ContinuousOn v (Ico 0 1)
  vSlopeC:ContinuousOn vd (Ico 0 1)
  pairEquation:∀u∈Ioo (0:ℝ) 1,∃ψdd vdd:ℂ,
    HasDerivAt ψ (ψd u) u ∧ HasDerivAt ψd ψdd u ∧
    HasDerivAt v (vd u) u ∧ HasDerivAt vd vdd u ∧
    (f 3 u:ℂ)*ψdd+((fp 3 u:ℂ)-2*(0:ℂ))*ψd u=
      ppCoeff 3 K c e u*ψ u+pvCoeff 3 K c e u*v u ∧
    (f 3 u:ℂ)*vdd+((fp 3 u:ℂ)-2*(0:ℂ))*vd u=
      vpCoeff 3 K c e u*ψ u+vvCoeff 3 K c e u*v u+
      (3:ℂ)*(2*(f 3 u:ℂ)*ψd u+((fp 3 u:ℂ)-2*(0:ℂ))*ψ u)
  psiIR:Tendsto ψ (𝓝[<](1:ℝ)) (𝓝 0)
  vIR:Tendsto v (𝓝[<](1:ℝ)) (𝓝 0)
  psiMomentumIR:Tendsto (fun u=>(f 3 u:ℂ)*ψd u) (𝓝[<](1:ℝ)) (𝓝 0)
  vMomentumIR:Tendsto (fun u=>(f 3 u:ℂ)*vd u) (𝓝[<](1:ℝ)) (𝓝 0)

lemma static_global_invariant_pair {K c e:ℝ} {Y D P X Q T:ℝ→ℂ}
    (ce:c≠e) (A:StaticOuterRegular K c Y D P) (B:StaticOuterRegular K e X Q T):
    let d:=staticUVSlope D P
    let q:=staticUVSlope Q T
    StaticInvariantPair K c e (invPsi c e Y X) (invPsi c e d q)
      (invV 3 c e Y X) (invSlopeV 3 c e Y d X q):=by
  let d:=staticUVSlope D P
  let q:=staticUVSlope Q T
  obtain ⟨YC,DC⟩:=static_master_continuous A
  obtain ⟨XC,QC⟩:=static_master_continuous B
  have MC:∀c:ℝ,ContinuousOn (mixing 3 c) (Icc 0 1):=
    fun c u U=>(mixing_deriv 3 c u).continuousAt.continuousWithinAt
  have Y0:Tendsto (invPsi c e Y X) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>(Y u-X u)/gap c e) _ _
    simpa only [invPsi,sub_zero,zero_div] using (A.irY.sub B.irY).div_const (gap c e)
  have X0:Tendsto (invV 3 c e Y X) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>(mixing 3 c u*X u-mixing 3 e u*Y u)/gap c e) _ _
    simpa only [invV,mul_zero,sub_zero,zero_div] using
      (((end_right (MC c)).mul B.irY).sub ((end_right (MC e)).mul A.irY)).div_const (gap c e)
  refine ⟨inv_psi_cont YC XC,inv_psi_cont DC QC,inv_v_cont YC XC,?_,?_,Y0,X0,?_,?_⟩
  · exact ((inv_psi_cont (c:=c) (e:=e) YC XC).const_mul (3:ℂ)).add (inv_v_cont DC QC)
  · intro u U
    obtain ⟨Z,y,dy,Ye⟩:=staticUVSlope_deriv A U
    obtain ⟨W,x,dx,Xe⟩:=staticUVSlope_deriv B U
    have H:=invariant_algebra ce Ye Xe
    exact ⟨(Z-W)/gap c e,invSecondV 3 c e u d q Z W,
      psi_deriv y x,psi_deriv dy dx,v_deriv y x,v_second y x dy dx,H.1,H.2⟩
  · have W: Tendsto (fun u=>(P u-T u)/gap c e) (𝓝[<](1:ℝ)) (𝓝 0):=by
      simpa only [sub_zero,zero_div] using (A.irP.sub B.irP).div_const (gap c e)
    apply W.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    unfold invPsi staticUVSlope
    rw [if_neg U.1.ne',if_neg U.1.ne',A.wave.momentum u U,B.wave.momentum u U]
    norm_num <;>ring
  · have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
      simpa [f] using (fp_is_deriv 3 1).ofReal_comp.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Iio 1))
    have W:Tendsto (fun u=>3*(f 3 u:ℂ)*invPsi c e Y X u+
        (mixing 3 c u*T u-mixing 3 e u*P u)/gap c e) (𝓝[<](1:ℝ)) (𝓝 0):=by
      simpa only [mul_zero,sub_zero,zero_div,zero_add] using
        ((F.const_mul (3:ℂ)).mul Y0).add
          ((((end_right (MC c)).mul B.irP).sub ((end_right (MC e)).mul A.irP)).div_const (gap c e))
    apply W.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    unfold invSlopeV invV staticUVSlope
    rw [if_neg U.1.ne',if_neg U.1.ne',A.wave.momentum u U,B.wave.momentum u U]
    norm_num <;>ring

theorem StaticInvariantPair.actualUV {K c e:ℝ} {ψ ψd v vd:ℝ→ℂ}
    (A:StaticInvariantPair K c e ψ ψd v vd):
    HasDerivWithinAt ψ (ψd 0) (Ici 0) 0∧HasDerivWithinAt v (vd 0) (Ici 0) 0:=by
  have lim:∀F:ℝ→ℂ,ContinuousOn F (Ico 0 1)→Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F 0)):=by
    intro F C
    exact (C 0 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self)))
  have C:ContinuousWithinAt ψ (Ici 0) 0:=continuousWithinAt_Ioi_iff_Ici.mp (lim ψ A.psiC)
  have V:ContinuousWithinAt v (Ici 0) 0:=continuousWithinAt_Ioi_iff_Ici.mp (lim v A.vC)
  have DP:DifferentiableOn ℝ ψ (Ioo 0 1):=by
    intro u U
    obtain ⟨_,_,D,_,_,_,_,_⟩:=A.pairEquation u U
    exact D.differentiableAt.differentiableWithinAt
  have DV:DifferentiableOn ℝ v (Ioo 0 1):=by
    intro u U
    obtain ⟨_,_,_,_,D,_,_,_⟩:=A.pairEquation u U
    exact D.differentiableAt.differentiableWithinAt
  constructor
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1) DP
      (C.mono (fun x X=>X.1.le)) (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
    apply (lim ψd A.psiSlopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,_,D,_,_,_,_,_⟩:=A.pairEquation u U
    exact D.deriv.symm
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1) DV
      (V.mono (fun x X=>X.1.le)) (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
    apply (lim vd A.vSlopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,_,_,_,D,_,_,_⟩:=A.pairEquation u U
    exact D.deriv.symm

theorem ExtremePhysicalFamily.actual_static_coupled (F:ExtremePhysicalFamily)
    (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ 0 (F.h 0 M) (F.z 0 G) M (F.normalFromPair 0 M G ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w 0) M G (F.normalFromPair 0 M G ψ v) ∧
      HasDerivWithinAt ψ (ψd 0) (Ici 0) 0∧HasDerivWithinAt v (vd 0) (Ici 0) 0:=by
  have rt:=roots (by norm_num:0≤(3:ℝ)) F.Kpos.le
  have ce:rootP 3 F.K≠rootM 3 F.K:=(roots_order (by norm_num:0≤(3:ℝ)) F.Kpos.le).2.2.ne'
  obtain ⟨Y,D,P,Cp,A,Rp,_,_,_⟩:=actual_unique_static_polar_outer F.Kpos rt.1
    (lp_pos F.Kpos) (lp_mass F.Kpos) (sourcePlus 3 F.K F.μ (F.h 0 M) (F.z 0 G))
  obtain ⟨X,Q,T,Cm,B,Rm,_,_,_⟩:=actual_unique_static_polar_outer F.Kpos rt.2
    (lm_pos F.Kpos) (lm_mass F.Kpos) (sourceMinus 3 F.K F.μ (F.h 0 M) (F.z 0 G))
  let ψ:=invPsi (rootP 3 F.K) (rootM 3 F.K) Y X
  let d:=staticUVSlope D P
  let q:=staticUVSlope Q T
  let ψd:=invPsi (rootP 3 F.K) (rootM 3 F.K) d q
  let v:=invV 3 (rootP 3 F.K) (rootM 3 F.K) Y X
  let vd:=invSlopeV 3 (rootP 3 F.K) (rootM 3 F.K) Y d X q
  have S:=static_global_invariant_pair ce A B
  have ep:robin F.K (rootP 3 F.K) 0 Y d=sourcePlus 3 F.K F.μ (F.h 0 M) (F.z 0 G):=by
    simpa [robin,d,staticUVSlope] using Rp
  have em:robin F.K (rootM 3 F.K) 0 X q=sourceMinus 3 F.K F.μ (F.h 0 M) (F.z 0 G):=by
    simpa [robin,q,staticUVSlope] using Rm
  have H:=source_rows_coupled F.Kpos.ne' ce (root_sum 3 F.K)
    (root_product (by norm_num:0≤(3:ℝ)) F.Kpos.le) ep em
  have W:=F.normal_pair_readout 0 M G ψ v
  refine ⟨ψ,ψd,v,vd,S,⟨H.1,H.2,by norm_num;linear_combination W.1,W.2⟩,?_,S.actualUV⟩
  unfold ExtremePhysicalFamily.normalFromPair
  exact ward_readout_spec (ofReal_ne_zero.mpr F.q0) _ _ _ _

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
