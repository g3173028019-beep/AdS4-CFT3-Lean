import AdS4CFT3.ThermalHairPolarDynamicRobinPairDecomposition
import AdS4CFT3.ThermalHairPolarDynamicRobinNormalErrorLimit
import AdS4CFT3.ThermalHairPolarDynamicRobinCutoff
import AdS4CFT3.ThermalHairPolarDynamicGrowthOriginalEnds

/-!
# Physical real mixed-Robin UV energy cancellation

The original canonical normal rather than the bare KG probe
normal enters this proof. The corrected invariant scalar has
the same strong BF trace as the raw scalar. The normal error
vanishes with one logarithmic factor, the nonlinear hair
correction contributes zero even for a logarithmic mode, and
the mixed scalar/geometric shift has the additional r^-1/2
suppression. Thus the complete original physical Robin pair
energy is zero at infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex ComplexConjugate Real
open scoped Topology

theorem robin_running_scalar_trace_zero {g l μ κ a:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α C0:ℂ} (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0)):
    Tendsto (fun r=>2*g*(x r 1)*(conj (reducedBFValue r (u r))*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-
        (robinTheta μ κ a r:ℂ)*reducedBFValue r (u r))).re) atTop (𝓝 0):=by
  let Y:=fun r=>reducedBFValue r (u r)
  let N:=fun r=>rawBFNormal (fromCoordinates g l (x r)) r (u r)
  have tr:=reduced_BF_Robin_trace mp X area src
  have F:Tendsto (fun r=>x r 1) atTop (𝓝 1):=by simpa [uvOrigin] using (tendsto_pi_nhds.mp X) 1
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have Z:=shifted_robin_real_energy_zero (κ:=κ) (g:=g) L tr normal F
  apply Z.congr'
  filter_upwards [eventually_ge_atTop (a+1)] with r h
  rw [robinTheta_uv_eq h]
  unfold robinEll
  push_cast
  change 2*g*x r 1*(conj (Y r)*(N r-Y r/((Real.log (r/μ):ℂ)+(κ:ℂ)))).re=
    2*g*x r 1*(conj (Y r)*(N r-((Real.log (r/μ):ℂ)+(κ:ℂ))⁻¹*Y r)).re
  rw [div_eq_mul_inv,mul_comm (Y r)]

theorem original_robin_error_pair_zero {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α β X0 C0 z:ℂ} (mp:0<μ) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (grav:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>(conj (reducedBFValue r (u r))*
      scalarRobinNormalError (fromCoordinates g l (x r)) r z (u r)).re) atTop (𝓝 0):=by
  let Y:=fun r=>reducedBFValue r (u r)
  let E:=fun r=>scalarRobinNormalError (fromCoordinates g l (x r)) r z (u r)
  have tr:=reduced_BF_Robin_trace mp X area src
  have y:=BF_weighted_value_over_log mp tr
  have e:=physical_robin_normal_error_log_zero (z:=z) l2 mp X bg src normal grav area
  have j:=((Complex.continuous_conj.continuousAt.tendsto.comp y).mul e)
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have C:Tendsto (fun r=>conj (Y r/(Real.log (r/μ):ℂ))*
      ((Real.log (r/μ):ℂ)*E r)) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,mul_zero] using j
  have C':Tendsto (fun r=>conj (Y r)*E r) atTop (𝓝 0):=by
    apply C.congr'
    filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
    rw [map_div₀,Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr h]
  exact Complex.continuous_re.continuousAt.tendsto.comp C'

theorem original_robin_nonlinear_pair_zero {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α β C0:ℂ} (mp:0<μ) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(x r 4)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>extraBhat (fromCoordinates g l (x r))*normSq (reducedBFValue r (u r))) atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let q0:=fromCoordinates g l (uvOrigin l)
  have J:=tendsto_pi_nhds.mp X
  have d:Tendsto (fun r=>(q r).d) atTop (𝓝 q0.d):=J 0
  have f:Tendsto (fun r=>(q r).F) atTop (𝓝 q0.F):=J 1
  have e:Tendsto (fun r=>(q r).L) atTop (𝓝 q0.L):=J 2
  have p:Tendsto (fun r=>(q r).P) atTop (𝓝 q0.P):=J 3
  have t:Tendsto (fun r=>T (q r)) atTop (𝓝 (T q0)):=e.add ((f.const_mul (2*g)).mul (p.pow 2))
  have tn:T q0≠0:=by simpa [q0,T,fromCoordinates,uvOrigin] using l2
  have A:Tendsto (fun r=>4*g^2*(q r).d*(q r).F/T (q r)) atTop
      (𝓝 (4*g^2*q0.d*q0.F/T q0)):=((d.const_mul (4*g^2)).mul f).div t tn
  have tr:=reduced_BF_Robin_trace mp X area src
  apply (nonlinear_Robin_scalar_correction_zero mp A bgP bgQ tr).congr'
  filter_upwards with r
  unfold extraBhat extraBload
  change _=4*g^2*(q r).d*(q r).F*(x r 3)*(x r 4-3*x r 3)/T (q r)*normSq (reducedBFValue r (u r))
  ring

theorem robin_scalar_pair_split (Y N err:ℂ) (w theta e:ℝ):
    (conj Y*((w:ℂ)*(N-(theta:ℂ)*Y)+err+(e:ℂ)*Y)).re=
      w*(conj Y*(N-(theta:ℂ)*Y)).re+(conj Y*err).re+e*normSq Y:=by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem original_Robin_pair_uv_zero {g l μ κ a:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α X0 C0 z:ℂ} {gravMom:ℝ→ℂ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(x r 4)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (geom:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0))
    (gm:Tendsto gravMom atTop (𝓝 0)):
    Tendsto (fun r=>originalRobinPair (fromCoordinates g l (x r)) r
      (robinTheta μ κ a r) z (u r) (gravMom r)) atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let theta:=robinTheta μ κ a
  let Y:=fun r=>reducedBFValue r (u r)
  let N:=fun r=>rawBFNormal (q r) r (u r)
  let er:=fun r=>scalarRobinNormalError (q r) r z (u r)
  have tr:=reduced_BF_Robin_trace mp X area src
  have y:=BF_weighted_value_over_log mp tr
  have S:=robin_running_scalar_trace_zero (a:=a) mp X area src normal
  have E:=original_robin_error_pair_zero (z:=z) mp l2 X bgP src normal geom area
  have B:=original_robin_nonlinear_pair_zero mp l2 X bgP bgQ src area
  have ND:=uv_origin_nondegenerate g l gn ln l2
  obtain ⟨aHatLim,Ad,cHatLim,bHatLim,extraLim⟩:=shift_coefficients_limit X ND.ell ND.total
  have G0:Tendsto (fun r=>(conj (u r).grav*gravMom r).re) atTop (𝓝 0):=by
    have k:Tendsto (fun r=>conj (u r).grav*gravMom r) atTop (𝓝 0):=by
      simpa only [mul_zero,Function.comp_apply] using (Complex.continuous_conj.continuousAt.tendsto.comp geom).mul gm
    exact Complex.continuous_re.continuousAt.tendsto.comp k
  have G1:Tendsto (fun r=>aHat (q r)/r*normSq (u r).grav) atTop (𝓝 0):=by
    have w:Tendsto (fun r=>aHat (q r)/r) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,mul_zero] using aHatLim.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
    simpa only [zero_mul,Function.comp_apply] using
      w.mul (Complex.continuous_normSq.continuousAt.tendsto.comp geom)
  have cross:Tendsto (fun r=>(conj (u r).grav*(Y r/(Real.log (r/μ):ℂ))).re) atTop
      (𝓝 (conj X0*α).re):=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((Complex.continuous_conj.continuousAt.tendsto.comp geom).mul y)
  have ratio:Tendsto (fun r:ℝ=>Real.log (r/μ)*(Real.sqrt r)⁻¹) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,Real.sqrt_eq_rpow] using shifted_log_small_power mp (show (0:ℝ)<1/2 by norm_num)
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have Mix:Tendsto (fun r=>2*r*cHat (q r)*(conj (u r).grav*(u r).scalar).re) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>2*cHat (q r)*(Real.log (r/μ)*(Real.sqrt r)⁻¹)*
      (conj (u r).grav*(Y r/(Real.log (r/μ):ℂ))).re) atTop (𝓝 0) by
        simpa only [mul_zero,zero_mul] using ((cHatLim.const_mul 2).mul ratio).mul cross).congr'
    filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ)),eventually_gt_atTop (0:ℝ)] with r ln' rp
    have hc:((Real.log (r/μ)*(Real.sqrt r)⁻¹:ℝ):ℂ)*
      (conj (u r).grav*(Y r/(Real.log (r/μ):ℂ)))=(r:ℂ)*(conj (u r).grav*(u r).scalar):=by
      dsimp [Y,reducedBFValue,realBFWeight]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ln',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne'] <;> ring
    have hre:=congrArg Complex.re hc
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
    calc
      _=2*cHat (q r)*(Real.log (r/μ)*(Real.sqrt r)⁻¹*
      (conj (u r).grav*(Y r/(Real.log (r/μ):ℂ))).re):=by ring
      _=2*cHat (q r)*(r*(conj (u r).grav*(u r).scalar).re):=by
        have H':Real.log (r/μ)*(Real.sqrt r)⁻¹*(conj (u r).grav*(Y r/(Real.log (r/μ):ℂ))).re=
          r*(conj (u r).grav*(u r).scalar).re:=by
          exact (show _=_ from hre)
        rw [H']
      _=_:=by ring
  have full:Tendsto (fun r=>(conj (u r).grav*gravMom r).re+aHat (q r)/r*normSq (u r).grav+
      2*r*cHat (q r)*(conj (u r).grav*(u r).scalar).re+
      2*g*(x r 1)*(conj (Y r)*(N r-(theta r:ℂ)*Y r)).re+
      (conj (Y r)*er r).re+extraBhat (q r)*normSq (Y r)) atTop (𝓝 0):=by
    simpa only [zero_add] using (((((G0.add G1).add Mix).add S).add E).add B)
  have ndeg:=coordinates_eventually_nondegenerate gn ln l2 X
  have fp:Tendsto (fun r=>x r 1) atTop (𝓝 1):=by simpa [uvOrigin] using (tendsto_pi_nhds.mp X) 1
  apply full.congr'
  filter_upwards [rho,ndeg,fp.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with r h ND f rp
  rw [original_Robin_pair_exact (q r) r (theta r) z (u r) (gravMom r) rp f ND.total h]
  rw [robin_scalar_pair_split]
  change _=(conj (u r).grav*gravMom r).re+aHat (q r)/r*normSq (u r).grav+
    2*r*cHat (q r)*(conj (u r).grav*(u r).scalar).re+
    (2*g*(x r 1)*(conj (Y r)*(N r-(theta r:ℂ)*Y r)).re+
      (conj (Y r)*er r).re+extraBhat (q r)*normSq (Y r))
  ring

#print axioms original_Robin_pair_uv_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
