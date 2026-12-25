import AdS4CFT3.HydroElectricRNFiniteBiasShearTime
import AdS4CFT3.HydroElectricRNShearDarbouxEndpoints
/-!
# The source-normalized hydrodynamic shear germ is on the global tensor Jost line

The Banach resolvent uses ingoing Eddington–Finkelstein coordinates.
After the actual RN time phase is restored, both independent horizon
traces put this wave on the globally selected Schwarzschild line. The
ingoing amplitude is obtained, not assumed to equal its boundary source.
-/
noncomputable section
set_option maxHeartbeats 375000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
open AdS4CFT3.Scalar.Thermal
open Relax Relax.Kernel Relax.Germ Relax.Radial Relax.Dimensional

def EF {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=bulkField hot 1 s
def physical {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=Jost.staticField s (time a) (EF hot s)
def hAmp {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=EF hot s 1

theorem ef_formula {a:ℝ} (hot:a<3) (s:ℂ) (r:ℝ):EF hot s r=field (slope hot s) s (1/r):=by
  simp [EF,bulkField]
theorem ef_jet {a r:ℝ} (hot:a<3) (s:ℂ) (rn:r≠0):
    HasDerivAt (EF hot s) (-1/(r:ℂ)^2*velocity (slope hot s) s (1/r)) r:=by
  simpa only [EF,Complex.ofReal_one,div_one] using (bulk_derivative hot (h:=1) rn s)
theorem ef_flux {a r:ℝ} (hot:a<3) (s:ℂ) (rp:0<r):
    Jost.momentum (Jost.principal (speed a)) (EF hot s) r=Relax.Dimensional.momentum hot 1 s r:=by
  unfold Jost.momentum Jost.principal Relax.Dimensional.momentum Equation.background EF
  rw [(speed_geometry rp a).1];push_cast;ring

theorem ef_master {a:ℝ} (hot:a<3) {s:ℂ} (un:IsUnit (S hot s)):
    Jost.Master 1 s (speed a) (fun _=>0) (EF hot s):=by
  refine ⟨fun r hr=>(ef_jet hot s (zero_lt_one.trans hr).ne').differentiableAt,?_⟩
  intro r hr
  have U:IsUnit (S hot (s/(1:ℂ))):=by simpa only [div_one] using un
  have d:=physical_ingoing_equation hot zero_lt_one hr s U
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · unfold Jost.load EF;push_cast;ring
  · filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hr)] with t ht using ef_flux hot s ht

theorem physical_wave {a:ℝ} (hot:a<3) {s:ℂ} (un:IsUnit (S hot s)):
    TensorModuli.Wave 1 (speed a) s (physical hot s):=by
  have W:=(ef_master hot un).static (rnSeed hot)
  refine ⟨W.field,?_⟩;intro r hr;rw [TensorModuli.equal_momentum]
  apply (W.kg r hr).congr_deriv;unfold Jost.density physical;push_cast;ring

theorem physical_ir {a:ℝ} (hot:a<3) {s:ℂ} (un:IsUnit (S hot s)):
    TensorModuli.Ingoing 1 (speed a) (time a) s (hAmp hot s) (physical hot s):=by
  let V:=slope hot s
  have E:Tendsto (EF hot s) (𝓝[>]1) (𝓝 (hAmp hot s)):=(ef_jet hot s one_ne_zero).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have R:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]1) (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (show Tendsto (fun r:ℝ=>r) (𝓝[>]1) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have U:Tendsto (fun r:ℝ=>(speed a r:ℂ)) (𝓝[>]1) (𝓝 0):=by
    have d:=(speed_jet zero_lt_one a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    simpa only [Function.comp_def,speed,sub_self,zero_mul,zero_div,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp d
  have X:ContinuousAt (fun r:ℝ=>velocity V s (1/r)) 1:=
    (continuous_const.add (weight_cont V)).continuousAt.comp (inverse_jet zero_lt_one).continuousAt
  have W:=U.mul (X.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))
  have T:=W.neg.add (((R.pow 2).const_mul s).mul E)
  simp only [zero_mul,neg_zero,Complex.ofReal_one,one_pow,mul_one,zero_add] at T
  refine ⟨E.congr' ?_,?_⟩
  · filter_upwards with r;unfold physical Jost.staticField;field_simp [show Jost.clockFactor s (time a) r≠0 from Complex.exp_ne_zero _]
  · simp only [Complex.ofReal_one,one_pow,one_mul]
    apply T.congr';filter_upwards [self_mem_nhdsWithin] with r hr
    have rp:0<r:=zero_lt_one.trans (show 1<r from hr)
    rw [TensorModuli.equal_momentum];unfold physical
    rw [Jost.staticField_momentum (rnSeed hot) (ef_master hot un) hr]
    unfold Jost.momentum Jost.principal;rw [(ef_jet hot s rp.ne').deriv];push_cast
    change -((speed a r:ℂ)*velocity V s (1/r))+s*(r:ℂ)^2*EF hot s r=_
    dsimp [V];field_simp [Complex.ofReal_ne_zero.mpr rp.ne',show Jost.clockFactor s (time a) r≠0 from Complex.exp_ne_zero _] <;>ring

theorem ef_source {a:ℝ} (hot:a<3) (s:ℂ):Tendsto (EF hot s) atTop (𝓝 1):=by
  let V:=slope hot s
  have c:ContinuousAt (field V s) 0:=(field_derivative V s 0).continuousAt
  have T:=c.tendsto.comp (show Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0) by simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ)))
  rw [Relax.Trace.source_zero] at T;apply T.congr';filter_upwards with r using (ef_formula hot s r).symm

theorem matching_line {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (un:IsUnit (S hot s)):
    hAmp hot s≠0 ∧ ∀r,1<r→physical hot s r=hAmp hot s*complexField hot s r:=by
  have line:=TensorModuli.incoming_solution_line (rnAreal hot) (fun _ _=>zero_le_one) p nz (physical_wave hot un) (physical_ir hot un)
  have m (r:ℝ) (hr:1<r):physical hot s r=hAmp hot s*complexField hot s r:=by rw [actual_transfer hot p nz hr];exact line r hr
  refine ⟨?_,m⟩;intro zero
  have T:=(Darboux.phase_end an hot s).mul (ef_source hot s)
  rw [mul_one] at T
  have z:Tendsto (physical hot s) atTop (𝓝 0):=tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr;rw [m r hr,zero,zero_mul])
  exact (Complex.exp_ne_zero _) (tendsto_nhds_unique T z)

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
