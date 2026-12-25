import AdS4CFT3.ThermalHairHomogeneousStaticTrueForcing
import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates

/-!
# Actual thermal-charge forcing is an integrable BF exterior drive

The true compactified scalar gradient is P=r² p. Its
checked geometric radial jet is PDot/r. Consequently
r²(p+r p')=PDot−P exactly on the physical exterior.
The compactified UV coordinates tend to the real AdS
origin, where PDot−P vanishes continuously. Thus the
actual conserved-charge source Q=2J(p+r p') is O(r^-2)
(and indeed o(r^-2)). The BF-normalized source will
therefore be an absolutely integrable perturbation of the
actual resonance-subtracted Euler system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_scaled_thermal_hair_slope
    {P:PhysicalWeylProblem} (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r
    r^2*(P.p r+r*deriv P.p r)=PDot q-q.P:=by
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam
  have rp:=B.exterior.radius.trans hr
  have sn:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
  have G:=actual_compact_jets (l:=P.lam) B.geom hr rp.ne' sn
  have dp:DifferentiableAt ℝ P.p r:=by
    have E:=(Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)).differentiableAt
    change DifferentiableAt ℝ (fun t:ℝ=>(realLift P.p t).re) r at E
    simpa only [realLift,Complex.ofReal_re] using E
  have D:HasDerivAt (fun t:ℝ=>t^2*P.p t) (2*r*P.p r+r^2*deriv P.p r) r:=by
    apply (((hasDerivAt_id' r).fun_pow 2).fun_mul dp.hasDerivAt).congr_deriv
    ring
  have E:HasDerivAt (fun t:ℝ=>t^2*P.p t) (PDot (q r)/r) r:=G.gradient
  have eq:=D.unique E
  have K:r*(2*r*P.p r+r^2*deriv P.p r)=PDot (q r):=by
    rw [eq]
    field_simp [rp.ne']
  change r^2*(P.p r+r*deriv P.p r)=PDot (q r)-(q r).P
  rw [←K]
  unfold q physicalPath physicalData
  ring

theorem actual_static_compact_thermal_slope_zero
    {P:PhysicalWeylProblem} (B:WeylBackground P):
    Tendsto (fun r:ℝ=>r^2*(P.p r+r*deriv P.p r)) atTop (𝓝 0):=by
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam
  let f:=fun x:Coordinates=>PDot (fromCoordinates P.g P.lam x)-(fromCoordinates P.g P.lam x).P
  have fn:(uvOrigin P.lam) 1≠0:=by simp [uvOrigin]
  have F:ContinuousAt f (uvOrigin P.lam):=by
    have coord (i:Fin 7):ContinuousAt (fun x:Coordinates=>x i) (uvOrigin P.lam):=(continuous_apply i).continuousAt
    have U:=((coord 0).mul (coord 4)).div (coord 1) fn
    have V:ContinuousAt (fun x:Coordinates=>2*x 3) (uvOrigin P.lam):=continuousAt_const.mul (coord 3)
    have W:=((((coord 2).sub ((coord 0).mul_const P.lam)).mul (coord 3)).mul (coord 5)).div (coord 1) fn
    have Z:ContinuousAt (fun x:Coordinates=>P.g*(x 3)^3*x 5) (uvOrigin P.lam):=
      (continuousAt_const.mul ((coord 3).pow 3)).mul (coord 5)
    dsimp [f,PDot,E,fromCoordinates]
    exact (((U.sub V).sub W).add Z).sub (coord 3)
  have e:f (uvOrigin P.lam)=0:=by simp [f,PDot,E,fromCoordinates,uvOrigin]
  have H:=F.tendsto.comp B.exterior.uv
  rw [e] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop P.R] with r hr
  change PDot (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))-
    (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r)).P=_
  rw [physical_normalized_data]
  exact (actual_static_scaled_thermal_hair_slope B hr).symm

theorem actual_static_thermal_forcing_scaled_zero
    {P:PhysicalWeylProblem} (B:WeylBackground P) (J:ℂ):
    Tendsto (fun r:ℝ=>(r:ℂ)^2*actualStaticThermalLoad P J r) atTop (𝓝 0):=by
  have H:=(Complex.continuous_ofReal.continuousAt.tendsto.comp
    (actual_static_compact_thermal_slope_zero B)).const_mul (2*J)
  rw [Complex.ofReal_zero,mul_zero] at H
  apply H.congr'
  filter_upwards with r
  change 2*J*((r^2*(P.p r+r*deriv P.p r):ℝ):ℂ)=(r:ℂ)^2*actualStaticThermalLoad P J r
  unfold actualStaticThermalLoad
  push_cast
  ring

theorem actual_static_thermal_forcing_tail_bound
    {P:PhysicalWeylProblem} (B:WeylBackground P) (J:ℂ):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖actualStaticThermalLoad P J r‖≤C/r^2:=by
  have H:=actual_static_thermal_forcing_scaled_zero B J
  have K:∀ᶠ r:ℝ in atTop,‖(r:ℂ)^2*actualStaticThermalLoad P J r‖≤1:=
    (H.norm.eventually (Iio_mem_nhds (by simpa only [norm_zero] using zero_lt_one))).mono (fun _ h=>h.le)
  obtain ⟨a,A⟩:=eventually_atTop.mp (K.and (eventually_gt_atTop (max P.R 1)))
  refine ⟨1,a,zero_le_one,(A a le_rfl).2,?_⟩
  intro r hr
  obtain ⟨k,rr⟩:=A r hr
  have rp:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt rr)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg rp.le] at k
  exact (le_div_iff₀ (sq_pos_of_pos rp)).mpr (by simpa [mul_comm] using k)

#print axioms actual_static_compact_thermal_slope_zero
#print axioms actual_static_thermal_forcing_tail_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
