import AdS4CFT3.HydroElectricRNFiniteKPolarFullResponse
/-!
# Frequency-analytic full UV normal coefficient vector

At fixed physical boundary metric and gauge potential sources,
the two gauge-invariant combinations are frequency polynomials.
Thus the genuine analytic EJL master response gives all six
normal coefficients as holomorphic functions on Re s>0,
continuous on Re s≥0, and equal to the physical boundary graph.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def PhysicalFamily.normalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let R:=densityCurve F.apos.le F.hot F.Kpos F.μ s
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a R M (F.h M s) (F.z A s))
    (fullCharge F.a F.K F.μ R M (F.h M s) (F.z A s))

theorem PhysicalFamily.actual_normal_curve (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):F.normalCurve M A s=F.normal S M A:=by
  unfold PhysicalFamily.normalCurve PhysicalFamily.normal PhysicalFamily.densities
  rw [actual_density_curve F.apos.le F.hot F.Kpos F.μ S]

lemma PhysicalFamily.w_diff (F:PhysicalFamily):Differentiable ℂ F.w:=
  (differentiable_id.const_mul I).div_const (F.μ:ℂ)

lemma PhysicalFamily.sources_diff (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    Differentiable ℂ (F.h M) ∧ Differentiable ℂ (F.z A):=by
  have W:=F.w_diff
  unfold PhysicalFamily.h PhysicalFamily.z invMetric invElectric
  exact ⟨(((((W.const_mul 2).mul_const F.q).mul_const M.tx).add
    ((W.pow 2).mul_const M.xx)).sub_const _).add
      ((((W.pow 2).neg.const_add ((F.q:ℂ)^2)).mul_const M.yy)) |>.const_mul (F.a:ℂ),
    (((W.mul_const A.axSource).const_add ((F.q:ℂ)*A.atSource))).const_mul ((F.a:ℂ)*(F.q:ℂ))⟩

def PhysicalFamily.normalEnergyCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):ℂ:=
  fullEnergy F.a (densityCurve F.apos.le F.hot F.Kpos F.μ s) M (F.h M s) (F.z A s)
def PhysicalFamily.normalChargeCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):ℂ:=
  fullCharge F.a F.K F.μ (densityCurve F.apos.le F.hot F.Kpos F.μ s) M (F.h M s) (F.z A s)

theorem PhysicalFamily.normal_density_hol (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    DifferentiableOn ℂ (F.normalEnergyCurve M A) openRight ∧
    DifferentiableOn ℂ (F.normalChargeCurve M A) openRight:=by
  obtain ⟨e,b,c,d⟩:=density_entries_hol F.apos.le F.hot F.Kpos F.μ
  obtain ⟨H,Z⟩:=F.sources_diff M A
  unfold PhysicalFamily.normalEnergyCurve PhysicalFamily.normalChargeCurve
    fullEnergy fullCharge Readout.energy Readout.charge chargeContact
  exact ⟨((e.mul H.differentiableOn).add (b.mul Z.differentiableOn)).add_const _,
    ((c.mul H.differentiableOn).add (d.mul Z.differentiableOn)).add
      (((H.differentiableOn.const_mul _).add_const _).sub_const _)⟩

theorem PhysicalFamily.normal_density_closed (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    ContinuousOn (F.normalEnergyCurve M A) closedRight ∧
    ContinuousOn (F.normalChargeCurve M A) closedRight:=by
  obtain ⟨e,b,c,d⟩:=density_entries_closed F.apos.le F.hot F.Kpos F.μ
  obtain ⟨Hd,Zd⟩:=F.sources_diff M A
  have H:=Hd.continuous.continuousOn (s:=closedRight)
  have Z:=Zd.continuous.continuousOn (s:=closedRight)
  unfold PhysicalFamily.normalEnergyCurve PhysicalFamily.normalChargeCurve
    fullEnergy fullCharge Readout.energy Readout.charge chargeContact
  exact ⟨((e.mul H).add (b.mul Z)).add_const _,
    ((c.mul H).add (d.mul Z)).add (((H.const_mul _).add_const _).sub continuousOn_const)⟩

/-- Explicit polynomial UV Ward map over causal response curves.
Use this separate abstract lemma so the analytic proof does
not need to unfold the actual global radial solution. -/
theorem ward_curve_hol (a q:ℂ) (M:MetricSources) (A:ElectricSources)
    {w E J:ℂ→ℂ} (W:DifferentiableOn ℂ w openRight)
    (P:DifferentiableOn ℂ E openRight) (D:DifferentiableOn ℂ J openRight):
    DifferentiableOn ℂ (fun s=>(wardReadout a q (w s) M A (E s) (J s)).tx) openRight ∧
    DifferentiableOn ℂ (fun s=>(wardReadout a q (w s) M A (E s) (J s)).yy) openRight ∧
    DifferentiableOn ℂ (fun s=>(wardReadout a q (w s) M A (E s) (J s)).xx) openRight ∧
    DifferentiableOn ℂ (fun s=>(wardReadout a q (w s) M A (E s) (J s)).a_x) openRight:=by
  let f:=fun s=>wardMomentumFlux a q (w s) M (E s)
  have F:DifferentiableOn ℂ f openRight:=by
    unfold f wardMomentumFlux
    exact ((W.div_const q).mul P).sub ((((W.div_const q).mul_const _).const_add _).const_mul _)
  let y:=fun s=>wardTransversePressure a q (w s) M A (E s)
  have Y:DifferentiableOn ℂ y openRight:=by
    unfold y wardTransversePressure
    exact ((((W.mul_const A.axSource).const_add _).const_mul _).const_sub _ |>.sub P).add
      ((W.div_const q).mul F)
  refine ⟨F,Y,P.neg.sub Y,?_⟩
  unfold wardReadout wardSpatialCurrent
  exact (((W.div_const (2*q)).mul_const _).const_add _).sub ((W.div_const q).mul D)

theorem ward_curve_closed (a q:ℂ) (M:MetricSources) (A:ElectricSources)
    {w E J:ℂ→ℂ} (W:ContinuousOn w closedRight)
    (P:ContinuousOn E closedRight) (D:ContinuousOn J closedRight):
    ContinuousOn (fun s=>(wardReadout a q (w s) M A (E s) (J s)).tx) closedRight ∧
    ContinuousOn (fun s=>(wardReadout a q (w s) M A (E s) (J s)).yy) closedRight ∧
    ContinuousOn (fun s=>(wardReadout a q (w s) M A (E s) (J s)).xx) closedRight ∧
    ContinuousOn (fun s=>(wardReadout a q (w s) M A (E s) (J s)).a_x) closedRight:=by
  let f:=fun s=>wardMomentumFlux a q (w s) M (E s)
  have F:ContinuousOn f closedRight:=by
    unfold f wardMomentumFlux
    exact ((W.div_const q).mul P).sub ((((W.div_const q).mul_const _).const_add _).const_mul _)
  let y:=fun s=>wardTransversePressure a q (w s) M A (E s)
  have Y:ContinuousOn y closedRight:=by
    unfold y wardTransversePressure
    exact ((continuousOn_const.sub (((W.mul_const A.axSource).const_add _).const_mul _)).sub P).add
      ((W.div_const q).mul F)
  refine ⟨F,Y,P.neg.sub Y,?_⟩
  unfold wardReadout wardSpatialCurrent
  exact (((W.div_const (2*q)).mul_const _).const_add _).sub ((W.div_const q).mul D)

/-- All six entries of the full normal vector are holomorphic. -/
theorem PhysicalFamily.all_normals_hol (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).tt) openRight ∧
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).tx) openRight ∧
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).xx) openRight ∧
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).yy) openRight ∧
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).a_t) openRight ∧
    DifferentiableOn ℂ (fun s=>(F.normalCurve M A s).a_x) openRight:=by
  obtain ⟨E,J⟩:=F.normal_density_hol M A
  obtain ⟨X,Y,P,Aₓ⟩:=ward_curve_hol F.a F.q M A F.w_diff.differentiableOn E J
  exact ⟨E,X,P,Y,J,Aₓ⟩

theorem PhysicalFamily.all_normals_closed (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources):
    ContinuousOn (fun s=>(F.normalCurve M A s).tt) closedRight ∧
    ContinuousOn (fun s=>(F.normalCurve M A s).tx) closedRight ∧
    ContinuousOn (fun s=>(F.normalCurve M A s).xx) closedRight ∧
    ContinuousOn (fun s=>(F.normalCurve M A s).yy) closedRight ∧
    ContinuousOn (fun s=>(F.normalCurve M A s).a_t) closedRight ∧
    ContinuousOn (fun s=>(F.normalCurve M A s).a_x) closedRight:=by
  obtain ⟨E,J⟩:=F.normal_density_closed M A
  obtain ⟨X,Y,P,Aₓ⟩:=ward_curve_closed F.a F.q M A F.w_diff.continuous.continuousOn E J
  exact ⟨E,X,P,Y,J,Aₓ⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

