import Mathlib.Analysis.CStarAlgebra.Classes
import AdS4CFT3.HydroElectricRNDyonicLabCentralEvaluation
import AdS4CFT3.HydroElectricRNDyonicDarbouxPhysicalTrace
/-! ## The central magnetic sign from the actual compact solution -/
noncomputable section
open Complex Set Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open AdS4CFT3.Planar SeedMoment
open Longitudinal Longitudinal.Orientation Longitudinal.Collision Longitudinal.MagneticCrossing

lemma seed0:seed 0≠0:=Real.exp_ne_zero _
lemma s0:S 0≠0:=by norm_num [S,C,χ]
lemma axialAnalytic:AnalyticAt ℂ U 0:=by
  obtain ⟨v,w,q,r,_,_⟩:=jets
  exact Odd.analytic_admittance analyticAt_fst q r v w sa rfl
    (central_ve ▸ Complex.ofReal_ne_zero.mpr seed0) s0 C

theorem flux_coordinate:
    actual.H coordinate u0=(SeedMoment.actual.moment:ℂ):=by
  have h:=flux_substitution D φ coordinate u0
  change (1-(0:ℂ))^2*actual.H coordinate u0=(((g 0*seed 0)⁻¹:ℝ):ℂ)*
    (∫v in (0:ℝ)..1,(1-(v:ℂ))*DC.lift (φ*coordinate) v) at h
  have e:(∫v in (0:ℝ)..1,(1-(v:ℂ))*DC.lift (φ*coordinate) v)=
      ((∫v in (0:ℝ)..1,v*(1-v)*seed v:ℝ):ℂ):=by
    rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr;intro v hv
    have hcc:v∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using hv
    dsimp only;rw [liftEq _ hcc];change _*((seed v:ℂ)*(v:ℂ))=_;push_cast;ring
  have g0:g 0=1:=by norm_num [g]
  rw [e,g0,one_mul] at h;norm_num at h;rw [h]
  unfold SeedMoment.Data.moment;rw [intervalIntegral.integral_div];simp only [SeedMoment.actual];push_cast;ring

lemma slope_odd:
    po 0=(ratio 0:ℂ)*vo 0+(seed 0:ℂ)*(SeedMoment.actual.moment:ℂ):=by
  unfold po oddP;rw [actual.central];change _+(seed 0:ℂ)*actual.H coordinate u0=_
  rw [flux_coordinate];rfl

theorem actual_admittance (γ:ℝ):
    U 0*(-(γ:ℂ)*S 0)=(γ:ℂ)*(SeedMoment.actual.electricSlope:ℂ):=by
  have n:=Complex.ofReal_ne_zero.mpr seed0
  have o:= (Odd.regular_centre (pe 0) (po 0) (ve 0) (vo 0) C (S 0)
    (central_ve ▸ n) s0).2
  change Odd.conductivity ⟨0,pe 0,po 0,ve 0,vo 0⟩ C (S 0)*_ =_
  rw [o,FullAngle.calibration s0];congr 1
  rw [central_pe,central_ve,slope_odd]
  change _=((7/5-χ*SeedMoment.actual.moment-χ/2:ℝ):ℂ)
  have r:ratio 0=7/5:=by norm_num [ratio,g,h]
  rw [r];unfold S C;push_cast
  change _-((χ:ℂ)/2+0)=_
  field_simp [n];ring

theorem actual_regularity (γ:ℝ):Regular (chart γ) 0:=by
  obtain ⟨a,b,d,f⟩:=unscaled
  refine ⟨analyticAt_fst,a,b,d,f,ka,axialAnalytic.fun_mul (analyticAt_const.fun_mul sa),
    rfl,at_zero.1,at_zero.2.1,?_,?_⟩
  · change oddSig 0≠0;rw [at_zero.2.2.2]
    exact Complex.ofReal_ne_zero.mpr (positive_robin SeedMoment.actual).ne'
  · change -C+5/12*0≠0;simpa only [mul_zero,add_zero] using neg_ne_zero.mpr C0

theorem central_dictionary (γ:ℝ):FullAngle.AxisData (chart γ):=by
  have a:AnalyticAt ℂ FullAngle.axis 0:=analyticAt_const.prod analyticAt_id
  obtain ⟨l,_,m,_⟩:=mixed
  have f:AnalyticAt ℂ (fun z=>le (FullAngle.axis z)) 0:=l.comp (f:=FullAngle.axis) (x:=0) a
  have q:AnalyticAt ℂ (fun z=>me (FullAngle.axis z)) 0:=m.comp (f:=FullAngle.axis) (x:=0) a
  have w:AnalyticAt ℂ (fun z=>S (FullAngle.axis z)) 0:=sa.comp (f:=FullAngle.axis) (x:=0) a
  have d:=FullAngle.darbouxdiff f q w central_L central_M
    (show S (FullAngle.axis 0)=(FullAngle.centralFreq:ℂ) by
      unfold S FullAngle.axis FullAngle.centralFreq C;push_cast;ring)
    (Filter.Eventually.of_forall fun z=>(axis_traces z).1)
    (Filter.Eventually.of_forall fun z=>(axis_traces z).2)
  refine ⟨rfl,?_,rfl,d.1,?_,?_,?_⟩
  · change -C+5/12*0= -_;unfold C;ring
  · change HasDerivAt (fun z:ℂ=>sig (FullAngle.axis z)) ((FullAngle.centralM-FullAngle.centralFreq*FullAngle.centralL:ℝ):ℂ) 0
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using d.2
  · change B 0=_;rw [FullAngle.antisymmetric_traces.1,at_zero.2.2.1]
  · change oddSig 0=_;rw [FullAngle.antisymmetric_traces.2,at_zero.2.2.2]

/-- Unconditional local normal form of the explicit, ingoing-trace
dyonic energy map. Real charge angles are arbitrary. The total charge
radius, however, is fixed to Q²=3/5 and the boundary energy
normalization is canonical. -/
theorem all_charge_angles (γ c s:ℝ) (calibration:0<γ) (unit:c^2+s^2=1):
    Nonempty (Normal ((chart γ).dyonic ((c:ℂ)^2) ((s:ℂ)^2)) 0):=by
  have reg:=actual_regularity γ
  obtain ⟨L,j⟩:=FullAngle.original_from_seed reg (central_dictionary γ)
  exact FullAngle.all_magnetic_angles calibration reg
    ⟨actual_admittance γ,at_zero.2.2.1,at_zero.2.2.2⟩ j c s unit

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
