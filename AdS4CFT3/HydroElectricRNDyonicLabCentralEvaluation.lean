import AdS4CFT3.HydroElectricRNDyonicLabWaveMoments
import AdS4CFT3.HydroElectricRNDyonicEnergySourceSeed
/-! ## Actual polar UV value, derivative and jump at the collision -/
noncomputable section
open Complex Set Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open AdS4CFT3.Planar SeedMoment
open Longitudinal Longitudinal.Orientation Longitudinal.Collision Longitudinal.MagneticCrossing
lemma centre_even:eve 0=φ:=by unfold eve;rw [actual.central];simp
lemma centre_momentum:eveP 0=β*φ:=by unfold eveP;rw [centre_even,actual.central];simp
lemma central_ve:ve 0=(seed 0:ℂ):=by unfold ve;rw [centre_even];rfl
lemma central_pe:pe 0=((ratio 0*seed 0:ℝ):ℂ):=by unfold pe;rw [centre_momentum];push_cast;rfl
lemma central_ie:ie 0=((∫v in (0:ℝ)..1,seed v:ℝ):ℂ):=by
  unfold ie;rw [centre_even,integral_substitution,←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr;intro v hv
  exact lift_φ (by simpa only [u0,uIcc_of_le zero_le_one] using hv)
lemma central_L:le 0=(FullAngle.centralL:ℂ):=by
  unfold le K;rw [central_ve,central_ie]
  unfold C FullAngle.centralL;change _=((-(χ)*seed 0+2*χ*(∫v in (0:ℝ)..1,seed v):ℝ):ℂ)
  push_cast;rw [show (0:Param).1=(0:ℂ) from rfl];ring
lemma central_M:me 0=(FullAngle.centralM:ℂ):=by
  unfold me K;rw [central_pe,central_ve]
  unfold C FullAngle.centralM ratio h g χ
  change _=((-(12/5:ℝ)^2*seed 0:ℝ):ℂ);push_cast;norm_num;ring

lemma axis_values (z:ℂ):
    xo (FullAngle.axis z)=1/2 ∧ xe (FullAngle.axis z)=z:=by
  have x:xo (FullAngle.axis z)=1/2:=by unfold xo K FullAngle.axis;dsimp only;field_simp [C0];ring
  refine ⟨x,?_⟩;unfold xe;rw [x];change C/2+z-C*(1/2)=_;ring

lemma axis_traces (z:ℂ):
    A (FullAngle.axis z)=z*le (FullAngle.axis z) ∧
    sig (FullAngle.axis z)=z*(me (FullAngle.axis z)-S (FullAngle.axis z)*le (FullAngle.axis z)):=by
  obtain ⟨x,y⟩:=axis_values z
  have z0:(FullAngle.axis z).1=0:=rfl
  have a:A (FullAngle.axis z)=z*le (FullAngle.axis z):=by simp [A,z0,y]
  refine ⟨a,?_⟩;unfold sig;rw [z0,y,a];ring

lemma at_zero:A 0=0 ∧ sig 0=0 ∧ B 0=((SeedMoment.actual.oddValue:ℝ):ℂ) ∧
    oddSig 0=((SeedMoment.actual.oddRobin:ℝ):ℂ):=by
  have x:xo 0=1/2:=(axis_values 0).1
  have y:xe 0=0:=(axis_values 0).2
  have a:A 0=0:=by simpa only [show FullAngle.axis 0=(0:Param) from rfl,zero_mul] using (axis_traces 0).1
  have d:sig 0=0:=by simpa only [show FullAngle.axis 0=(0:Param) from rfl,zero_mul] using (axis_traces 0).2
  have sf:S 0=(FullAngle.centralFreq:ℂ):=by change C/2+0=_;rw [add_zero];unfold FullAngle.centralFreq C;push_cast;rfl
  have b:B 0=((-2*FullAngle.centralFreq+FullAngle.centralL/2:ℝ):ℂ):=by
    unfold B;rw [y,x,central_L,sf];push_cast;ring
  have f:oddSig 0=((FullAngle.centralM/2-FullAngle.centralFreq*(-2*FullAngle.centralFreq+FullAngle.centralL/2):ℝ):ℂ):=by
    unfold oddSig;rw [y,x,central_M,b,sf];push_cast;ring
  exact ⟨a,d,b.trans (congrArg (fun v:ℝ=>(v:ℂ)) FullAngle.antisymmetric_traces.1),
    f.trans (congrArg (fun v:ℝ=>(v:ℂ)) FullAngle.antisymmetric_traces.2)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab

