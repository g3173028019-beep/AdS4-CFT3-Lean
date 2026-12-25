import AdS4CFT3.HydroElectricRNContinuedDensityResidueCore
/-! # True punctured limits of all four source/density matrix entries
A genuine scalar master residue and a regular opposite master
determine the actual full longitudinal density matrix residue.
This is the exact Ward readout, not a separately selected pole
fit, and requires no exchange of momentum/frequency limits.
-/
noncomputable section
open Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

/-- Four actual limits at the same nonzero-momentum pole. -/
structure DensityResidueAt (R:ℂ→Readout) (s:ℂ) (Q:Readout):Prop where
  energyMetric:Tendsto (fun z=>(z-s)*(R z).energyMetric) (𝓝[≠] s) (𝓝 Q.energyMetric)
  energyElectric:Tendsto (fun z=>(z-s)*(R z).energyElectric) (𝓝[≠] s) (𝓝 Q.energyElectric)
  densityMetric:Tendsto (fun z=>(z-s)*(R z).densityMetric) (𝓝[≠] s) (𝓝 Q.densityMetric)
  densityElectric:Tendsto (fun z=>(z-s)*(R z).densityElectric) (𝓝[≠] s) (𝓝 Q.densityElectric)

lemma density_residue_of_two_masters {x y:ℂ→ℂ} {s r t:ℂ}
    (X:Tendsto (fun z=>(z-s)*x z) (𝓝[≠] s) (𝓝 r))
    (Y:Tendsto (fun z=>(z-s)*y z) (𝓝[≠] s) (𝓝 t))
    (a K ν c e:ℂ):
    DensityResidueAt (fun z=>response a K ν c e (x z) (y z)) s
      ⟨K/(6*(c-e))*(c*r-e*t),4*K*ν/(3*(c-e))*(r-t),
        c*e/(8*ν*(c-e))*(t-r),(c*t-e*r)/(c-e)⟩:=by
  have H:Tendsto (fun z:ℂ=>z-s) (𝓝[≠] s) (𝓝 0):=by
    have C:ContinuousAt (fun z:ℂ=>z-s) s:=continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using C.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · apply (((X.const_mul c).sub (Y.const_mul e)).const_mul (K/(6*(c-e)))).congr
    intro z;dsimp [response];ring
  · apply ((X.sub Y).const_mul (4*K*ν/(3*(c-e)))).congr
    intro z;dsimp [response];ring
  · have T:= (H.mul_const (a/(2*ν*K))).add ((Y.sub X).const_mul (c*e/(8*ν*(c-e))))
    simp only [zero_mul,zero_add] at T
    apply T.congr
    intro z;dsimp [response];ring
  · apply (((Y.const_mul c).sub (X.const_mul e)).div_const (c-e)).congr
    intro z;dsimp [response,div_eq_mul_inv];ring

lemma density_residue_plus {x y:ℂ→ℂ} {s r:ℂ}
    (X:Tendsto (fun z=>(z-s)*x z) (𝓝[≠] s) (𝓝 r))
    (Y:ContinuousAt y s) (a K ν c e:ℂ):
    DensityResidueAt (fun z=>response a K ν c e (x z) (y z)) s (plusDensityResidue K ν c e r):=by
  have H:Tendsto (fun z:ℂ=>z-s) (𝓝[≠] s) (𝓝 0):=by
    have C:ContinuousAt (fun z:ℂ=>z-s) s:=continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using C.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun z=>(z-s)*y z) (𝓝[≠] s) (𝓝 0):=by
    simpa only [zero_mul] using H.mul (Y.tendsto.mono_left nhdsWithin_le_nhds)
  have T:=density_residue_of_two_masters X B a K ν c e
  have E:(⟨K/(6*(c-e))*(c*r-e*0),4*K*ν/(3*(c-e))*(r-0),
        c*e/(8*ν*(c-e))*(0-r),(c*0-e*r)/(c-e)⟩:Readout)=plusDensityResidue K ν c e r:=by
    simp [plusDensityResidue,Readout.mk.injEq,div_eq_mul_inv]
    constructor <;> ring
  rw [E] at T
  exact T

lemma density_residue_minus {x y:ℂ→ℂ} {s r:ℂ}
    (X:ContinuousAt x s)
    (Y:Tendsto (fun z=>(z-s)*y z) (𝓝[≠] s) (𝓝 r))
    (a K ν c e:ℂ):
    DensityResidueAt (fun z=>response a K ν c e (x z) (y z)) s (minusDensityResidue K ν c e r):=by
  have H:Tendsto (fun z:ℂ=>z-s) (𝓝[≠] s) (𝓝 0):=by
    have C:ContinuousAt (fun z:ℂ=>z-s) s:=continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using C.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun z=>(z-s)*x z) (𝓝[≠] s) (𝓝 0):=by
    simpa only [zero_mul] using H.mul (X.tendsto.mono_left nhdsWithin_le_nhds)
  have T:=density_residue_of_two_masters B Y a K ν c e
  have E:(⟨K/(6*(c-e))*(c*0-e*r),4*K*ν/(3*(c-e))*(0-r),
        c*e/(8*ν*(c-e))*(r-0),(c*r-e*0)/(c-e)⟩:Readout)=minusDensityResidue K ν c e r:=by
    simp [minusDensityResidue,Readout.mk.injEq,div_eq_mul_inv]
    constructor <;> ring
  rw [E] at T
  exact T

lemma DensityResidueAt.energy {R:ℂ→Readout} {s:ℂ} {Q:Readout} (H:DensityResidueAt R s Q) (h z:ℂ):
    Tendsto (fun w=>(w-s)*(R w).energy h z) (𝓝[≠] s) (𝓝 (Q.energy h z)):=by
  unfold Readout.energy
  apply ((H.energyMetric.mul_const h).add (H.energyElectric.mul_const z)).congr
  intro w;ring

lemma DensityResidueAt.charge {R:ℂ→Readout} {s:ℂ} {Q:Readout} (H:DensityResidueAt R s Q) (h z:ℂ):
    Tendsto (fun w=>(w-s)*(R w).charge h z) (𝓝[≠] s) (𝓝 (Q.charge h z)):=by
  unfold Readout.charge
  apply ((H.densityMetric.mul_const h).add (H.densityElectric.mul_const z)).congr
  intro w;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
