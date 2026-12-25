import AdS4CFT3.HydroElectricRNContinuedDensityResidueLimits
import AdS4CFT3.HydroElectricRNFiniteKPolarFullWard
/-! # True six-entry Ward residue of full physical normal data
Frequency-dependent sources and the Ward local contacts
contribute only their actual values at the pole. -/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def normalResidue (q w E J:ℂ):NormalCoefficients:=
  ⟨E,w/q*E,-(w/q)^2*E,((w/q)^2-1)*E,J,-(w/q)*J⟩

structure NormalResidueAt (G:ℂ→NormalCoefficients) (s:ℂ) (P:NormalCoefficients):Prop where
  tt:Tendsto (fun z=>(z-s)*(G z).tt) (𝓝[≠] s) (𝓝 P.tt)
  tx:Tendsto (fun z=>(z-s)*(G z).tx) (𝓝[≠] s) (𝓝 P.tx)
  xx:Tendsto (fun z=>(z-s)*(G z).xx) (𝓝[≠] s) (𝓝 P.xx)
  yy:Tendsto (fun z=>(z-s)*(G z).yy) (𝓝[≠] s) (𝓝 P.yy)
  a_t:Tendsto (fun z=>(z-s)*(G z).a_t) (𝓝[≠] s) (𝓝 P.a_t)
  a_x:Tendsto (fun z=>(z-s)*(G z).a_x) (𝓝[≠] s) (𝓝 P.a_x)

lemma density_residue_energy_varying {R:ℂ→Readout} {s:ℂ} {Q:Readout} (H:DensityResidueAt R s Q)
    {h z:ℂ→ℂ} (A:ContinuousAt h s) (B:ContinuousAt z s):
    Tendsto (fun w=>(w-s)*(R w).energy (h w) (z w)) (𝓝[≠] s) (𝓝 (Q.energy (h s) (z s))):=by
  unfold Readout.energy
  apply ((H.energyMetric.mul (A.tendsto.mono_left nhdsWithin_le_nhds)).add
    (H.energyElectric.mul (B.tendsto.mono_left nhdsWithin_le_nhds))).congr
  intro w;ring

lemma density_residue_charge_varying {R:ℂ→Readout} {s:ℂ} {Q:Readout} (H:DensityResidueAt R s Q)
    {h z:ℂ→ℂ} (A:ContinuousAt h s) (B:ContinuousAt z s):
    Tendsto (fun w=>(w-s)*(R w).charge (h w) (z w)) (𝓝[≠] s) (𝓝 (Q.charge (h s) (z s))):=by
  unfold Readout.charge
  apply ((H.densityMetric.mul (A.tendsto.mono_left nhdsWithin_le_nhds)).add
    (H.densityElectric.mul (B.tendsto.mono_left nhdsWithin_le_nhds))).congr
  intro w;ring

lemma residue_add_continuous_contact {f g:ℂ→ℂ} {s v:ℂ}
    (R:Tendsto (fun z=>(z-s)*f z) (𝓝[≠] s) (𝓝 v)) (C:ContinuousAt g s):
    Tendsto (fun z=>(z-s)*(f z+g z)) (𝓝[≠] s) (𝓝 v):=by
  have E:Tendsto (fun z:ℂ=>z-s) (𝓝[≠] s) (𝓝 0):=by
    have C0:ContinuousAt (fun z:ℂ=>z-s) s:=continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using C0.tendsto.mono_left nhdsWithin_le_nhds
  have T:=R.add (E.mul (C.tendsto.mono_left nhdsWithin_le_nhds))
  simp only [zero_mul,add_zero] at T
  exact T.congr (fun z=>by ring)

theorem ward_normal_residue {a q s E J:ℂ} {w f g:ℂ→ℂ}
    (W:ContinuousAt w s)
    (ER:Tendsto (fun z=>(z-s)*f z) (𝓝[≠] s) (𝓝 E))
    (JR:Tendsto (fun z=>(z-s)*g z) (𝓝[≠] s) (𝓝 J))
    (M:MetricSources) (A:ElectricSources):
    NormalResidueAt (fun z=>wardReadout a q (w z) M A (f z) (g z)) s
      (normalResidue q (w s) E J):=by
  let P:=fun z=>wardReadout a q (w z) M A (f z) (g z)
  have WT:Tendsto (fun z=>w z/q) (𝓝[≠] s) (𝓝 (w s/q)):=
    (W.div_const q).tendsto.mono_left nhdsWithin_le_nhds
  let txContact:=fun z=> -(1+a)/2*(2*M.tx+w z/q*(M.xx+M.yy))
  let yyContact:=fun z=>(1+a)/2*M.tt-4*a/(3*q)*
    (q*A.atSource+w z*A.axSource)+w z/q*txContact z
  let axContact:=fun z=>M.tx+w z/(2*q)*(M.xx+M.yy-M.tt)
  have TC:ContinuousAt txContact s:=by unfold txContact;fun_prop
  have YC:ContinuousAt yyContact s:=by unfold yyContact txContact;fun_prop
  have AC:ContinuousAt axContact s:=by unfold axContact;fun_prop
  have PE:∀z,(P z).tt=f z:=fun _=>rfl
  have PJ:∀z,(P z).a_t=g z:=fun _=>rfl
  have TX:Tendsto (fun z=>(z-s)*(P z).tx) (𝓝[≠] s) (𝓝 (w s/q*E)):=by
    have R:Tendsto (fun z=>(z-s)*(w z/q*(P z).tt)) (𝓝[≠] s)
        (𝓝 (w s/q*E)):=(WT.mul ER).congr (fun z=>by rw [PE];ring)
    apply (residue_add_continuous_contact R TC).congr
    intro z
    have Q:(P z).tx=w z/q*(P z).tt+txContact z:=by
      unfold P wardReadout wardMomentumFlux txContact
      dsimp only;ring
    rw [Q]
  have YY:Tendsto (fun z=>(z-s)*(P z).yy) (𝓝[≠] s)
      (𝓝 (((w s/q)^2-1)*E)):=by
    have R:Tendsto (fun z=>(z-s)*(((w z/q)^2-1)*(P z).tt)) (𝓝[≠] s)
        (𝓝 (((w s/q)^2-1)*E)):=
      (((WT.pow 2).sub_const 1).mul ER).congr (fun z=>by rw [PE];ring)
    apply (residue_add_continuous_contact R YC).congr
    intro z
    have Q:(P z).yy=((w z/q)^2-1)*(P z).tt+yyContact z:=by
      unfold P wardReadout wardTransversePressure wardMomentumFlux yyContact txContact
      dsimp only;ring
    rw [Q]
  have XX:Tendsto (fun z=>(z-s)*(P z).xx) (𝓝[≠] s) (𝓝 (-((w s/q)^2)*E)):=by
    have T:=ER.neg.sub YY
    have E0:-E-((w s/q)^2-1)*E= -((w s/q)^2)*E:=by ring
    rw [E0] at T
    apply T.congr
    intro z
    have Q:(P z).xx= -(P z).tt-(P z).yy:=rfl
    rw [Q,PE]
    ring
  have AX:Tendsto (fun z=>(z-s)*(P z).a_x) (𝓝[≠] s) (𝓝 (-(w s/q)*J)):=by
    have R:Tendsto (fun z=>(z-s)*(-(w z/q)*(P z).a_t)) (𝓝[≠] s) (𝓝 (-(w s/q)*J)):=
      (WT.neg.mul JR).congr (fun z=>by rw [PJ];ring)
    apply (residue_add_continuous_contact R AC).congr
    intro z
    have Q:(P z).a_x= -(w z/q)*(P z).a_t+axContact z:=by
      unfold P wardReadout wardSpatialCurrent axContact
      dsimp only;ring
    rw [Q]
  exact ⟨ER,TX,XX,YY,JR,AX⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
