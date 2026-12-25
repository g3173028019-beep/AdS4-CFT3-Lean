import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalC2
/-!
 # Physical EF C² from genuine fourth radial jets across the frequency axis
Uses the original EF readout and background, but takes the actual derivative
graph instead of deriving it from a causal half-plane estimate.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

/-- Actual fourth derivative graph, with no causal half-plane hypothesis.
This interface is attained by the verified Frobenius continuation. -/
abbrev PhysicalFourth (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop:=
  InvariantFourthPair F.a F.K s ψ ψd v vd
      (invariantPhiSecond F.a F.K s ψ ψd v vd) (invariantVSecond F.a F.K s ψ ψd v vd)
      (invariantPhiThird F.a F.K s ψ ψd v vd) (invariantVThird F.a F.K s ψ ψd v vd)
      (invariantPhiFourth F.a F.K s ψ ψd v vd) (invariantVFourth F.a F.K s ψ ψd v vd)

lemma continued_physical_ef_input_c2_ok (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd):
    EFReadoutC2OK (physicalEFInput F s ψ ψd v vd):=by
  let P:=invariantPhiSecond F.a F.K s ψ ψd v vd
  let V:=invariantVSecond F.a F.K s ψ ψd v vd
  let Q:=invariantPhiThird F.a F.K s ψ ψd v vd
  let W:=invariantVThird F.a F.K s ψ ψd v vd
  let Z:=invariantPhiFourth F.a F.K s ψ ψd v vd
  have R:=R4
  have L:=R4.second.pair
  have ψD:∀u∈Ioo (0:ℝ) 1,HasDerivAt ψ (ψd u) u:=by
    intro u U
    obtain ⟨_,_,D,_,_,_,_,_⟩:=L.pairEquation u U
    exact D
  have vD:∀u∈Ioo (0:ℝ) 1,HasDerivAt v (vd u) u:=by
    intro u U
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    exact D
  have φ0:RadialC2 ψ:=
    ⟨ψd,P,L.psiC.mono Ioc_subset_Icc_self,L.psiSlopeC.mono Ioc_subset_Icc_self,
      R.second.phiSecondC.mono Ioc_subset_Icc_self,ψD,R.second.phiSecondD⟩
  have φ1:RadialC2 ψd:=
    ⟨P,Q,L.psiSlopeC.mono Ioc_subset_Icc_self,R.second.phiSecondC.mono Ioc_subset_Icc_self,
      R.phiThirdC.mono Ioc_subset_Icc_self,R.second.phiSecondD,R.phiThirdD⟩
  have φ2:RadialC2 P:=
    ⟨Q,Z,R.second.phiSecondC.mono Ioc_subset_Icc_self,R.phiThirdC.mono Ioc_subset_Icc_self,
      R.phiFourthC.mono Ioc_subset_Icc_self,R.phiThirdD,R.phiFourthD⟩
  have v0:RadialC2 v:=
    ⟨vd,V,L.vC.mono Ioc_subset_Icc_self,L.vSlopeC.mono Ioc_subset_Icc_self,
      R.second.vSecondC.mono Ioc_subset_Icc_self,vD,R.second.vSecondD⟩
  have v1:RadialC2 vd:=
    ⟨V,W,L.vSlopeC.mono Ioc_subset_Icc_self,R.second.vSecondC.mono Ioc_subset_Icc_self,
      R.vThirdC.mono Ioc_subset_Icc_self,R.second.vSecondD,R.vThirdD⟩
  refine ⟨ofReal_ne_zero.mpr F.apos.ne',ofReal_ne_zero.mpr F.q0,?_,
    physical_f_c2 F.a,invariantDen_c2 F.a F.K,φ0.div_const _,φ1.div_const _,φ2.div_const _,
    v0.div_const _,v1.div_const _⟩
  intro u U
  exact ofReal_ne_zero.mpr (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2⟩).ne'


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
