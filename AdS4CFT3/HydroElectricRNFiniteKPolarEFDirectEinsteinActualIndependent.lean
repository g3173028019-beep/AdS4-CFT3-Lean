import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsAPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsBPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellConservation
/-!
# Full direct covariant EF Einstein-Maxwell equations on actual trajectories

The two causal physical ingoing master solutions give a regular
EF component representative with two true radial derivatives.
Every directly contracted covariant Einstein residual vanishes:
both invariant residuals and their actual derivatives generate
the seven possibly nonzero Einstein components. The remaining
entries vanish by the explicit reflection/parity calculation.
This theorem does not infer these equations by a diffeomorphism
covariance assumption. It uses the full non-diagonal covariant
curvature and Maxwell stress of the actual EF field jets.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma efComponents_ext {P Q:EFComponents} (a:P.vv=Q.vv) (b:P.vu=Q.vu)
    (c:P.uu=Q.uu) (d:P.vz=Q.vz) (e:P.gaugeV=Q.gaugeV) (f:P.gaugeU=Q.gaugeU):P=Q:=by
  rcases P with ⟨P₀,P₁,P₂,P₃,P₄,P₅⟩
  rcases Q with ⟨Q₀,Q₁,Q₂,Q₃,Q₄,Q₅⟩
  dsimp only at a b c d e f
  rw [a,b,c,d,e,f]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma actual_ef_jet_first_eq (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    D u=actualEFReadoutD F s ψ ψd v vd u:=by
  apply efComponents_ext
  · exact (C.metricD u U 0 0).unique (physical_ef_readoutD_metric F S L U 0 0)
  · exact (C.metricD u U 0 1).unique (physical_ef_readoutD_metric F S L U 0 1)
  · exact (C.metricD u U 1 1).unique (physical_ef_readoutD_metric F S L U 1 1)
  · exact (C.metricD u U 0 2).unique (physical_ef_readoutD_metric F S L U 0 2)
  · exact (C.gaugeD u U 0).unique (physical_ef_readoutD_gauge F S L U 0)
  · exact (C.gaugeD u U 1).unique (physical_ef_readoutD_gauge F S L U 1)

lemma actual_ef_jet_second_eq (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    let p:=physicalPhiThird F s ψ ψd v vd u
    let v2:=physicalVdd F s ψ ψd v vd u
    let v3:=physicalVThird F s ψ ψd v vd u
    (DD u).vv=efVVDD (A.b u) A.k (A.j u) p v2 v3∧
    (DD u).vz=efVZDD (A.b u) A.k (A.j u) p v2:=by
  have d:∀{x:ℝ},x∈Ioo (0:ℝ) 1→D x=actualEFReadoutD F s ψ ψd v vd x:=
    fun X=>actual_ef_jet_first_eq F S L C X
  have B:HasDerivAt (fun x=>(D x).vv) (DD u).vv u:=C.metricDD u U 0 0
  have Z:HasDerivAt (fun x=>(D x).vz) (DD u).vz u:=C.metricDD u U 0 2
  have P:=physical_ef_vv_second_actual F S L U
  have V:=physical_ef_vz_second_actual F S L U
  refine ⟨B.unique (P.congr_of_eventuallyEq ?_), Z.unique (V.congr_of_eventuallyEq ?_)⟩
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]

structure ActualEFDirectIndependent (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  maxwell:ActualEFMaxwellOn F s ψ ψd v vd
  einstein:∃D DD:ℝ→EFComponents,
    ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD∧
    ∀u∈Ioo (0:ℝ) 1,
      let A:=physicalEFInput F s ψ ψd v vd
      let r:=efEinsteinResidual (A.b u) s F.spatialWave (A.output u) (D u) (DD u)
      r 0 0=0∧r 0 1=0∧r 0 2=0∧r 1 1=0∧r 1 2=0∧r 2 2=0∧r 3 3=0

theorem actual_ef_direct_independent (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    ActualEFDirectIndependent F s ψ ψd v vd:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have R:=physical_ef_input_c2_ok F S L
  obtain ⟨D,DD,C⟩:=actual_ef_component_jet_pack R
  refine ⟨actual_ef_maxwell_on F S L,D,DD,C,?_⟩
  intro u U
  let b:=A.b u
  let J:=A.j u
  let p:=physicalPhiThird F s ψ ψd v vd u
  let v2:=physicalVdd F s ψ ψd v vd u
  let v3:=physicalVThird F s ψ ψd v vd u
  have X:(b.x:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have N:=physical_ef_point_jets F S L U
  have K:A.k^2= -b.K:=physical_ef_wave_square F s ψ ψd v vd u
  have B:=physical_RN_blackening F s ψ ψd v vd U
  have fr:efFrequency b A.k=s:=physical_ef_s F s ψ ψd v vd
  obtain ⟨P,V⟩:=physical_ef_residuals F S L U
  obtain ⟨PD,VD⟩:=physical_ef_residuals_deriv F S L U
  have E1:D u=efReadoutD b A.k J p v2:=actual_ef_jet_first_eq F S L C U
  obtain ⟨eVV,eVZ⟩:=actual_ef_jet_second_eq F S L C U
  have E2:efTimeLongSecond b A.k J p v2 v3 (DD u)=DD u:=by
    apply efComponents_ext
    · exact eVV.symm
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have E3:efLongSecond b A.k J p v2 (DD u)=DD u:=by
    apply efComponents_ext
    · rfl
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have T:=efEinstein_temporal_onshell b A.k J p v2 v3 (DD u)
    N.a0 N.q0 X N.H0 K B P V PD VD
  have W:=efEinstein_spatial_onshell b A.k J p v2 (DD u)
    N.a0 N.q0 X N.H0 K B P V
  dsimp only at T W
  rw [E2,fr,←E1] at T
  rw [E3,fr,←E1] at W
  exact ⟨T.1,T.2.1,T.2.2,W.1,W.2.1,W.2.2.1,W.2.2.2⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
