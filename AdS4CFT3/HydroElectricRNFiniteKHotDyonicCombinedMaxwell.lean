import AdS4CFT3.HydroElectricRNFiniteKHotAxialCovariantRows
import AdS4CFT3.HydroElectricRNFiniteKDyonicFullClosedHorizon
/-!
# Actual combined finite-temperature Maxwell pair

The polar and axial genuine closed C² metric/gauge readouts
are physical tangents on the same RN EF background a=μ².
Their exact full densitized raised field is the sum of the
true longitudinal and transverse displacements. The sum's
actual radial derivative is built from these same jets, and
its Maxwell and Bianchi equations therefore hold without
frequency division, including the hot static sector.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

lemma combined_jet_from_closed {p d dd:ℝ→EFComponents} {t e ee:ℝ→AxialEFComponents}
    (P:ClosedPolarJets p d dd) (T:ClosedAxialJets t e ee) {u:ℝ} (U:u∈Ioo 0 1):
    CombinedJetAt p d dd t e ee u:=
  ⟨(P.all 0).slope u U,(P.all 1).slope u U,(P.all 2).slope u U,(P.all 3).slope u U,
    (P.all 4).slope u U,(P.all 5).slope u U,(P.all 4).second u U,(P.all 5).second u U,
    (T.all 0).slope u U,(T.all 1).slope u U,(T.all 2).slope u U,(T.all 2).second u U⟩
lemma physical_hot_wave (F:PhysicalFamily):F.spatialWave=I*((F.μ*F.q:ℝ):ℂ):=by
  unfold PhysicalFamily.spatialWave
  push_cast
  ring
lemma physical_hot_wave_ne (F:PhysicalFamily):F.spatialWave≠0:=by
  rw [physical_hot_wave]
  exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero F.μpos.ne' F.q0))
lemma hot_polar_density_jet_eq (F:PhysicalFamily) (s:ℂ) {ψ ψd v vd:ℝ→ℂ} {d dd:ℝ→EFComponents}
    (P:ClosedPolarJets (physicalEFInput F s ψ ψd v vd).output d dd)
    (M:ActualEFMaxwellOn F s ψ ψd v vd) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    let O:=physicalEFInput F s ψ ψd v vd
    efDensityPert (F.a:ℂ) (f F.a u:ℂ) s F.spatialWave (O.output u) (d u) i j=actualEFDensity F s ψ ψd v vd u i j:=by
  let O:=physicalEFInput F s ψ ψd v vd
  have Q:(d u).gaugeV=(efMaxwellSlope O u (physicalVdd F s ψ ψd v vd u)).gaugeV:=
    ((P.all 4).slope u U).unique (M.trueGaugeD u U 0)
  unfold actualEFDensity
  dsimp only
  simp only [ef_density_components]
  have e:O.s=s:=physical_ef_s F s ψ ψd v vd
  change efDensityMatrix (efDensVU (F.a:ℂ) (f F.a u:ℂ) s (O.output u) (d u))
    (efDensVZ F.spatialWave (O.output u)) (efDensUZ (F.a:ℂ) (f F.a u:ℂ) F.spatialWave (O.output u)) i j=
    efDensityMatrix (efDensVU (F.a:ℂ) (f F.a u:ℂ) O.s (O.output u) (efMaxwellSlope O u _))
    (efDensVZ F.spatialWave (O.output u)) (efDensUZ (F.a:ℂ) (f F.a u:ℂ) F.spatialWave (O.output u)) i j
  rw [e]
  unfold efDensVU
  rw [Q]

def hotCombinedPair (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (d:ℝ→EFComponents)
    (n:ℝ) (Y DY A:ℝ→ℂ) (e:ℝ→AxialEFComponents) (u:ℝ):Pair:=
  combinedPair (F.a:ℂ) (f F.a u:ℂ) s F.spatialWave ((physicalEFInput F s ψ ψd v vd).output u) (d u)
    (hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A u) (e u)
def hotCombinedPairD (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (d dd:ℝ→EFComponents)
    (n:ℝ) (Y DY A:ℝ→ℂ) (e ee:ℝ→AxialEFComponents) (u:ℝ):Pair:=
  combinedPairD (F.a:ℂ) (f F.a u:ℂ) (fp F.a u:ℂ) s F.spatialWave ((physicalEFInput F s ψ ψd v vd).output u) (d u) (dd u)
    (hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A u) (e u) (ee u)

theorem actual_hot_combined_maxwell_bianchi (F:PhysicalFamily) (s:ℂ) {ψ ψd v vd Y DY A DA:ℝ→ℂ}
    {d dd:ℝ→EFComponents} {e ee:ℝ→AxialEFComponents} {n:ℝ} (charge:n^2=4*F.a)
    (P:ClosedPolarJets (physicalEFInput F s ψ ψd v vd).output d dd)
    (M:ActualEFMaxwellOn F s ψ ψd v vd)
    (T:ClosedAxialJets (hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A) e ee)
    (B:MixedEF F.a ((F.μ*F.q)^2) ((F.μ*F.q)*n) s Y DY A DA):
    ActualMaxwellBianchiOn s F.spatialWave (hotCombinedPair F s ψ ψd v vd d n Y DY A e)
      (hotCombinedPairD F s ψ ψd v vd d dd n Y DY A e ee):=by
  let C:=hotCombinedPair F s ψ ψd v vd d n Y DY A e
  let CD:=hotCombinedPairD F s ψ ψd v vd d dd n Y DY A e ee
  have J:∀u∈Ioo (0:ℝ) 1,ActualPairDeriv C CD u:=fun u U=>
    combined_true_pair_deriv (fp_is_deriv F.a u).ofReal_comp (combined_jet_from_closed P T U)
  have keq:=physical_hot_wave F
  have hk: F.μ*F.q≠0:=mul_ne_zero F.μpos.ne' F.q0
  have A0:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,entry (C u).J i j=
      actualEFDensity F s ψ ψd v vd u i j+
      axialOddDensity (F.a:ℂ) (f F.a u:ℂ) s (I*((F.μ*F.q:ℝ):ℂ))
        (hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A u) (e u) i j:=by
    intro u U i j
    unfold C hotCombinedPair
    rw [combined_density_matrix,hot_polar_density_jet_eq F s P M U,keq]
  refine ⟨J,?_,fun u U=>combined_bianchi (F.a:ℂ) (f F.a u:ℂ) (fp F.a u:ℂ) s F.spatialWave _ _ _ _ _ _⟩
  intro u U j
  obtain ⟨p,pD,pE⟩:=M.divergence u U j
  obtain ⟨q,qD,qE⟩:=actual_hot_axial_Maxwell hk charge B T U j
  have H:HasDerivAt (fun x=>entry (C x).J 1 j) (p+q) u:=by
    apply (pD.add qD).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact A0 x X 1 j
  have Z:entry (CD u).J 1 j=p+q:=((J u U).J.entryD 1 j).unique H
  unfold divMode
  rw [A0 u U 0 j,A0 u U 2 j,Z,keq]
  rw [keq] at pE
  linear_combination (norm:=ring) pE+qE

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
