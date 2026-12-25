import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicEinstein
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicPairC1Data
/-!
# True closed-horizon homogeneous dyonic optical profile

The same two genuine optical wave and metric quadratures
construct continuous physical metric C² and actual Maxwell
pair C¹ jets at both simple and double horizon zeros. All
sixteen direct Einstein rows and all four Maxwell/Bianchi
rows extend to the real future tip. The local potential is
regular and obtained without a momentum inverse.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.ComponentCompat.Homogeneous ExtremalAxial HotAxial DyonicBulk

lemma homogeneous_pair_C1 {a:ℝ} {s:ℂ} (ha:0≤a) (h3:a≤3) (S:0≤s.re) (s0:s≠0)
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ):
    PairC1 (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy):=by
  have PX:=actual_homogeneous_optical_closed_jet ha h3 S s0 X Bx
  have PY:=actual_homogeneous_optical_closed_jet ha h3 S s0 Y By
  have XC:RadialC1 Lx:=(PX.all 2).C1
  have YC:RadialC1 Ly:=(PY.all 2).C1
  have XD:RadialC1 Dx:=(PX.all 2).slope_C1
  have YD:RadialC1 Dy:=(PY.all 2).slope_C1
  have XB:RadialC1 (vectorB Lx Bx):=(PX.all 0).C1
  have YB:RadialC1 (vectorB Ly By):=(PY.all 0).C1
  have fC:RadialC1 (fun u=>(f a u:ℂ)):=RadialC1.of_C2 (physical_f_c2 a)
  exact homogeneous_pair_C1_data a s Bx By XC YC XD YD XB YB fC

lemma variationC_perm {H:ℝ→VariationJet} {X:Set ℝ} (A:VariationJetC H X) (σ:Equiv.Perm (Fin 4)):
    VariationJetC (fun u=>permVariation σ (H u)) X:=
  ⟨fun i j=>A.h (σ i) (σ j),fun a i j=>A.d (σ a) (σ i) (σ j),fun a b i j=>A.dd (σ a) (σ b) (σ i) (σ j)⟩

def homogeneousEFBackgroundInput (a:ℝ):EFReadoutInput:=
  ⟨a,0,0,0,fun u=>(f a u:ℂ),fun u=>c0 a*u-4*a*u^2,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩
lemma homogeneous_background_C (a:ℝ):MetricJetC (fun u=>efPhysicalMetricJet (homogeneousBackground a u)) TipDomain:=by
  let A:=homogeneousEFBackgroundInput a
  have F:ContinuousOn A.f TipDomain:=(RadialC1.of_C2 (physical_f_c2 a)).horizon.choose_spec.1
  have H:ContinuousOn A.H TipDomain:=by
    change ContinuousOn (fun u:ℝ=>(c0 a:ℂ)*(u:ℂ)-4*(a:ℂ)*(u:ℂ)^2) TipDomain
    fun_prop
  exact ef_physical_metric_jet_C F H


end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
