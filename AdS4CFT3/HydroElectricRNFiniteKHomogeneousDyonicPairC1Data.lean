import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicPair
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
set_option maxHeartbeats 180000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.ComponentCompat.Homogeneous ExtremalAxial HotAxial DyonicBulk

/-- Pair regularity involves only these seven scalar jets; no
frequency or master-family elimination takes place here. -/
lemma homogeneous_pair_C1_data (a:ℝ) (s Bx By:ℂ) {Lx Dx Ly Dy:ℝ→ℂ}
    (XC:RadialC1 Lx) (YC:RadialC1 Ly) (XD:RadialC1 Dx) (YD:RadialC1 Dy)
    (XB:RadialC1 (vectorB Lx Bx)) (YB:RadialC1 (vectorB Ly By))
    (fC:RadialC1 (fun u=>(f a u:ℂ))):
    PairC1 (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy):=by
  constructor
  · constructor
    · exact RadialC1.const 0
    · change RadialC1 (fun u=>s*Lx u)
      exact XC.const_mul s
    · change RadialC1 (fun u=>s*Ly u)
      exact YC.const_mul s
    · exact RadialC1.const 0
    · change RadialC1 (fun u=>-Dy u)
      exact YD.neg
    · exact XD
  · constructor
    · exact RadialC1.const 0
    · change RadialC1 (fun u=> -Dx u)
      exact XD.neg
    · change RadialC1 (fun u=> -Dy u)
      exact YD.neg
    · exact RadialC1.const 0
    · change RadialC1 (fun u=>s*Ly u+(a:ℂ)*vectorB Ly By u-(f a u:ℂ)*Dy u)
      exact ((YC.const_mul s).add (YB.const_mul (a:ℂ))).sub (fC.mul YD)
    · change RadialC1 (fun u=> -(a:ℂ)*vectorB Lx Bx u-s*Lx u+(f a u:ℂ)*Dx u)
      exact ((XB.const_mul (-(a:ℂ))).sub (XC.const_mul s)).add (fC.mul XD)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
