import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkHorizonRows
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkActualExterior
/-!
# Genuine future-horizon Maxwell extension of the actual dyonic profile

The actual nonzero-frequency extremal profile, already
solving the complete original-to-EF covariant exterior
equations, has a rotated C¹ pair extending the very same
physical lower field and raised density. The complete
Maxwell divergence and Bianchi equations have actual
one-sided derivative values at the future tip and vanish
there. The local physical potential is likewise C¹.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.Extremal Polar.ComponentCompat ExtremalAxial

theorem actual_dyonic_profile_horizon (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {c b:ℂ} {ψ ψd v vd Y DY A:ℝ→ℂ} {n:ℝ}
    {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (T:ActualAxialEFCovariant (F.μ*F.q) n s Y DY A)
    (P:ActualDyonicExteriorProfile F s c b ψ ψd v vd Y DY A n D DD E EE):
    let C:=fun u=>rotate c b (combinedPhysicalPair F s ψ ψd v vd D n Y DY A E u)
    ∃Q QD:ℝ→Pair,PairC1 Q∧EqOn Q C (Ioo 0 1)∧
      ActualTwoHorizonDerivative (fun u=>(Q u).F) (fun u=>(QD u).F)∧
      ActualTwoHorizonDerivative (fun u=>(Q u).J) (fun u=>(QD u).J)∧
      ActualMaxwellBianchiOn s F.k Q QD∧
      (∀i:Fin 4,divMode s F.k (Q 1).J (QD 1).J i=0)∧
      BianchiMode s F.k (Q 1).F (QD 1).F∧
      let G:=fun u=>potentialOfTwo F.k (Q u).F
      RadialC1 (fun u=>(G u).v)∧RadialC1 (fun u=>(G u).u)∧
        RadialC1 (fun u=>(G u).x)∧RadialC1 (fun u=>(G u).y):=by
  obtain ⟨Q,C,EQ,G⟩:=actual_combined_pair_horizon_extension F S s0 L P.1 T P.2.1 c b
  obtain ⟨QD,FH,JH,M,MaxH,BianH⟩:=actual_closed_horizon_maxwell_rows P.2.2.1 C EQ
  exact ⟨Q,QD,C,EQ,FH,JH,M,MaxH,BianH,G⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
