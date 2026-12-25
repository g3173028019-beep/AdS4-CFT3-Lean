import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarCanonicalFourth
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalInvariantFourth
/-!
# Physical inverse-mixing fourth jets on continued polar master families
The original metric/electric invariant basis exactly
recovers both master fields and their derivative graph.
The verified fourth-jet invariant reconstruction can
therefore be used for arbitrary actual RegularFourth
polar masters, not just the causal or extremal families.
This yields the original coupled invariant C⁴ graph
needed for physical metric C² reconstruction.
-/
noncomputable section
set_option maxHeartbeats 155000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

lemma inverse_master_fields_and_slopes {a c e:ℝ} (ce:c≠e) (Y D X Q:ℝ→ℂ):
    let ψ:=invPsi c e Y X
    let ψd:=invPsi c e D Q
    let v:=invV a c e Y X
    let vd:=invSlopeV a c e Y D X Q
    makeMaster a c ψ v=Y∧makeMaster a e ψ v=X∧
      makeSlope a c ψ ψd vd=D∧makeSlope a e ψ ψd vd=Q:=by
  dsimp only
  refine ⟨funext (fun u=>(invariant_forward (a:=a) (u:=u) ce Y X).1),
    funext (fun u=>(invariant_forward (a:=a) (u:=u) ce Y X).2),?_,?_⟩
  · funext u
    have H:=(invariant_forward (a:=a) (u:=u) ce D Q).1
    unfold makeSlope invSlopeV
    linear_combination (norm:=ring) H
  · funext u
    have H:=(invariant_forward (a:=a) (u:=u) ce D Q).2
    unfold makeSlope invSlopeV
    linear_combination (norm:=ring) H

theorem actual_continued_invariant_fourth {a K:ℝ} (ha:0≤a) (K0:0<K) {s:ℂ} {Y D X Q:ℝ→ℂ}
    (A:RegularFourth a K (rootP a K) s Y D
      (filledAccel a K (rootP a K) s Y D)
      (masterThird a K (rootP a K) s Y D) (masterFourth a K (rootP a K) s Y D))
    (B:RegularFourth a K (rootM a K) s X Q
      (filledAccel a K (rootM a K) s X Q)
      (masterThird a K (rootM a K) s X Q) (masterFourth a K (rootM a K) s X Q)):
    let ψ:=invPsi (rootP a K) (rootM a K) Y X
    let ψd:=invPsi (rootP a K) (rootM a K) D Q
    let v:=invV a (rootP a K) (rootM a K) Y X
    let vd:=invSlopeV a (rootP a K) (rootM a K) Y D X Q
    InvariantFourthPair a K s ψ ψd v vd
      (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd)
      (invariantPhiThird a K s ψ ψd v vd) (invariantVThird a K s ψ ψd v vd)
      (invariantPhiFourth a K s ψ ψd v vd) (invariantVFourth a K s ψ ψd v vd):=by
  dsimp only
  let c:=rootP a K
  let e:=rootM a K
  let ψ:=invPsi c e Y X
  let ψd:=invPsi c e D Q
  let v:=invV a c e Y X
  let vd:=invSlopeV a c e Y D X Q
  have ce:c≠e:=(roots_order ha K0.le).2.2.ne'
  have R:InvariantPair a K c e s ψ ψd v vd:=global_invariant_pair ce A.second.regular B.second.regular
  obtain ⟨MP,MM,DP,DM⟩:=inverse_master_fields_and_slopes (a:=a) ce Y D X Q
  change makeMaster a c ψ v=Y at MP
  change makeMaster a e ψ v=X at MM
  change makeSlope a c ψ ψd vd=D at DP
  change makeSlope a e ψ ψd vd=Q at DM
  apply invariant_fourth_from_masters ce R
  · unfold masterSecondPlus
    rw [MP,DP]
    exact A
  · unfold masterSecondMinus
    rw [MM,DM]
    exact B

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
