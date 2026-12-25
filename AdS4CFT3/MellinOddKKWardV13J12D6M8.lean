import AdS4CFT3.MellinOddKKWardV13J12D6Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV13J12D6M8
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 2, MellinOddKKIntegerReplay.node 13 12 6 (8+m.val)=MellinOddKKWardV13J12D6Samples.atM (8+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV13J12D6M8
