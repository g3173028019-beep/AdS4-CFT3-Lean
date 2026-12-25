import AdS4CFT3.MellinOddKKWardV13J12D5Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV13J12D5M12
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 1, MellinOddKKIntegerReplay.node 13 12 5 (12+m.val)=MellinOddKKWardV13J12D5Samples.atM (12+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV13J12D5M12
