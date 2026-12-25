import AdS4CFT3.MellinOddKKWardV11J12D6Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV11J12D6M0
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 4, MellinOddKKIntegerReplay.node 11 12 6 (0+m.val)=MellinOddKKWardV11J12D6Samples.atM (0+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV11J12D6M0
