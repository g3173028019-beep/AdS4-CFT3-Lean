import AdS4CFT3.MellinOddKKWardV11J12D5Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV11J12D5M10
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 2, MellinOddKKIntegerReplay.node 11 12 5 (10+m.val)=MellinOddKKWardV11J12D5Samples.atM (10+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV11J12D5M10
