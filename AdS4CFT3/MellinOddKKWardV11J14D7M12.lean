import AdS4CFT3.MellinOddKKWardV11J14D7Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV11J14D7M12
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 2, MellinOddKKIntegerReplay.node 11 14 7 (12+m.val)=MellinOddKKWardV11J14D7Samples.atM (12+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV11J14D7M12
