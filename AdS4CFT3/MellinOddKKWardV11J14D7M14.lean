import AdS4CFT3.MellinOddKKWardV11J14D7Samples
/-! Bounded exact angular-node receipt; the reference is the full four-leg contraction. -/
namespace AdS4CFT3.MellinOddKKWardV11J14D7M14
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem checked : ∀m:Fin 1, MellinOddKKIntegerReplay.node 11 14 7 (14+m.val)=MellinOddKKWardV11J14D7Samples.atM (14+m.val):=by
  simp_rw [←MellinOddKKCachedLegContraction.node_exact]
  decide +kernel
end AdS4CFT3.MellinOddKKWardV11J14D7M14
