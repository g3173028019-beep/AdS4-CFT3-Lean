import AdS4CFT3.TwistedGeneralLevelOddGenus
/-! General-level unconditional high odd-genus full-sum block bound. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter AdS4CFT3.TwistedContinuumCertificate
open scoped Topology
theorem level_full_high_genus_gravity (K:ℕ)(kp:0<K)(a:ℝ)(ha:a<sqrt (K:ℝ)*(4*Real.pi^2*rho0/3)):
    ∀ᶠ N:ℕ in atTop,∀ᶠ m:ℕ in atTop,∃j:ℕ,j≤Nat.card (ActiveOrbit N K) ∧ oddBethe N K kp (m+j)≠0 ∧
      a<(Real.log ‖oddBethe N K kp (m+j)‖/(m+j:ℕ))/scaleV N:=by
  filter_upwards [(genuine_level_handle_limit K kp (genuineLevelVacuum K kp) (genuineLevelVacuum_state K kp)).eventually (eventually_gt_nhds ha),eventually_gt_atTop (0:ℕ)] with N ent hn
  have sc:0<scaleV N:=by
    unfold scaleV;have n:0<(N:ℝ):=by exact_mod_cast hn
    exact mul_pos n (Real.sqrt_pos.mpr n)
  have P:=levelHolonomy_positive K kp N
  have w:handleAt K (levelHolonomy K kp N)≠0:=by intro e;rw [e] at P;simpa using P
  have h:=oddBethe_blocks (k:=K) kp (level_solution kp (genuineLevelVacuum_state K kp N)) w ((lt_div_iff₀ sc).mp ent)
  filter_upwards [h] with m ⟨j,hj,ne,hi⟩;exact ⟨j,hj,ne,(lt_div_iff₀ sc).mpr hi⟩

#print axioms level_full_high_genus_gravity
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
