import AdS4CFT3.M2DunklFiniteSphereSelection
/-! # Flavor tensor of finite-N M2 sphere two-point functions
The true current image and the two even Ward generators determine the
whole two-point tensor of each spin from a single highest/lowest
pair. In particular, the nonlinear cubic contact fixes every entry
of the spin-3/2 matrix at physical FI. These are ordered topological
correlators, not a positive Hermitian inner product on all states. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}{c:ℂ}

def reflectedPair (τ:SphereReadout N c)(n i:ℕ):ℂ:=currentPair τ (n-i) i i (n-i)

/-- i counts the positions of the first insertion. -/
theorem normalized_spin_tensor (τ:SphereReadout N c)(n i:ℕ)(inside:i≤n):
    (n.choose i:ℂ)*reflectedPair τ n i=(-1:ℂ)^i*currentPair τ n 0 0 n:=by
  induction i with
  | zero=>simp [reflectedPair]
  | succ i ih=>
    have prev:i≤n:=by omega
    have old:=ih prev
    let r:=n-(i+1)
    have stair:n-i=r+1:=by unfold r;omega
    have step:=raising_two_boundaries τ r i i r
    change ((i:ℂ)+1)*currentPair τ (r+1) i i (r+1)+
        ((r:ℂ)+1)*currentPair τ r (i+1) (i+1) r=0 at step
    rw [←stair] at step
    change ((i:ℂ)+1)*reflectedPair τ n i+((r:ℂ)+1)*reflectedPair τ n (i+1)=0 at step
    have weight:=congrArg (fun z:ℕ=>(z:ℂ)) (Nat.choose_succ_right_eq n i)
    rw [stair] at weight;push_cast at weight
    have nz:(i:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero i
    apply (mul_left_cancel₀ nz)
    rw [pow_succ]
    linear_combination reflectedPair τ n (i+1)*weight+(n.choose i:ℂ)*step-((i:ℂ)+1)*old

theorem reflected_pair_value (τ:SphereReadout N c)(n i:ℕ)(inside:i≤n):
    reflectedPair τ n i=(-1:ℂ)^i*currentPair τ n 0 0 n/(n.choose i:ℂ):=by
  apply (eq_div_iff (binomial_unit inside)).mpr
  rw [mul_comm];exact normalized_spin_tensor τ n i inside

theorem measured_all_cubic_entries (τ:SphereReadout N c)(i:ℕ)(inside:i≤3):
    reflectedPair τ 3 i=(-1:ℂ)^i*(trueCubicAnomaly N c/2)/(Nat.choose 3 i:ℂ):=by
  rw [reflected_pair_value τ 3 i inside,currentPair,(exact_ordered_cubic_pair τ).1]

/-- At fixed total degree, every off-diagonal entry away from the
reflected weights vanishes; no separate pairing selection is assumed. -/
theorem off_diagonal_spin_tensor (τ:SphereReadout N c)(n m a b:ℕ)(left:a≤n)(right:b≤m)
    (different:n≠m ∨ a+b≠n):currentPair τ a (n-a) b (m-b)=0:=by
  apply only_reflected_weights
  omega

#print axioms normalized_spin_tensor
#print axioms measured_all_cubic_entries
end AdS4CFT3.M2DunklFinite
