import AdS4CFT3.M2DunklFiniteCurrentCartan
import AdS4CFT3.M2DunklFiniteSphereCubicPair
import AdS4CFT3.M2DunklFiniteBoundaryTransport
/-! # Exact flavor selection of finite-N protected sphere two-point functions
Twisted cyclicity makes the commutator with either even flavor generator
invisible under the trace. We propagate those two exact Ward rows on
actual products to prove that only reflected weights in the *same* spin
can pair. There are no positivity or irreducible-decomposition assumptions.
The numerical norm of each spin is not fixed by this selection rule. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}{c:ℂ}
def currentPair (τ:SphereReadout N c)(a b u v:ℕ):ℂ:=
  τ.value (currentJ N c a b*currentJ N c u v)

theorem even_cartan_trace (τ:SphereReadout N c)(A:currentAlgebra N c):
    τ.value (bracket (currentJ N c 1 1) A)=0:=by
  rw [bracket,map_sub,τ.cycle];norm_num

theorem charge_selection (τ:SphereReadout N c)(a b u v:ℕ)(mismatch:a+u≠b+v):
    currentPair τ a b u v=0:=by
  have h:=even_cartan_trace τ (currentJ N c a b*currentJ N c u v)
  rw [bracket_times,physical_cartan_current,physical_cartan_current,smul_mul_assoc,
    mul_smul_comm,map_add,map_smul,map_smul] at h
  change ((b:ℂ)-a)*currentPair τ a b u v+((v:ℂ)-u)*currentPair τ a b u v=0 at h
  rw [←add_mul] at h;apply (mul_eq_zero.mp h).resolve_left
  intro e;apply mismatch
  exact_mod_cast (by linear_combination -e : (a:ℂ)+u=b+v)

theorem raising_two_boundaries (τ:SphereReadout N c)(a b u v:ℕ):
    ((b:ℂ)+1)*currentPair τ (a+1) b u (v+1)+
      ((v:ℂ)+1)*currentPair τ a (b+1) (u+1) v=0:=by
  have h:=even_raising_trace τ (currentJ N c a (b+1)*currentJ N c u (v+1))
  rw [bracket_times,current_raising,current_raising,smul_mul_assoc,mul_smul_comm,map_add,
    map_smul,map_smul] at h
  change 2*((b:ℂ)+1)*currentPair τ (a+1) b u (v+1)+
      (2*((v:ℂ)+1))*currentPair τ a (b+1) (u+1) v=0 at h
  linear_combination h/2

theorem current_pure_momenta (c:ℂ)(a b:ℕ):
    bracket (currentJ N c a 0) (currentJ N c b 0)=0:=by
  apply current_ext;intro P
  change bracket (mixedTrace N c a 0) (mixedTrace N c b 0) P=0
  rw [momentum_trace_commutes,LinearMap.zero_apply]

theorem saturated_partner (τ:SphereReadout N c)(a b u:ℕ):
    currentPair τ (a+1) b u 0=0:=by
  have h:=even_raising_trace τ (currentJ N c a (b+1)*currentJ N c u 0)
  rw [bracket_times,current_raising,current_pure_momenta,mul_zero,add_zero,smul_mul_assoc,map_smul] at h
  change (2*((b:ℂ)+1))*currentPair τ (a+1) b u 0=0 at h
  apply (mul_eq_zero.mp h).resolve_left
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero b)

theorem insufficient_positions (τ:SphereReadout N c)(a b u v:ℕ)(excess:v<a):
    currentPair τ a b u v=0:=by
  induction v generalizing a b u with
  | zero=>
    obtain ⟨k,rfl⟩:∃k:ℕ,a=k+1:=⟨a-1,by omega⟩
    exact saturated_partner τ k b u
  | succ v ih=>
    obtain ⟨k,rfl⟩:∃k:ℕ,a=k+1:=⟨a-1,by omega⟩
    have t:=raising_two_boundaries τ k b u v
    rw [ih k (b+1) (u+1) (by omega),mul_zero,add_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast Nat.succ_ne_zero b)

theorem only_reflected_weights (τ:SphereReadout N c)(a b u v:ℕ)
    (unequal:¬(a=v ∧ b=u)):currentPair τ a b u v=0:=by
  by_cases balance:a+u=b+v
  · by_cases more:v<a
    · exact insufficient_positions τ a b u v more
    · have opposite:b<u ∨ u<b:=by omega
      rcases opposite with larger|smaller
      · rw [currentPair,τ.cycle]
        change _*currentPair τ u v a b=0
        rw [insufficient_positions τ u v a b larger,mul_zero]
      · exact False.elim (by omega)
  · exact charge_selection τ _ _ _ _ balance

#print axioms only_reflected_weights
end AdS4CFT3.M2DunklFinite
