import AdS4CFT3.TwistedABJMBothSingularSectors
import AdS4CFT3.TwistedABJMStarGenericData
/-! # Existence of both disjoint singular sectors on the same reciprocal slice
The inverse seed data are not an additional existence assumption:
the five nonresonance conditions are invariant under inverting
(a,b,τ), and algebraic closedness supplies the new k-th root scale.
For generic compact reciprocal data this gives an actual designated
positive sum of 2 k² distinct, genuinely singular Bethe orbit branches
approaching the same balanced mass surface. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
open CollisionData
variable {k:ℕ}

private theorem inverses_preserve_ne_one {z:ℂ}(H:z≠1):z⁻¹≠1:=by
  intro e
  apply H
  simpa only [inv_inv,inv_one] using congrArg Inv.inv e

theorem inverse_star_nonresonance {a b τ:ℂ}
    (A:τ*b^k≠1)(B:τ*a^k≠1)
    (C:τ^2*(a*b)^k≠1)(X:τ^2*a^(2*k)≠1)(Y:τ^2*b^(2*k)≠1):
    τ⁻¹*(b⁻¹)^k≠1 ∧ τ⁻¹*(a⁻¹)^k≠1 ∧
    (τ⁻¹)^2*(a⁻¹*b⁻¹)^k≠1 ∧
    (τ⁻¹)^2*(a⁻¹)^(2*k)≠1 ∧ (τ⁻¹)^2*(b⁻¹)^(2*k)≠1:=by
  exact ⟨by simpa only [mul_inv_rev,inv_pow,mul_comm] using inverses_preserve_ne_one A,
    by simpa only [mul_inv_rev,inv_pow,mul_comm] using inverses_preserve_ne_one B,
    by simpa only [mul_inv_rev,inv_pow,mul_pow,mul_comm] using inverses_preserve_ne_one C,
    by simpa only [mul_inv_rev,inv_pow,mul_comm] using inverses_preserve_ne_one X,
    by simpa only [mul_inv_rev,inv_pow,mul_comm] using inverses_preserve_ne_one Y⟩

theorem inverse_seed_exists (D:CollisionData k)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1):
    ∃E:CollisionData k,E.a=D.a⁻¹∧E.b=D.b⁻¹∧E.τ=D.τ⁻¹:=by
  obtain ⟨hA,hB,hC,hX,hY⟩:=inverse_star_nonresonance A B C X Y
  exact choose_collision_data D.pos (inv_ne_zero D.na) (inv_ne_zero D.nb) (inv_ne_zero D.nt)
    (fun h=>D.distinct (inv_injective h)) hA hB hC hX hY

theorem inverse_unitary_seed_data (D E:CollisionData k)
    (a:E.a=D.a⁻¹)(b:E.b=D.b⁻¹)(τ:E.τ=D.τ⁻¹)
    (ab:D.a+D.b≠0)(aU:‖D.a‖=1)(bU:‖D.b‖=1)(τU:‖D.τ‖=1):
    E.a+E.b≠0 ∧ ‖E.a‖=1 ∧ ‖E.b‖=1 ∧ ‖E.τ‖=1:=by
  rw [a,b,τ,norm_inv,norm_inv,norm_inv,aU,bU,τU,inv_one]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro h
  apply ab
  field_simp [D.na,D.nb] at h
  linear_combination h

theorem generic_compact_two_singular_sector_sum (D:CollisionData k){ω:ℂ}
    (w:IsPrimitiveRoot ω k)(ab:D.a+D.b≠0)
    (aU:‖D.a‖=1)(bU:‖D.b‖=1)(τU:‖D.τ‖=1)
    (A:D.τ*D.b^k≠1)(B:D.τ*D.a^k≠1)
    (C:D.τ^2*(D.a*D.b)^k≠1)(X:D.τ^2*D.a^(2*k)≠1)(Y:D.τ^2*D.b^(2*k)≠1):
    ∃(L U:BothVLabels k→ℂ→Fin 2→ℂ)(c:ℝ),0<c ∧
      (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
        (∀p:BothVLabels k,solutions k D.τ (pairedMass D.a D.b t) (L p t) (U p t) ∧
          configurationRegular (pairedMass D.a D.b t) (L p t) (U p t) ∧
          Function.Injective (L p t)∧Function.Injective (U p t))∧
        ∀p q:BothVLabels k,p≠q→¬∃σ ρ:Equiv.Perm (Fin 2),L q t=L p t∘σ∧U q t=U p t∘ρ)∧
      Tendsto (fun t=>∑p:BothVLabels k,handleElement k D.τ (pairedMass D.a D.b t) (L p t) (U p t))
        (𝓝[≠](0:ℂ)) (𝓝 (c:ℂ)):=by
  obtain ⟨E,a,b,τ⟩:=inverse_seed_exists D A B C X Y
  obtain ⟨ab',aU',bU',τU'⟩:=inverse_unitary_seed_data D E a b τ ab aU bU τU
  obtain ⟨hA,hB,hC,hX,hY⟩:=inverse_star_nonresonance A B C X Y
  have F:=Classical.choice (D.exists_positive_v_family w ab aU bU τU A B C X Y)
  have G:=Classical.choice (E.exists_positive_v_family w ab' aU' bU' τU'
    (by rw [τ,b];exact hA) (by rw [τ,a];exact hB)
    (by rw [τ,a,b];exact hC) (by rw [τ,a];exact hX) (by rw [τ,b];exact hY))
  obtain ⟨s,P⟩:=IsAlgClosed.exists_pow_nat_eq E.τ E.pos
  have ns:s≠0:=by intro z;rw [z,zero_pow E.pos.ne'] at P;exact E.nt P.symm
  have ⟨positive,legal,lim⟩:=genuine_both_V_sector_sum_positive F G s ns P a b τ
  refine ⟨combinedLow F G s,combinedHigh F G s,∑p:BothVLabels k,combinedWeight F G p,positive,legal,?_⟩
  exact_mod_cast lim

#print axioms generic_compact_two_singular_sector_sum
end AdS4CFT3.Twisted.CyclicSector.Star

