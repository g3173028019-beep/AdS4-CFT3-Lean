import AdS4CFT3.TwistedABJMActualSplitAllRankBetheExistence
import AdS4CFT3.TwistedABJMHalfTurnPrincipalFlavorParity
/-! Actual populated all-rank cancellation on the paired principal
physical split locus. The historical full odd-rank parity vanishing
required an actual orbit to establish a nonzero absolute budget. The
new all-rank split existence theorem supplies that orbit, for every
positive finite N at τ=1, with no additional support hypothesis. This
is NOT a vanishing theorem at integer-independent generic angles or
for the odd-genus universal magnetic flux. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_strict_principal_phase_has_active (hk:0<k)(hN:0<N)(θ:Angles)
    (P:principalAngles θ)(U:∀a,θ a<1/2):
    Nonempty (Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))) :=by
  let ϑ:Fin 4→ℝ:=fun a=>2*Real.pi*θ a
  have Pos:∀a,0<ϑ a∧ϑ a<Real.pi:=by
    intro a
    change 0<2*Real.pi*θ a ∧ 2*Real.pi*θ a<Real.pi
    have pi0:0<2*Real.pi:=by positivity
    exact ⟨mul_pos pi0 (P.1 a),by linarith [mul_lt_mul_of_pos_left (U a) pi0]⟩
  have Bal:∑a:Fin 4,ϑ a=2*Real.pi:=by
    change (∑a:Fin 4,2*Real.pi*θ a)=_
    rw [←mul_sum,P.2,mul_one]
  have E:actualPhysicalAngleFugacity ϑ=phaseFugacity θ:=by
    funext a
    unfold actualPhysicalAngleFugacity phaseFugacity ϑ
    congr 1
    push_cast;ring
  obtain ⟨x,δ,S,M,L,V⟩:=actual_split_all_rank_active_bethe hk hN ϑ Pos Bal
  rw [E] at V
  exact ⟨Quotient.mk _ ⟨_,V⟩⟩

theorem actual_paired_physical_all_odd_rank_complete_cancellation
    {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (hN:0<N)(ON:Odd N)(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    let ny:=phaseFugacity_nonzero θ
    let Bal:=phaseFugacity_balanced P
    let H:=principalHalfFugacity θ
    originalActiveAllGenusIndex g n Bn N k 1 ny Bal H=0∧
      0<actualAllGenusAbsoluteSum g n Bn N k 1 ny Bal H∧
      actualAllGenusPhaseDeficit g n Bn N k 1 ny Bal H=actualAllGenusAbsoluteSum g n Bn N k 1 ny Bal H∧
      actualAllGenusCoherenceRatio g n Bn N k 1 ny Bal H=0:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  have U:∀a,θ a<1/2:=by intro a;fin_cases a <;>simp [θ,halfTurnPrincipalAngles] <;>linarith
  obtain ⟨o⟩:=actual_strict_principal_phase_has_active hk hN θ P U
  obtain ⟨D,Pos,C⟩:=principal_paired_odd_rank_total_phase_deficit_of_support A A' B B' (τ:=1)
    one_ne_zero ON hk Ek g Eg n Bn E2 E3 o
  exact ⟨principal_paired_flux_odd_rank_even_level_even_genus_index_zero A A' B B' (τ:=1)
    one_ne_zero ON hk Ek g Eg n Bn E2 E3,Pos,D,C⟩

#print axioms actual_paired_physical_all_odd_rank_complete_cancellation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
