import AdS4CFT3.D4FluxM2TorusChargeRange
import AdS4CFT3.D4FluxGiantTorusWeakDictionary

/-! # A real membrane for every sufficiently large quantized one-site monopole

The pair count is positive: the unwound sphere belongs to a different
branch. The CS level and the membrane normalization are fixed. For every
sufficiently large integer GNO label there is an actual supercritical
calibrated torus whose *integrated variational* Hopf charge is kM. The
angular and energy matches follow from those integrals, not labels
assigned to a putative torus. The weak finite-M mismatch remains. This
does not quantize the membrane moduli space or prove equality of states
at finite coupling. -/
noncomputable section
namespace AdS4CFT3.D4FluxRealizedGiantDictionary
open Real
open D4FluxM2TorusNoether (J S E)
open D4FluxM2TorusFiniteCharges (charge)
open D4FluxM2TorusTopology (Window Meridian)
open D4FluxGiantTorusWeakDictionary (weak winding membrane hopf)
structure Matched (k T:ℝ) (s M:ℕ) where
  C:ℝ
  torus:Window (winding k s) C
  integralJ:T*charge torus J=hopf k M
theorem realized {k T:ℝ} (kpos:0<k) (norm:0<T) {s:ℕ} (wind:0<s) :
    ∃M₀:ℕ,∀M≥M₀,Nonempty (Matched k T s M) := by
  have W:0<winding k s:=div_pos (by exact_mod_cast wind) kpos
  obtain ⟨Q,_,range⟩:=D4FluxM2TorusChargeRange.ray W norm
  obtain ⟨N,n⟩:=exists_nat_ge (Q/k)
  refine ⟨N,?_⟩;intro M m
  have p:Q≤hopf k M:=by
    unfold hopf;rw [mul_comm];exact (div_le_iff₀ kpos).mp (n.trans (by exact_mod_cast m))
  obtain ⟨c,j⟩:=range _ p
  exact ⟨⟨c,D4FluxM2TorusMovingWindow.shell W c,j⟩⟩
theorem dictionary {k T:ℝ} {s M:ℕ} (kpos:0<k) (norm:0<T) (wind:0<s) (A:Matched k T s M) :
    Nonempty ((Circle×Circle)≃ₜ(Meridian (winding k s) A.C×Circle)) ∧
    T*charge A.torus S=(s:ℝ)*M ∧ T*charge A.torus E=membrane k M s ∧
    ∀t:ℝ,weak k M s t-T*charge A.torus E=(s:ℝ) := by
  have W:0<winding k s:=div_pos (by exact_mod_cast wind) kpos
  obtain ⟨_,Sg,Eg⟩:=D4FluxM2TorusFiniteCharges.scaled W A.torus norm
  have Sm:T*charge A.torus S=(s:ℝ)*M:=by
    rw [Sg,A.integralJ];exact D4FluxGiantTorusWeakDictionary.spin_match kpos.ne' M s
  have Em:T*charge A.torus E=membrane k M s:=by
    rw [Eg,Sm,A.integralJ,membrane,D4FluxGiantTorusWeakDictionary.spin_match kpos.ne']
  exact ⟨⟨D4FluxM2TorusTopology.torus A.torus⟩,Sm,Em,fun t=>Em ▸ D4FluxGiantTorusWeakDictionary.mismatch kpos M s t⟩
theorem integer_level (k s:ℕ) (positive:0<k) (wind:0<s) {T:ℝ} (norm:0<T) :
    ∃N:ℕ,∀M≥N,∃(C:ℝ)(W:Window (winding k s) C),
      T*charge W J=(k:ℝ)*M ∧ T*charge W S=(s:ℝ)*M ∧
      (∀t,weak k M s t-T*charge W E=(s:ℝ)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast positive
  obtain ⟨N,models⟩:=realized kp norm wind
  refine ⟨N,?_⟩;intro M hm;obtain ⟨A⟩:=models M hm
  obtain ⟨_,spin,_,difference⟩:=dictionary kp norm wind A
  exact ⟨A.C,A.torus,A.integralJ,spin,difference⟩
end AdS4CFT3.D4FluxRealizedGiantDictionary
#print axioms AdS4CFT3.D4FluxRealizedGiantDictionary.integer_level
