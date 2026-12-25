import AdS4CFT3.TwistedABJMActualAllRankPairedCancellation
import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments
/-! The complete physical zero-flux TORUS signed index is the true
active-orbit count, not one saddle. For every strictly physical
positive split source at τ=1 all ranks have active roots. The
historical full-support entropy theorem then gives a complete
zero N^{3/2}-scaled signed-pressure limit. This is p=0 (g=1),
not the p=1 genus-three universal problem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem actual_strict_principal_active_card_positive {N k:ℕ}(hk:0<k)(hN:0<N)(θ:Angles)
    (P:principalAngles θ)(U:∀a,θ a<1/2):0<actualActiveOrbitCard N k 1 (phaseFugacity θ):=by
  letI:Nonempty (Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):=actual_strict_principal_phase_has_active hk hN θ P U
  letI:Finite (Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):=
    finite_original_active_Weyl_spectrum N k 1 (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
  exact Nat.card_pos

theorem actual_principal_torus_signed_pressure_limit (k:ℕ)(hk:0<k)(θ:Angles)(P:principalAngles θ)(U:∀a,θ a<1/2):
    Tendsto (fun N:ℕ=>Real.log ‖actualUniversalOddGenusIndex N k 1 (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ) 0‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let Y:=phaseFugacity θ
  have E:=actual_all_genus_active_entropy_subleading k (fun _=>1) (fun _=>Y)
    (fun _=>phaseFugacity_nonzero θ) (fun _=>phaseFugacity_balanced P)
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have pos:=actual_strict_principal_active_card_positive hk hN θ P U
  rw [actual_universal_odd_genus_initial_cardinality,Complex.norm_natCast]
  change Real.log (↑(max 1 (actualActiveOrbitCard N k 1 Y)):ℝ)/((N:ℝ)*Real.sqrt N)=_
  have pos':1≤actualActiveOrbitCard N k 1 Y:=Nat.succ_le_of_lt pos
  rw [max_eq_right pos']
  rfl

#print axioms actual_principal_torus_signed_pressure_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
