import AdS4CFT3.TwistedABJMActualCP45LiteralNormalization
import AdS4CFT3.TwistedABJMActualSplitPhysicalActiveCompactness
/-! # Actual controlled split saddle and archived CP45 literal branch

Replay the definitions of old Baryonic.twist, unshift, fullWindow
and fullLog with old Independent.forceRow/logChi and old canonical
labels, using θ as the original unpermuted physical angles. The
half-flavor shift and actual common center are retained exactly.

Conditional input is the explicit formula-level witness and
absolute coefficient conclusion of the historically checked CP45
full_simplex_selected_index. The proof below transfers that witness
to every true new controlled physical saddle, on every positive rank.
It is a new directly checked finite/limit bridge for the literal
formulas; it does not import the old named CP45 endpoint.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Filter
variable {N k:ℕ}

def cp45LiteralTwist(θ:Fin 4→ℝ)(u:CoeffIndex N):ℂ:=match u with
  | .inl _=>((actualSplitAngleCenter θ/2:ℝ):ℂ)*I
  | .inr _=> -(((actualSplitAngleCenter θ/2:ℝ):ℂ)*I)

def cp45LiteralUnshift(θ:Fin 4→ℝ)(w:CoeffPoint N):CoeffPoint N:=
  fun u=>w u+cp45LiteralTwist θ u

def cp45LiteralPair(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):ℂ:=
  cp45LiteralUnshift θ w (.inr j)-cp45LiteralUnshift θ w (.inl i)

def cp45LiteralWindow(θ:Fin 4→ℝ)(w:CoeffPoint N):Prop:=
  ∀i j:Fin N,-(Real.pi/2)+|θ 0-θ 1|/2< -(cp45LiteralPair θ w i j).im∧
     -(cp45LiteralPair θ w i j).im<Real.pi/2-|θ 2-θ 3|/2

def cp45LiteralForce(θ:Fin 4→ℝ)(w:CoeffPoint N)(u:CoeffIndex N):ℂ:=match u with
  | .inl i=>∑j:Fin N,actualSplitLegacyEdge θ (cp45LiteralPair θ w i j)
  | .inr j=>∑i:Fin N,actualSplitLegacyEdge θ (cp45LiteralPair θ w i j)

def cp45LiteralFullLog(k:ℕ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(u:CoeffIndex N):ℂ:=
  (k:ℂ)*cp45LiteralUnshift θ w u+cp45LiteralForce θ w u-(k:ℂ)*cp45LiteralTwist θ u

theorem cp45_literal_pair_eq(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):
    cp45LiteralPair θ w i j=actualSplitShiftedPair θ w i j:=by
  unfold cp45LiteralPair cp45LiteralUnshift cp45LiteralTwist actualSplitShiftedPair
  push_cast
  ring

theorem cp45_literal_window_iff(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N):
    cp45LiteralWindow θ w ↔ actualSplitCartanStrip θ w:=by
  unfold cp45LiteralWindow actualSplitCartanStrip
  simp only [cp45_literal_pair_eq,actual_split_legacy_window_iff θ Bal]

theorem cp45_literal_full_log_eq(k:ℕ)(θ:Fin 4→ℝ)(w:CoeffPoint N):
    cp45LiteralFullLog k θ w=actualSplitLegacyRows k θ w:=by
  funext u
  unfold cp45LiteralFullLog cp45LiteralUnshift cp45LiteralForce actualSplitLegacyRows
  cases u <;>simp only [cp45_literal_pair_eq,actualLowerUnwrappedBetheRow,actualUpperUnwrappedBetheRow,
    Sum.elim_inl,Sum.elim_inr,lowerTuple,upperTuple,zero_add,add_zero] <;>ring

def cp45LiteralSelectedCoefficient(k:ℕ)(θ:Fin 4→ℝ):ℝ:=
  Real.sqrt (2*(k:ℝ)*(∏a,θ a))/3*(∑a,1/θ a)

theorem actual_cp45_literal_absolute_selected_transfer(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)
    (S:∀m:ℕ,ActualSplitControlledSaddle (m+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    (v:∀m:ℕ,CoeffPoint (m+1))
    (V:∀m,cp45LiteralWindow θ (v m))
    (L:∀m u,cp45LiteralFullLog k θ (v m) u=(actualSplitLegacyLabels (m+1) u:ℂ)*(2*(Real.pi:ℂ)*I))
    (H:Tendsto (fun m:ℕ=>Real.log ‖cp45LiteralHandle k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (v m))‖/(((m+1:ℕ):ℝ)*Real.sqrt ((m+1:ℕ):ℝ)))
      atTop (𝓝 (cp45LiteralSelectedCoefficient k θ))):
    Tendsto (fun m:ℕ=>
      let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ)
        (actualSplitPhysicalRadialPoint (Nat.succ_pos m) (S m)) (S m).δ
      Real.log ‖handleElement k 1 (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))‖/
          (((m+1:ℕ):ℝ)*Real.sqrt ((m+1:ℕ):ℝ)))
      atTop (𝓝 (cp45LiteralSelectedCoefficient k θ)):=by
  apply H.congr
  intro m
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ)
    (actualSplitPhysicalRadialPoint (Nat.succ_pos m) (S m)) (S m).δ
  let Y:=actualPhysicalAngleFugacity θ
  have Par:=actual_split_centered_parameters θ P Bal
  have U:actualSplitCartanStrip θ w:=actual_split_paired_cartan_in_strip k θ _ _ (actual_split_saddle_allowed (S m))
  have T:actualSplitCartanStrip θ (v m):=(cp45_literal_window_iff θ Bal (v m)).mp (V m)
  have R:∀u,actualSplitLegacyRows k θ (v m) u=(actualSplitLegacyLabels (m+1) u:ℂ)*(2*(Real.pi:ℂ)*I):=by
    rw [←cp45_literal_full_log_eq k θ (v m)]
    exact L m
  have W:=actual_split_physical_radial_exact_rows (Nat.succ_pos m) hk Par.1 Par.2 (S m)
  have LL:actualSplitIntegerLabel k 0 θ w (actualTriangularPhaseLabels (m+1)):=
    actual_split_paired_full_labels hk θ P Bal _ _ (actual_split_saddle_allowed (S m)) W.1 W.2
  have A:ActiveOriginalVacuum k 1 Y (actualExpCartanLogPoint w):=
    actual_split_physical_active_of_saddle (Nat.succ_pos m) hk θ P Bal (S m)
  have VR:=actual_split_strip_original_regular θ P Bal (v m) T
  have Yn:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  rw [cp45_literal_handle_eq k 1 Y (actualExpCartanLogPoint (v m)) Yn VR.2.2,
    actual_split_legacy_selected_handle_same θ P Bal hk w (v m) U T LL R A]

#print axioms cp45_literal_window_iff
#print axioms cp45_literal_full_log_eq
#print axioms actual_cp45_literal_absolute_selected_transfer
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
