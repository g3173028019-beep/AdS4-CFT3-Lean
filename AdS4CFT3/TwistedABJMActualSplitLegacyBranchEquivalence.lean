import AdS4CFT3.TwistedABJMActualSplitAllRankBetheExistence
import AdS4CFT3.TwistedABJMActualSplitNaturalAntiCenterPositive
import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights
/-! # Exact old selected branch and new physical split saddle orbit equivalence

The archived independent-flavor branch uses the complementary-angle
parameters α=|θ₀−θ₁|/2, β=|θ₂−θ₃|/2 and logarithm
  log(−(sinh s+i cos β)/(sinh s−i cos α))−πi.
The verified new natural kernel is exactly this logarithm, not just
the same exponential: its phase is in (-2π,0), fixing the principal
log after shifting by πi. The old natural window is literally the
new centered interval. The old canonical integer labels (−i,i−N+1)
are the new triangular labels after simultaneous reversal of both
color indices and the actual common center shift 2πi/k.

This proves physical root orbit and handle equality for every original
active point on that legacy branch. No old asymptotic theorem is
assumed in the finite branch-equivalence proof.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_split_natural_log_legacy_form(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    actualSplitNaturalLogEdge a b s=
      Complex.log (-( (Complex.sinh s+I*(Real.sin b:ℂ))/(Complex.sinh s-I*(Real.sin a:ℂ))))-(Real.pi:ℂ)*I:=by
  let E:=actualSplitNaturalLogEdge a b s
  have H:=actual_split_natural_phase_range a b P s S
  have Ex:Complex.exp (E+(Real.pi:ℂ)*I)=
    -((Complex.sinh s+I*(Real.sin b:ℂ))/(Complex.sinh s-I*(Real.sin a:ℂ))):=by
    rw [Complex.exp_add,Complex.exp_pi_mul_I,show Complex.exp E=_ from actual_split_natural_exp_ratio a b P s S,mul_neg, mul_one]
  have I0:(E+(Real.pi:ℂ)*I).im=E.im+Real.pi:=by simp [Complex.add_im,Complex.mul_im]
  have K:Complex.log (Complex.exp (E+(Real.pi:ℂ)*I))=E+(Real.pi:ℂ)*I:=
    Complex.log_exp (by rw [I0];linarith [H.1]) (by rw [I0];linarith [H.2])
  rw [Ex] at K
  change E=_
  rw [K]
  ring

theorem actual_split_centered_min_old_parameters(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    actualSplitLowerAngle θ=Real.pi/2-|θ 0-θ 1|/2∧
    actualSplitUpperAngle θ=Real.pi/2-|θ 2-θ 3|/2:=by
  unfold actualSplitLowerAngle actualSplitUpperAngle actualSplitAngleCenter
  rw [Fin.sum_univ_four] at Bal
  constructor
  · rcases le_total (θ 0) (θ 1) with H|H
    · rw [min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr H)]
      ring
    · rw [min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr H)]
      ring
  · rcases le_total (θ 2) (θ 3) with H|H
    · rw [min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr H)]
      linarith
    · rw [min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr H)]
      linarith

def actualSplitLegacyEdge(θ:Fin 4→ℝ)(s:ℂ):ℂ:=
  Complex.log (-((Complex.sinh s+(Real.cos (|θ 2-θ 3|/2):ℂ)*I)/
    (Complex.sinh s-(Real.cos (|θ 0-θ 1|/2):ℂ)*I)))-(Real.pi:ℂ)*I

theorem actual_split_legacy_window_iff(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)(s:ℂ):
    actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s↔
      -(Real.pi/2)+|θ 0-θ 1|/2< -s.im∧ -s.im<Real.pi/2-|θ 2-θ 3|/2:=by
  obtain ⟨A,B⟩:=actual_split_centered_min_old_parameters θ Bal
  unfold actualSplitNaturalStrip
  rw [A,B]
  constructor <;>intro X <;>exact ⟨by linarith [X.1,X.2],by linarith [X.1,X.2]⟩

theorem actual_split_legacy_edge_exact(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(s:ℂ)
    (S:actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s):
    actualSplitLegacyEdge θ s=actualSplitNaturalLogEdge (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s:=by
  rw [actual_split_natural_log_legacy_form _ _ (actual_split_centered_parameters θ P Bal).1 s S]
  obtain ⟨A,B⟩:=actual_split_centered_min_old_parameters θ Bal
  rw [A,B,Real.sin_pi_div_two_sub,Real.sin_pi_div_two_sub]
  unfold actualSplitLegacyEdge
  congr 2 <;> ring

def actualSplitLegacyRows(k:ℕ)(θ:Fin 4→ℝ)(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (actualLowerUnwrappedBetheRow k (lowerTuple w) (fun i j=>actualSplitLegacyEdge θ (actualSplitShiftedPair θ w i j)))
    (actualUpperUnwrappedBetheRow k 0 (upperTuple w) (fun i j=>actualSplitLegacyEdge θ (actualSplitShiftedPair θ w i j)))

def actualSplitLegacyLabels(N:ℕ):CoeffIndex N→ℤ:=
  Sum.elim (fun i=> -(i.val:ℤ)) (fun j=> -(j.rev.val:ℤ))

theorem actual_split_legacy_rows_exact(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(k:ℕ)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w):
    actualSplitLegacyRows k θ w=actualSplitCartanRows k 0 θ w:=by
  have H(i j:Fin N):actualSplitLegacyEdge θ (actualSplitShiftedPair θ w i j)=actualSplitCartanEdges θ w i j:=
    actual_split_legacy_edge_exact θ P Bal _ (S i j)
  unfold actualSplitLegacyRows actualSplitCartanRows
  simp_rw [H]

theorem actual_split_legacy_labels_shift(N:ℕ)(u:CoeffIndex N):
    actualSplitLegacyLabels N u=actualPrincipalWeylLabel Fin.revPerm Fin.revPerm (actualTriangularPhaseLabels N) u+1:=by
  cases u with
  | inl i=>
    change -(i.val:ℤ)=(i.rev.val:ℤ)-(N:ℤ)+1
    have H:=actual_paired_rev_val_real i
    have E:(i.rev.val:ℤ)=(N:ℤ)-1-(i.val:ℤ):=by rw [Fin.val_rev];omega
    omega
  | inr j=>
    change -(j.rev.val:ℤ)= -(j.rev.val:ℤ)-1+1
    ring

theorem actual_split_legacy_selected_orbit(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)
    (u v:CoeffPoint N)(U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v)
    (L:actualSplitIntegerLabel k 0 θ u (actualTriangularPhaseLabels N))
    (R:∀i,actualSplitLegacyRows k θ v i=(actualSplitLegacyLabels N i:ℂ)*(2*(Real.pi:ℂ)*I)):
    actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint v) (actualExpCartanLogPoint u):=by
  have M:actualSplitIntegerLabel k 0 θ v (actualSplitLegacyLabels N):=by
    intro i
    rw [←actual_split_legacy_rows_exact θ P Bal k v V]
    exact R i
  exact actual_split_labels_imply_physical_center θ P Bal hk 0 U V L M Fin.revPerm Fin.revPerm 1
    (actual_split_legacy_labels_shift N)

def actualSplitLegacyPhysicalHalf(θ:Fin 4→ℝ):Flavors:=
  fun a=>Complex.exp (I*((θ a/2:ℝ):ℂ))

theorem actual_split_legacy_physical_half_valid(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    PhysicalHalfLift (actualPhysicalAngleFugacity θ) (actualSplitLegacyPhysicalHalf θ):=by
  constructor
  · intro i
    unfold actualSplitLegacyPhysicalHalf actualPhysicalAngleFugacity
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · unfold actualSplitLegacyPhysicalHalf
    rw [←Complex.exp_sum]
    have E: (∑a:Fin 4,I*((θ a/2:ℝ):ℂ))=(Real.pi:ℂ)*I:=by
      simp_rw [Complex.ofReal_div,Complex.ofReal_ofNat,←Finset.mul_sum,←Finset.sum_div,
        ←Complex.ofReal_sum,Bal]
      push_cast
      ring
    rw [E,Complex.exp_pi_mul_I]

theorem actual_split_legacy_center_handle(hk:0<k)(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (z:CoeffPoint N)(V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) z)
    (c:ℂ)(C:c^k=1):
    handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple (actualCenterPoint c z)) (upperTuple (actualCenterPoint c z))=
      handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z):=by
  have nc:c≠0:=by intro E;rw [E,zero_pow hk.ne'] at C;exact zero_ne_one C
  let Y:=actualPhysicalAngleFugacity θ
  let H:=actualSplitLegacyPhysicalHalf θ
  have L:PhysicalHalfLift Y H:=actual_split_legacy_physical_half_valid θ Bal
  have V':ActiveOriginalVacuum k 1 Y (actualCenterPoint c z):=actual_center_active nc C V
  have R(w:CoeffPoint N)(W:ActiveOriginalVacuum k 1 Y w):
      rootRepresentativeWeight 3 universalThreePhysicalFlux k 1 Y H w=
        handleElement k 1 Y (lowerTuple w) (upperTuple w):=by
    exact actual_universal_lifted_term_is_original_handle L w _ _
      (chosenLowerGaugeLift_square w) (chosenUpperGaugeLift_square w) W.1.2.2.1.1 W.1.2.2.1.2.1
  rw [←R _ V',←R _ V]
  exact actual_center_rootRepresentativeWeight nc C 3 universalThreePhysicalFlux universal_three_physical_flux_balanced z
    V.1.2.2.1 V.1.2.2.2


theorem actual_split_legacy_selected_handle_same(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)
    (u v:CoeffPoint N)(U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v)
    (L:actualSplitIntegerLabel k 0 θ u (actualTriangularPhaseLabels N))
    (R:∀i,actualSplitLegacyRows k θ v i=(actualSplitLegacyLabels N i:ℂ)*(2*(Real.pi:ℂ)*I))
    (A:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint u)):
    handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint v)) (upperTuple (actualExpCartanLogPoint v))=
    handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint u)) (upperTuple (actualExpCartanLogPoint u)):=by
  obtain ⟨σ,π,c,C,Lo,Hi⟩:=actual_split_legacy_selected_orbit θ P Bal hk u v U V L R
  let w:=actualPrincipalWeylRelabel σ π u
  let z:=actualExpCartanLogPoint w
  have S:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) z:=actual_split_weyl_active_relabel θ u σ π A
  have E:actualExpCartanLogPoint v=actualCenterPoint c z:=by
    funext s
    cases s with
    | inl i=>exact Lo i
    | inr j=>exact Hi j
  rw [E,actual_split_legacy_center_handle hk θ Bal z S c C]
  change handleElement k 1 (actualPhysicalAngleFugacity θ)
    ((lowerTuple (actualExpCartanLogPoint u))∘σ) ((upperTuple (actualExpCartanLogPoint u))∘π)=_
  exact actual_split_handle_relabel A.1.2.2.2 σ π

theorem actual_split_legacy_selected_pressure_transfer(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)
    (u v:∀N:ℕ,CoeffPoint N)
    (U:∀N,actualSplitCartanStrip θ (u N))(V:∀N,actualSplitCartanStrip θ (v N))
    (L:∀N,actualSplitIntegerLabel k 0 θ (u N) (actualTriangularPhaseLabels N))
    (R:∀N i,actualSplitLegacyRows k θ (v N) i=(actualSplitLegacyLabels N i:ℂ)*(2*(Real.pi:ℂ)*I))
    (A:∀N,ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint (u N)))
    (C:ℝ)(H:Filter.Tendsto (fun N:ℕ=>Real.log ‖handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint (v N))) (upperTuple (actualExpCartanLogPoint (v N)))‖/((N:ℝ)*Real.sqrt N))
      Filter.atTop (𝓝 C)):
    Filter.Tendsto (fun N:ℕ=>Real.log ‖handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint (u N))) (upperTuple (actualExpCartanLogPoint (u N)))‖/((N:ℝ)*Real.sqrt N))
      Filter.atTop (𝓝 C):=by
  apply H.congr
  intro N
  rw [actual_split_legacy_selected_handle_same θ P Bal hk (u N) (v N) (U N) (V N) (L N) (R N) (A N)]

#print axioms actual_split_legacy_edge_exact
#print axioms actual_split_legacy_selected_orbit
#print axioms actual_split_legacy_selected_handle_same
#print axioms actual_split_legacy_selected_pressure_transfer
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
