import AdS4CFT3.TwistedABJMActualEqualPairedSaddleStationarity
import AdS4CFT3.TwistedABJMActualPrincipalExactPhaseCandidate
import AdS4CFT3.TwistedABJMActualPrincipalRadialSupport
/-! # Genuine all-rank active Bethe existence at equal chemical angles

At physical Δ_a=π/2 and τ=1, for every N>0 and k>0, use the
actual controlled finite paired Yang–Yang saddle. Its full radial
and angular stationarity gives every original imaginary and real
logarithmic Bethe row at integer labels n_L=i−N, n_U=−i−1.
The paired physical log variables are
  w_L=x_i+i(−π/k−δ_i/2), w_U=x_i+i(−π/k+δ_i/2).
All true pair angles are strictly inside the original chamber.

Distinct original labels plus the strip imply true Weyl-distinct
exponential roots, and the actual strict physical log Jacobian
determinant implies a nonzero original handle. This is genuine
finite-rank interacting ABJM Bethe existence, not a selected
trial, conditional small residual or continuum saddle ansatz.
It is restricted to equal chemical angles and unit source; no
general split-angle large-N pressure or full signed index follows.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualEqualPairedRadialCartan(x:ActualPairedRealPoint N):ActualRadialPoint N:=Sum.elim x x

def actualEqualPairedAngularCartan(k:ℕ)(δ:ActualPairedRealPoint N):ActualAngularPoint N:=
  Sum.elim (fun i=> -Real.pi/(k:ℝ)-δ i/2) (fun i=> -Real.pi/(k:ℝ)+δ i/2)

def actualEqualPairedCartan(k:ℕ)(x δ:ActualPairedRealPoint N):CoeffPoint N:=
  actualFixedAngularCartanLogPoint (actualEqualPairedRadialCartan x) (actualEqualPairedAngularCartan k δ)

theorem actual_equal_paired_cartan_angle_pair(k:ℕ)(δ:ActualPairedRealPoint N)(i j:Fin N):
    actualFixedAngularPairDifference (actualEqualPairedAngularCartan k δ) i j=actualPairedAngleAvg δ i j:=by
  unfold actualFixedAngularPairDifference actualEqualPairedAngularCartan actualPairedAngleAvg
  simp only [Sum.elim_inl,Sum.elim_inr]
  ring

theorem actual_equal_paired_cartan_radial_pair(x:ActualPairedRealPoint N)(i j:Fin N):
    actualFixedAngleRadialDifference (actualEqualPairedRadialCartan x) i j=actualPairedRadialDiff x i j:=rfl

theorem actual_equal_paired_cartan_allowed(k:ℕ)(δ:ActualPairedRealPoint N)(D:δ∈actualPairedAllowed N):
    actualPhysicalFixedAngularStrip actualEqualPrincipalAngles (actualEqualPairedAngularCartan k δ):=by
  intro i j
  rw [actual_equal_paired_cartan_angle_pair,actual_allowed_angle_strip]
  exact actual_paired_angle_allowed_avg δ D i j

theorem actual_equal_paired_cartan_pair(k:ℕ)(x δ:ActualPairedRealPoint N)(i j:Fin N):
    actualPrincipalPairDifference (actualEqualPairedCartan k x δ) i j=
      actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j):=by
  unfold actualEqualPairedCartan
  rw [actual_fixed_angular_log_pair,actual_equal_paired_cartan_angle_pair,actual_equal_paired_cartan_radial_pair]

theorem actual_equal_paired_cartan_occupancy(k:ℕ)(x δ:ActualPairedRealPoint N)(i j:Fin N):
    actualFixedAngleRadialOccupancy actualEqualPrincipalAngles
      (actualFixedAngularPairDifference (actualEqualPairedAngularCartan k δ)) (actualEqualPairedRadialCartan x) i j=
        actualEqualPairedW x δ i j:=by
  unfold actualFixedAngleRadialOccupancy actualEqualPairedW
  rw [actual_equal_paired_cartan_angle_pair,actual_equal_paired_cartan_radial_pair]

theorem actual_equal_paired_phase_target_lower(hk:0<k)(δ:ActualPairedRealPoint N)(i:Fin N):
    actualPhysicalPhaseTarget k 0 (actualEqualPairedAngularCartan k δ) (actualTriangularPhaseLabels N) (.inl i)=
      ((N:ℝ)+actualPairedEqualLinear k δ i)/2:=by
  unfold actualPhysicalPhaseTarget actualEqualPairedAngularCartan actualTriangularPhaseLabels actualPairedEqualLinear
  simp only [Sum.elim_inl,Int.cast_sub,Int.cast_natCast]
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  field_simp [K,Real.pi_ne_zero] <;>ring

theorem actual_equal_paired_phase_target_upper(hk:0<k)(δ:ActualPairedRealPoint N)(i:Fin N):
    actualPhysicalPhaseTarget k 0 (actualEqualPairedAngularCartan k δ) (actualTriangularPhaseLabels N) (.inr i)=
      (N:ℝ)-actualPhysicalPhaseTarget k 0 (actualEqualPairedAngularCartan k δ) (actualTriangularPhaseLabels N) (.inl i):=by
  rw [actual_equal_paired_phase_target_lower hk δ i]
  unfold actualPhysicalPhaseTarget actualEqualPairedAngularCartan actualTriangularPhaseLabels actualPairedEqualLinear
  simp only [Sum.elim_inr,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one,Complex.zero_im,add_zero]
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  field_simp [K,Real.pi_ne_zero] <;>ring

theorem actual_equal_paired_phase_equations(hk:0<k)(x δ:ActualPairedRealPoint N)(D:δ∈actualPairedAllowed N)
    (G:∀i:Fin N,actualEqualPairedPhaseGradient k x δ i=0):
    actualPhysicalPhaseBalanced k 0 actualEqualPrincipalAngles (actualEqualPairedAngularCartan k δ)
      (actualTriangularPhaseLabels N) (actualEqualPairedRadialCartan x):=by
  apply (actual_fixed_angular_phase_balance_iff_margins k 0 actualEqualPrincipalAngles (actualEqualPairedAngularCartan k δ)
    (actualTriangularPhaseLabels N) (actualEqualPairedRadialCartan x)).mpr
  constructor
  · intro i
    simp_rw [actual_equal_paired_cartan_occupancy,actual_equal_paired_phase_target_lower hk δ i]
    have E:=G i
    unfold actualEqualPairedPhaseGradient at E
    linarith
  · intro j
    simp_rw [actual_equal_paired_cartan_occupancy,actual_equal_paired_W_reciprocal x δ D j,Finset.sum_sub_distrib]
    rw [actual_equal_paired_phase_target_upper hk δ j,actual_equal_paired_phase_target_lower hk δ j]
    have E:=G j
    unfold actualEqualPairedPhaseGradient at E
    simp
    linarith

theorem actual_equal_paired_real_equations(k:ℕ)(x δ:ActualPairedRealPoint N)(D:δ∈actualPairedAllowed N)
    (G:∀i:Fin N,actualEqualPairedRealRow k x δ i=0):
    ∀u,(actualPrincipalAdditiveResidual k 0 actualEqualPrincipalAngles (actualTriangularPhaseLabels N)
      (actualEqualPairedCartan k x δ) u).re=0:=by
  let w:=actualEqualPairedCartan k x δ
  have X1(i:Fin N):(w (.inl i)).re=x i:=by
    unfold w actualEqualPairedCartan actualFixedAngularCartanLogPoint actualEqualPairedRadialCartan actualFixedAngleLogPoint
    simp [Complex.add_re,Complex.mul_re]
  have X2(j:Fin N):(w (.inr j)).re=x j:=by
    unfold w actualEqualPairedCartan actualFixedAngularCartanLogPoint actualEqualPairedRadialCartan actualFixedAngleLogPoint
    simp [Complex.add_re,Complex.mul_re]
  have E(i j:Fin N):(actualPrincipalCartanLogEdges actualEqualPrincipalAngles w i j).re=actualEqualPairedR x δ i j:=by
    unfold actualPrincipalCartanLogEdges actualEqualPairedR actualPrincipalRealMatter
    rw [actual_equal_paired_cartan_pair]
  intro u
  cases u with
  | inl i=>
    change (actualPrincipalAdditiveResidual k 0 actualEqualPrincipalAngles (actualTriangularPhaseLabels N) w (.inl i)).re=0
    rw [actual_principal_additive_lower_real_row k 0 _ _ w i,X1 i]
    simp_rw [E]
    exact G i
  | inr j=>
    change (actualPrincipalAdditiveResidual k 0 actualEqualPrincipalAngles (actualTriangularPhaseLabels N) w (.inr j)).re=0
    rw [actual_principal_additive_upper_real_row k 0 _ _ w j,Complex.zero_re,zero_add,X2 j]
    simp_rw [E,actual_equal_paired_R_symmetric x δ D]
    exact G j

theorem actual_equal_paired_full_label(hk:0<k)(x δ:ActualPairedRealPoint N)(D:δ∈actualPairedAllowed N)
    (P:∀i:Fin N,actualEqualPairedPhaseGradient k x δ i=0)
    (R:∀i:Fin N,actualEqualPairedRealRow k x δ i=0):
    actualPrincipalIntegerLabel k 0 actualEqualPrincipalAngles (actualEqualPairedCartan k x δ) (actualTriangularPhaseLabels N):=by
  apply (actual_principal_additive_residual_zero_iff k 0 actualEqualPrincipalAngles _ _).mp
  funext u
  apply Complex.ext
  · exact actual_equal_paired_real_equations k x δ D R u
  · exact actual_equal_paired_phase_equations hk x δ D P u

theorem actual_principal_distinct_labels_distinct_exponential_roots(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (w:CoeffPoint N)(i0:Fin N)(P:∀a,0<θ a∧θ a<Real.pi)(S:actualPrincipalCartanStrip θ w)
    (n:CoeffIndex N→ℤ)(L:actualPrincipalIntegerLabel k η θ w n)
    (A:Function.Injective (fun i:Fin N=>n (.inl i)))(B:Function.Injective (fun j:Fin N=>n (.inr j))):
    actualLogChartDistinct w:=by
  have E(a b:CoeffIndex N)(H:Complex.exp (w a)=Complex.exp (w b))
      (D:|(w a).im-(w b).im|<2*Real.pi):w a=w b:=by
    apply Complex.ext
    · have X:=congrArg norm H
      rw [Complex.norm_exp,Complex.norm_exp] at X
      exact Real.exp_injective X
    · exact actual_small_log_phase_exp_collision _ _ D H
  have J(a b:CoeffIndex N)(H:actualPrincipalCartanLogRows k η θ w a=actualPrincipalCartanLogRows k η θ w b):n a=n b:=by
    rw [L a,L b] at H
    have K:=congrArg Complex.im H
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at K
    norm_num at K
    exact K
  constructor
  · intro i j H
    change Complex.exp (w (.inl i))=Complex.exp (w (.inl j)) at H
    have P1:=actual_principal_pair_angle_bounded θ w P S i i0
    have P2:=actual_principal_pair_angle_bounded θ w P S j i0
    have D:|(w (.inl i)).im-(w (.inl j)).im|<2*Real.pi:=abs_lt.mpr ⟨by linarith [P2.1,P1.2],by linarith [P2.2,P1.1]⟩
    have X:=E (.inl i) (.inl j) H D
    apply A
    apply J
    change (k:ℂ)*w (.inl i)+∑v:Fin N,actualPrincipalLogEdge θ (w (.inr v)-w (.inl i))=
      (k:ℂ)*w (.inl j)+∑v:Fin N,actualPrincipalLogEdge θ (w (.inr v)-w (.inl j))
    rw [X]
  · intro i j H
    change Complex.exp (w (.inr i))=Complex.exp (w (.inr j)) at H
    have P1:=actual_principal_pair_angle_bounded θ w P S i0 i
    have P2:=actual_principal_pair_angle_bounded θ w P S i0 j
    have D:|(w (.inr i)).im-(w (.inr j)).im|<2*Real.pi:=abs_lt.mpr ⟨by linarith [P1.1,P2.2],by linarith [P1.2,P2.1]⟩
    have X:=E (.inr i) (.inr j) H D
    apply B
    apply J
    change η+((k:ℂ)*w (.inr i)+∑v:Fin N,actualPrincipalLogEdge θ (w (.inr i)-w (.inl v)))=
      η+((k:ℂ)*w (.inr j)+∑v:Fin N,actualPrincipalLogEdge θ (w (.inr j)-w (.inl v)))
    rw [X]

set_option maxHeartbeats 700000 in
theorem actual_equal_angle_all_rank_active_bethe(hk:0<k)(hN:0<N):
    ∃x δ:ActualPairedRealPoint N,actualPairedOdd x∧actualPairedOdd δ∧δ∈actualPairedAllowed N∧
      actualPrincipalIntegerLabel k 0 actualEqualPrincipalAngles (actualEqualPairedCartan k x δ) (actualTriangularPhaseLabels N)∧
      ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity actualEqualPrincipalAngles)
        (actualExpCartanLogPoint (actualEqualPairedCartan k x δ)):=by
  obtain ⟨S⟩:=actual_equal_paired_controlled_saddle_exists hk hN
  have X:=((actual_paired_odd_box_mem _ _).mp S.x_mem).2
  have D:=((actual_paired_odd_box_mem _ _).mp S.δ_mem).2
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  have P:=actual_equal_paired_saddle_radial_stationarity S
  have R:=actual_equal_paired_saddle_angle_stationarity S
  let w:=actualEqualPairedCartan k S.x S.δ
  let n:=actualTriangularPhaseLabels N
  have V:actualPrincipalIntegerLabel k 0 actualEqualPrincipalAngles w n:=actual_equal_paired_full_label hk S.x S.δ A P R
  have W:actualPrincipalCartanStrip actualEqualPrincipalAngles w:=
    actual_fixed_angular_cartan_in_strip _ _ _ (actual_equal_paired_cartan_allowed k S.δ A)
  have Dist:actualLogChartDistinct w:=by
    apply actual_principal_distinct_labels_distinct_exponential_roots k 0 actualEqualPrincipalAngles w ⟨0,hN⟩
      actual_equal_principal_angles_positive W n V
    · intro i j E
      change (i.val:ℤ)-(N:ℤ)=(j.val:ℤ)-(N:ℤ) at E
      exact Fin.ext (by omega)
    · intro i j E
      change -(i.val:ℤ)-1= -(j.val:ℤ)-1 at E
      exact Fin.ext (by omega)
  have Sol:solutions k (Complex.exp 0) (actualPhysicalAngleFugacity actualEqualPrincipalAngles)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)):=
    (actual_principal_vacuum_iff_labels k 0 actualEqualPrincipalAngles w W).mpr ⟨n,V⟩
  have H:=actual_principal_strict_vacuum_active hk 0 actualEqualPrincipalAngles w W Dist Sol
  exact ⟨S.x,S.δ,X,D,A,V,by simpa only [Complex.exp_zero] using H⟩

#print axioms actual_equal_paired_full_label
#print axioms actual_equal_angle_all_rank_active_bethe
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
