import AdS4CFT3.TwistedABJMActualMixedAntiCenterPhysicalParity
import AdS4CFT3.TwistedABJMActualSplitAllRankPositiveOrbit
import AdS4CFT3.TwistedABJMActualNaturalArcLift

/-! # Physical localization of negative anti-center fixed universal handles.

Both coherent physical arcs, not only the forward logarithmic
chart, force every conjugate-paired diagonal quartet to be
positive. A genuinely negative universal handle in an anti-center
fixed orbit thus requires mixed/wall angular occupation and an
odd number of negative original diagonal quartets. A negative
real part for a nonfixed orbit is not subject to this parity
restriction. No assumption about disappearance of these sectors.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem actual_unit_rotated_coherent_diagonal {a b:ℝ}(A:0<a)(A':a≤Real.pi/2)
    (B:0<b)(B':b≤Real.pi/2)(z:ℂ)(U:‖z‖=1)
    (F:(-b<arg z∧arg z<a)∨(-a<arg (-z)∧arg (-z)<b)):
    -Real.sin b<z.im∧z.im<Real.sin a:=by
  rcases F with F|F
  · have E:Real.sin (arg z)=z.im:=by rw [Complex.sin_arg,U,div_one]
    have L:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2)≤ -b by linarith) (F.2.le.trans A') F.1
    have R:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2)≤arg z by linarith [F.1]) A' F.2
    rw [Real.sin_neg,E] at L
    rw [E] at R
    exact ⟨L,R⟩
  · have E:Real.sin (arg (-z))= -z.im:=by rw [Complex.sin_arg,norm_neg,U,div_one,Complex.neg_im]
    have L:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2)≤ -a by linarith) (F.2.le.trans B') F.1
    have R:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2)≤arg (-z) by linarith [F.1]) B' F.2
    rw [Real.sin_neg,E] at L
    rw [E] at R
    constructor <;>linarith

theorem actual_negative_anti_center_requires_mixed_odd {N k:ℕ}(hk:0<k)
    (θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (z:CoeffPoint N)(V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) z)
    (σ π:Equiv.Perm (Fin N))(e:ℂ)(E:e^k=1)
    (L:∀i,compensatedAntiPoint 1 z (.inl i)=e*z (.inl (σ i)))
    (U:∀j,compensatedAntiPoint 1 z (.inr j)=e*z (.inr (π j)))
    (Neg:(handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)).re<0):
    let bad:Finset (Fin N):=Finset.univ.filter (fun i=>
      4*(Real.sin (actualSplitLowerAngle θ)-actualSplitAntiDiagonalPhase θ e z i)*
       (actualSplitAntiDiagonalPhase θ e z i+Real.sin (actualSplitUpperAngle θ))<0)
    Odd bad.card∧
      ¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z∧
      ¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z:=by
  dsimp only
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let bad:Finset (Fin N):=univ.filter (fun i=>
    4*(Real.sin a-actualSplitAntiDiagonalPhase θ e z i)*(actualSplitAntiDiagonalPhase θ e z i+Real.sin b)<0)
  have B:=actual_angle_fugacity_balance θ Bal
  obtain ⟨p,hp,H⟩:=actual_split_anti_center_physical_mixed_sign θ Bal B hk z V σ π e E L U
  change handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)=(-1:ℂ)^bad.card*(p:ℂ) at H
  have O:Odd bad.card:=by
    rcases Nat.even_or_odd bad.card with h|h
    · rw [h.neg_one_pow,one_mul] at H
      rw [H,Complex.ofReal_re] at Neg
      exact (not_lt_of_ge hp.le Neg).elim
    · exact h
  have Par:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  have Ne(i:Fin N):lowerTuple z i≠0:=V.1.2.2.1.1 i
  have En:‖e‖=1:=Complex.norm_eq_one_of_pow_eq_one E hk.ne'
  let q(i:Fin N):ℂ:=actualRotatedRatio d (upperTuple z (σ.symm i)/lowerTuple z i)
  have Q(i:Fin N):upperTuple z (σ.symm i)=conj e*conj (lowerTuple z i):=by
    have J:=L (σ.symm i)
    change 1*conj (upperTuple z (σ.symm i))=e*lowerTuple z (σ (σ.symm i)) at J
    rw [one_mul,Equiv.apply_symm_apply] at J
    have K:=congrArg conj J
    simpa only [Complex.conj_conj,map_mul] using K
  have QI(i:Fin N):(q i).im=actualSplitAntiDiagonalPhase θ e z i:=by
    unfold q actualRotatedRatio actualSplitAntiDiagonalPhase
    rw [Q]
  have QN(i:Fin N):‖q i‖=1:=by
    unfold q actualRotatedRatio
    rw [Q,norm_mul,norm_div,norm_mul,Complex.norm_conj,Complex.norm_conj,En,one_mul,
      div_self (norm_ne_zero_iff.mpr (Ne i)),mul_one,Complex.norm_exp]
    simp
  have Nbad(F:actualForwardPointArc d a b z∨actualReversePointArc d a b z):bad=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have J:((-b<arg (q i)∧arg (q i)<a)∨(-a<arg (-q i)∧arg (-q i)<b)):=by
      rcases F with F|F
      · exact Or.inl (F i (σ.symm i))
      · exact Or.inr (F i (σ.symm i))
    obtain ⟨Lo,Hi⟩:=actual_unit_rotated_coherent_diagonal Par.1 Par.2.1 Par.2.2.1 Par.2.2.2 (q i) (QN i) J
    rw [QI] at Lo Hi
    have P0:0<4*(Real.sin a-actualSplitAntiDiagonalPhase θ e z i)*
       (actualSplitAntiDiagonalPhase θ e z i+Real.sin b):=by
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr Hi)) (by linarith)
    exact (not_lt_of_ge P0.le (mem_filter.mp hi).2)
  refine ⟨O,?_,?_⟩
  · intro F
    have Z:=Nbad (Or.inl F)
    rw [Z,Finset.card_empty] at O
    exact (by decide : ¬Odd (0:ℕ)) O
  · intro R
    have Z:=Nbad (Or.inr R)
    rw [Z,Finset.card_empty] at O
    exact (by decide : ¬Odd (0:ℕ)) O

#print axioms actual_negative_anti_center_requires_mixed_odd
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
