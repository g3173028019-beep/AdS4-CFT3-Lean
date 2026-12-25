import AdS4CFT3.TwistedABJMActualSplitNaturalAntiCenterPositive
import AdS4CFT3.TwistedABJMActualPairedMixedArcHandleSign

/-! # Actual mixed/wall anti-center fixed weights: physical torus parity

No globally coherent angular lift is assumed here. A genuine
unit-source active vacuum satisfying the physical anti-center
fixed relation can be node-relabelled into literal anti-pairs
y_i=conj(c)*conj(x_i), c^k=1. Any lower physical log lifts
then define suitable conjugate upper lifts, regardless of
where their other relative phases lie on the torus. The exact
original handle sign is the parity of physical paired diagonal
ratios whose rotated imaginary parts lie outside the interval
(-sin b,sin a). All pairs' denominators and actual Weyl and
Jacobian factors are retained. This class includes physical
mixed/wall roots, not just natural-strip ones.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualSplitAntiDiagonalPhase(θ:Fin 4→ℝ)(e:ℂ)(z:CoeffPoint N)(i:Fin N):ℝ:=
  (Complex.exp (-I*(actualSplitAngleCenter θ:ℂ))*
    (conj e*conj (lowerTuple z i)/lowerTuple z i)).im

theorem actual_split_anti_center_physical_mixed_sign(θ:Fin 4→ℝ)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (hk:0<k)(z:CoeffPoint N)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) z)
    (σ π:Equiv.Perm (Fin N))(e:ℂ)(E:e^k=1)
    (L:∀i,compensatedAntiPoint 1 z (.inl i)=e*z (.inl (σ i)))
    (U:∀j,compensatedAntiPoint 1 z (.inr j)=e*z (.inr (π j))):
    let bad:Finset (Fin N):=Finset.univ.filter (fun i=>
      4*(Real.sin (actualSplitLowerAngle θ)-actualSplitAntiDiagonalPhase θ e z i)*
       (actualSplitAntiDiagonalPhase θ e z i+Real.sin (actualSplitUpperAngle θ))<0)
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)=
      (-1:ℂ)^bad.card*(p:ℂ):=by
  let l(i:Fin N):ℂ:=Complex.log (lowerTuple z i)
  let ell:=conj e
  let d:=Complex.log ell
  have ne:e≠0:=fun H=>by rw [H,zero_pow hk.ne'] at E;exact zero_ne_one E
  have ee:ell≠0:=(map_ne_zero _).mpr ne
  have de:Complex.exp d=ell:=Complex.exp_log ee
  have D:d.re=0:=by
    unfold d
    rw [Complex.log_re]
    have H:‖ell‖=1:=by unfold ell;rw [Complex.norm_conj];exact Complex.norm_eq_one_of_pow_eq_one E hk.ne'
    rw [H,Real.log_one]
  have Ek:(Complex.exp d)^k=1:=by rw [de,show ell^k=conj (e^k) from (map_pow _ _ _).symm,E,map_one]
  have Y(i:Fin N):upperTuple z (σ.symm i)=ell*conj (lowerTuple z i):=by
    have A:=L (σ.symm i)
    change 1*conj (upperTuple z (σ.symm i))=e*lowerTuple z (σ (σ.symm i)) at A
    rw [one_mul,Equiv.apply_symm_apply] at A
    have H:=congrArg conj A
    simpa only [Complex.conj_conj,map_mul] using H
  let u:CoeffPoint N:=fun i=>Complex.log (z i)
  have Zu:actualExpCartanLogPoint u=z:=by
    funext i
    cases i with
    | inl i=>exact Complex.exp_log (V.1.2.2.1.1 i)
    | inr j=>exact Complex.exp_log (V.1.2.2.1.2.1 j)
  let w:CoeffPoint N:=Sum.elim l (fun i=>conj (l i)+d)
  have Z:actualExpCartanLogPoint w=actualExpCartanLogPoint (actualPrincipalWeylRelabel (Equiv.refl _) σ.symm u):=by
    funext i
    cases i with
    | inl i=>rfl
    | inr j=>
      change Complex.exp (conj (l j)+d)=Complex.exp (Complex.log (z (.inr (σ.symm j))))
      rw [Complex.exp_add,Complex.exp_conj,show Complex.exp (l j)=lowerTuple z j from Complex.exp_log (V.1.2.2.1.1 j),
        de,show Complex.exp (Complex.log (z (.inr (σ.symm j))))=upperTuple z (σ.symm j) from Complex.exp_log (V.1.2.2.1.2.1 (σ.symm j)),mul_comm]
      exact (Y j).symm
  have W(i:Fin N):w (.inr i)=conj (w (.inl i))+d:=rfl
  have Vu:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint u):=by rw [Zu];exact V
  have Vw:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w):=by
    rw [Z]
    exact actual_split_weyl_active_relabel θ u (Equiv.refl _) σ.symm Vu
  have H(i:Fin N):Real.sin (actualSplitShiftedPair θ w i i).im=actualSplitAntiDiagonalPhase θ e z i:=by
    let s:=actualSplitShiftedPair θ w i i
    have A:s.re=0:=by
      unfold s actualSplitShiftedPair
      rw [W i]
      simp [Complex.sub_re,Complex.add_re,Complex.mul_re,D]
    have Q:Complex.exp s=Complex.exp (-I*(actualSplitAngleCenter θ:ℂ))*
        (ell*conj (lowerTuple z i)/lowerTuple z i):=by
      unfold s actualSplitShiftedPair
      rw [Complex.exp_sub,Complex.exp_sub]
      change Complex.exp (conj (l i)+d)/Complex.exp (l i)/Complex.exp (I*(actualSplitAngleCenter θ:ℂ))=_
      rw [Complex.exp_add,Complex.exp_conj,show Complex.exp (l i)=lowerTuple z i from Complex.exp_log (V.1.2.2.1.1 i),
        de,neg_mul,Complex.exp_neg]
      ring
    have Im:=congrArg Complex.im Q
    rw [Complex.exp_im,A,Real.exp_zero,one_mul] at Im
    exact Im
  obtain ⟨p,hp,HP⟩:=actual_split_paired_mixed_universal_handle_sign θ Bal B w d D Ek W Vw
  dsimp only at HP ⊢
  refine ⟨p,hp,?_⟩
  have J:(Finset.univ.filter fun i=>
      actualSplitDiagonalChiralReal (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
        (actualSplitShiftedPair θ w i i).im<0)=
    Finset.univ.filter (fun i=>4*(Real.sin (actualSplitLowerAngle θ)-actualSplitAntiDiagonalPhase θ e z i)*
       (actualSplitAntiDiagonalPhase θ e z i+Real.sin (actualSplitUpperAngle θ))<0):=by
    unfold actualSplitDiagonalChiralReal
    simp_rw [H]
  rw [J,Z] at HP
  change handleElement k 1 (actualPhysicalAngleFugacity θ)
    ((lowerTuple (actualExpCartanLogPoint u))∘(Equiv.refl (Fin N)))
    ((upperTuple (actualExpCartanLogPoint u))∘σ.symm)=_ at HP
  rw [actual_split_handle_relabel Vu.1.2.2.2 (Equiv.refl _) σ.symm,Zu] at HP
  exact HP

#print axioms actual_split_anti_center_physical_mixed_sign
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
