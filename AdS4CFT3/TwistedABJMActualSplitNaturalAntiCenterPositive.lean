import AdS4CFT3.TwistedABJMActualSplitNaturalPairedPositiveHandle
import AdS4CFT3.TwistedABJMCyclicGaugeRelabelling

/-! # Every true anti-center fixed natural-arc root has positive universal weight

The physical anti-center condition permits independent node
Weyl permutations and a common k-th root center. The exact
global lift orbit theorem turns this into an actual log
common shift with k*d=2πir. Relabel the upper node only so
the two log nodes become literal conjugate pairs with a
single purely imaginary offset. The physical active root
and full original handle are unchanged by true Weyl
invariance. Hence the preceding strict positive universal
handle theorem applies to all of the anti-center fixed
natural arc, including all actual consecutive label roots.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

private def actualSplitOpaqueDecider(X:Type):DecidableEq X:=fun a b=>Classical.propDecidable (a=b)

theorem actual_split_handle_relabel {τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (S:solutions k τ Y x y)(σ π:Equiv.Perm (Fin N)):
    handleElement k τ Y (x∘σ) (y∘π)=handleElement k τ Y x y:=by
  let F(a b:DecidableEq (Fin N)):Prop:=
    @handleElement (Fin N) _ a k τ Y (x∘σ) (y∘π)=@handleElement (Fin N) _ b k τ Y x y
  have E:F (actualSplitOpaqueDecider _) (actualSplitOpaqueDecider _):=both_gauge_orderings_same_handle S σ π
  exact (congrArg₂ F (Subsingleton.elim (actualSplitOpaqueDecider _) _) (Subsingleton.elim (actualSplitOpaqueDecider _) _)).mp E

theorem actual_split_weyl_active_relabel(θ:Fin 4→ℝ)(w:CoeffPoint N)(σ π:Equiv.Perm (Fin N))
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)):
    ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint (actualPrincipalWeylRelabel σ π w)):=by
  let x:=lowerTuple (actualExpCartanLogPoint w)
  let y:=upperTuple (actualExpCartanLogPoint w)
  let Y:=actualPhysicalAngleFugacity θ
  change (Function.Injective (x∘σ)∧Function.Injective (y∘π)∧configurationRegular Y (x∘σ) (y∘π)∧
    solutions k 1 Y (x∘σ) (y∘π))∧handleElement k 1 Y (x∘σ) (y∘π)≠0
  have R:=V.1.2.2.1
  refine ⟨⟨V.1.1.comp σ.injective,V.1.2.1.comp π.injective,
    ⟨fun i=>R.1 (σ i),fun j=>R.2.1 (π j),fun i j=>R.2.2 (σ i) (π j)⟩,
    independent_Bethe_relabel V.1.2.2.2 σ π⟩,?_⟩
  rw [actual_split_handle_relabel V.1.2.2.2 σ π]
  exact V.2

theorem actual_split_anti_center_original_handle_positive(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (hk:0<k)(i0:Fin N)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w))
    (F:actualPrincipalActiveWeylCenterRelated k (compensatedAntiPoint 1 (actualExpCartanLogPoint w))
      (actualExpCartanLogPoint w)):
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=(p:ℂ):=by
  rw [←actual_split_anti_exp] at F
  obtain ⟨σ,π,d,r,R,D⟩:=actual_split_physical_center_has_common_shift θ P Bal hk i0 S
    (actual_split_anti_strip θ w S) F
  have DR:d.re=0:=by
    have A:=congrArg Complex.re R
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,Complex.intCast_re,
      Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,
      zero_add,add_zero,sub_zero] at A
    norm_num at A
    exact A.resolve_left hk.ne'
  have DE:(Complex.exp (conj d))^k=1:=by
    rw [Complex.exp_conj,←map_pow]
    have H:(Complex.exp d)^k=1:=by
      rw [←Complex.exp_natCast_mul,R]
      exact Complex.exp_eq_one_iff.mpr ⟨r,rfl⟩
    rw [H,map_one]
  let v:=actualPrincipalWeylRelabel (Equiv.refl _) σ.symm w
  have T:actualSplitCartanStrip θ v:=actual_split_weyl_strip θ _ _ w S
  have W(i:Fin N):v (.inr i)=conj (v (.inl i))+conj d:=by
    have A:=congrFun D (.inl (σ.symm i))
    change conj (w (.inr (σ.symm i)))=w (.inl (σ (σ.symm i)))+d at A
    rw [Equiv.apply_symm_apply] at A
    have C:=congrArg conj A
    change w (.inr (σ.symm i))=conj (w (.inl i))+conj d
    simpa only [map_add,Complex.conj_conj] using C
  have V':ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint v):=
    actual_split_weyl_active_relabel θ w _ _ V
  obtain ⟨p,hp,H⟩:=actual_split_paired_original_handle_positive θ P Bal B v T (conj d)
    (by simpa only [Complex.conj_re] using DR) DE W V'
  change handleElement k 1 (actualPhysicalAngleFugacity θ)
    ((lowerTuple (actualExpCartanLogPoint w))∘(Equiv.refl (Fin N)))
    ((upperTuple (actualExpCartanLogPoint w))∘σ.symm)=(p:ℂ) at H
  rw [actual_split_handle_relabel V.1.2.2.2 (Equiv.refl _) σ.symm] at H
  exact ⟨p,hp,H⟩

theorem actual_split_contiguous_original_handle_positive(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (hk:0<k)(i0:Fin N)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w))
    (n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k 0 θ w n)(a b:ℤ)(σ π:Equiv.Perm (Fin N))
    (NL:∀i,n (.inl (σ i))=a+(i:ℤ))(NU:∀j,n (.inr (π j))=b+(j:ℤ)):
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=(p:ℂ):=
  actual_split_anti_center_original_handle_positive θ P Bal B hk i0 w S V
    (actual_split_contiguous_label_anti_fixed θ P Bal hk i0 w S n L a b σ π NL NU)

#print axioms actual_split_anti_center_original_handle_positive
#print axioms actual_split_contiguous_original_handle_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
