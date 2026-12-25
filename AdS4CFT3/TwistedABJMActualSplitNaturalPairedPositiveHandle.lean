import AdS4CFT3.TwistedABJMActualSplitNaturalUniversalChiral
import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments

/-! # True original universal sign, not just norm pressure

For a physical paired natural-arc Cartan log with common
purely imaginary offset between upper log and conjugate
lower log, the exact compensated node exchange fixes the
point at a physical unit topological source. Hence its
literal original gauge factor is real and nonzero.
The chiral product is strictly positive by diagonal
factors and conjugate offdiagonal pairs. The original
universal genus-three handle is their product with the
gauge factor squared. Consequently each such actual
active root contributes positively at every universal
odd genus 2p+1, without even-flux or odd-genus-window
substitution. This is a true intra-sector phase floor
for paired roots, not an assertion of pairing of all
natural-arc labels or of full-spectrum positivity.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_paired_kernel_product_positive (f:Fin N→Fin N→ℂ)
    (C:∀i j,f j i=conj (f i j))(nz:∀i j,f i j≠0)
    (D:∀i,∃p:ℝ,0<p∧f i i=(p:ℂ)):
    ∃p:ℝ,0<p∧(∏i:Fin N,∏j:Fin N,f i j)=(p:ℂ):=by
  have K(s:Finset (Fin N)):∃p:ℝ,0<p∧(∏i∈s,∏j∈s,f i j)=(p:ℂ):=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert a s na IH=>
      obtain ⟨p,hp,P⟩:=IH
      obtain ⟨q,hq,Q⟩:=D a
      let u:=∏j∈s,f a j
      have nu:u≠0:=prod_ne_zero_iff.mpr fun j _=>nz a j
      have E:(∏i∈s,f i a)=conj u:=by
        unfold u
        rw [map_prod]
        exact prod_congr rfl fun i _=>C a i
      refine ⟨q*p*Complex.normSq u,mul_pos (mul_pos hq hp) (Complex.normSq_pos.mpr nu),?_⟩
      rw [prod_insert na,prod_insert na]
      have T:(∏i∈s,∏j∈insert a s,f i j)=(∏i∈s,f i a)*(∏i∈s,∏j∈s,f i j):=by
        simp_rw [prod_insert na]
        rw [prod_mul_distrib]
      rw [T,Q,E,P]
      change (q:ℂ)*u*(conj u*(p:ℂ))=_
      push_cast
      rw [←Complex.mul_conj]
      ring
  exact K Finset.univ

theorem actual_split_paired_chiral_product_positive (θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (d:ℂ)(R:d.re=0)(W:∀i,w (.inr i)=conj (w (.inl i))+d):
    ∃p:ℝ,0<p∧(-1:ℂ)^(N*N)*chiralNumerator (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))/
      (cartanWeight (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)))^2=(p:ℂ):=by
  rw [actual_split_universal_chiral_physical_product θ Bal w]
  let f(i j:Fin N):ℂ:=actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitShiftedPair θ w i j)
  have E:conj d= -d:=by apply Complex.ext <;> simp [R]
  apply actual_paired_kernel_product_positive f
  · intro i j
    unfold f
    rw [←actual_split_universal_chiral_reflect]
    congr 1
    unfold actualSplitShiftedPair
    rw [W i,W j]
    simp only [map_sub,map_add,map_mul,Complex.conj_conj,Complex.conj_I,Complex.conj_ofReal,E]
    ring
  · intro i j
    exact actual_split_universal_chiral_nonzero _ _ (actual_split_centered_parameters θ P Bal).1 _ (S i j)
  · intro i
    apply actual_split_universal_chiral_diagonal _ _ (actual_split_centered_parameters θ P Bal).1 _ (S i i)
    unfold actualSplitShiftedPair
    rw [W i]
    simp [Complex.sub_re,Complex.add_re,Complex.mul_re,R]

theorem actual_split_paired_point_compensated_fixed (w:CoeffPoint N)(d:ℂ)(R:d.re=0)
    (W:∀i,w (.inr i)=conj (w (.inl i))+d):
    compensatedAntiPoint (Complex.exp d) (actualExpCartanLogPoint w)=actualExpCartanLogPoint w:=by
  have D:conj d= -d:=by apply Complex.ext <;>simp [R]
  funext u
  cases u with
  | inl i=>
    change Complex.exp d*conj (Complex.exp (w (.inr i)))=Complex.exp (w (.inl i))
    rw [W i,←Complex.exp_conj,map_add,Complex.conj_conj,D,←Complex.exp_add]
    congr 1
    ring
  | inr j=>
    change Complex.exp d*conj (Complex.exp (w (.inl j)))=Complex.exp (w (.inr j))
    rw [W j,←Complex.exp_conj,←Complex.exp_add]
    congr 1
    ring

theorem actual_split_paired_original_handle_positive (θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (d:ℂ)(R:d.re=0)(E:(Complex.exp d)^k=1)(W:∀i,w (.inr i)=conj (w (.inl i))+d)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)):
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=(p:ℂ):=by
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  let G:=physicalGaugeFactor k 1 Y z
  have C:=compensated_anti_physical_gauge_factor (τ:=1) (by simp) (Complex.exp_ne_zero d)
    (by simpa using E) (actual_angle_fugacity_unit θ) B z V.1.2.2.1 V.1.2.2.2
  rw [actual_split_paired_point_compensated_fixed w d R W] at C
  have F:conj G=G:=C.symm
  obtain ⟨g,hg,G'⟩:=real_nonzero_even_zpow_positive F (active_physicalGaugeFactor_nonzero V) 1
  have G2:G^2=(g:ℂ):=by simpa using G'
  obtain ⟨p,hp,Q⟩:=actual_split_paired_chiral_product_positive θ P Bal w S d R W
  refine ⟨g*p,mul_pos hg hp,?_⟩
  have H:handleElement k 1 Y (lowerTuple z) (upperTuple z)=G^2*
      ((-1:ℂ)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z)/(cartanWeight (lowerTuple z) (upperTuple z))^2):=by
    unfold G physicalGaugeFactor handleElement fullDenominator
    simp only [Fintype.card_fin,Nat.pow_two]
    simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [H,G2,Q]
  push_cast
  rfl

theorem actual_split_paired_universal_weight_positive (θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity θ) H)
    (w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (d:ℂ)(R:d.re=0)(E:(Complex.exp d)^k=1)(W:∀i,w (.inr i)=conj (w (.inl i))+d)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w))(p:ℕ):
    ∃q:ℝ,0<q∧physicalWeylOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p)
      (rank_one_universal_odd_flux_balanced p) (unit_chemical_ne_zero (actual_angle_fugacity_unit θ)) B H
      (Quotient.mk _ (⟨actualExpCartanLogPoint w,V⟩:ActiveOriginalPoint N k 1 (actualPhysicalAngleFugacity θ)))=(q:ℂ):=by
  obtain ⟨g,hg,G⟩:=actual_split_paired_original_handle_positive θ P Bal B w S d R E W V
  refine ⟨g^p,pow_pos hg _,?_⟩
  rw [actual_universal_odd_genus_Weyl_weight_power]
  change (actualUniversalHandleEigenvalue _ B H (Quotient.mk _ ⟨actualExpCartanLogPoint w,V⟩))^p=_
  rw [actual_universal_handle_eigenvalue_original _ B HL,G]
  push_cast
  rfl

#print axioms actual_split_paired_original_handle_positive
#print axioms actual_split_paired_universal_weight_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
