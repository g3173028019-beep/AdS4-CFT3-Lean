import AdS4CFT3.TwistedABJMActualSplitNaturalPairedPositiveHandle

/-! # Literal universal handle sign in the anti-paired mixed and wall sectors

Unlike the strict natural-arc positivity theorem, this result
allows every offdiagonal physical ratio in any regular angular
region, including the genuinely mixed class and angular walls.
An anti-paired physical root has centered s_ji=-conj s_ij, hence
the actual signed chiral Q_ji=conj Q_ij globally. The offdiagonal
matrix product is a strictly positive factor. On each diagonal
s_ii is purely imaginary, and its exact signed contribution
is 4(sin a−sin(s_ii.im))(sin(s_ii.im)+sin b).
Actual regularity prevents zero. The original real gauge
square and all offdiagonal chiral factors cannot change the
sign. This reduces the true g=3,n_a=-1 weight sign to a
finite diagonal parity test, even if the full vacuum is not
in either coherent angular arc.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_paired_kernel_diagonal_factor(f:Fin N→Fin N→ℂ)
    (C:∀i j,f j i=conj (f i j))(nz:∀i j,f i j≠0):
    ∃p:ℝ,0<p∧(∏i:Fin N,∏j:Fin N,f i j)=(p:ℂ)*∏i:Fin N,f i i:=by
  have K(s:Finset (Fin N)):∃p:ℝ,0<p∧(∏i∈s,∏j∈s,f i j)=(p:ℂ)*∏i∈s,f i i:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert a s na IH=>
      obtain ⟨p,hp,P⟩:=IH
      let u:=∏j∈s,f a j
      have nu:u≠0:=prod_ne_zero_iff.mpr fun j _=>nz a j
      have E:(∏i∈s,f i a)=conj u:=by
        unfold u
        rw [map_prod]
        exact prod_congr rfl fun i _=>C a i
      refine ⟨p*Complex.normSq u,mul_pos hp (Complex.normSq_pos.mpr nu),?_⟩
      rw [prod_insert na,prod_insert na, prod_insert na]
      have T:(∏i∈s,∏j∈insert a s,f i j)=(∏i∈s,f i a)*(∏i∈s,∏j∈s,f i j):=by
        simp_rw [prod_insert na]
        rw [prod_mul_distrib]
      rw [T,E,P]
      change f a a*u*(conj u*((p:ℂ)*∏i∈s,f i i))=_
      push_cast
      rw [←Complex.mul_conj]
      ring
  exact K Finset.univ

def actualSplitDiagonalChiralReal(a b u:ℝ):ℝ:=
  4*(Real.sin a-Real.sin u)*(Real.sin u+Real.sin b)

theorem actual_split_universal_chiral_imaginary(a b:ℝ)(s:ℂ)(R:s.re=0):
    actualSplitUniversalChiral a b s=(actualSplitDiagonalChiralReal a b s.im:ℂ):=by
  have E:s=(s.im:ℂ)*I:=by apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,R]
  unfold actualSplitUniversalChiral actualSplitDiagonalChiralReal
  rw [show Complex.sinh s=I*(Real.sin s.im:ℂ) by rw [E,Complex.sinh_mul_I];simp [mul_comm]]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat]
  calc
    _=4*(I*I)*((Real.sin s.im:ℂ)-(Real.sin a:ℂ))*((Real.sin s.im:ℂ)+(Real.sin b:ℂ)):=by ring
    _=_:=by rw [Complex.I_mul_I];ring

theorem actual_split_chiral_nonzero_physical(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (w:CoeffPoint N)(V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)):
    ∀i j,actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitShiftedPair θ w i j)≠0:=by
  let x:=lowerTuple (actualExpCartanLogPoint w)
  let y:=upperTuple (actualExpCartanLogPoint w)
  let Y:=actualPhysicalAngleFugacity θ
  have A:chiralNumerator Y x y≠0:=actual_chiralNumerator_nonzero V.1.2.2.1
  have B:cartanWeight x y≠0:=by
    unfold cartanWeight
    exact prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (mul_ne_zero (V.1.2.2.1.1 i) (V.1.2.2.1.2.1 i))
  have H:(∏i:Fin N,∏j:Fin N,actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitShiftedPair θ w i j))≠0:=by
    rw [←actual_split_universal_chiral_physical_product θ Bal w]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) A) (pow_ne_zero _ B)
  exact fun i j=>prod_ne_zero_iff.mp (prod_ne_zero_iff.mp H i (mem_univ i)) j (mem_univ j)

theorem actual_split_paired_mixed_universal_handle_factor(θ:Fin 4→ℝ)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (w:CoeffPoint N)(d:ℂ)(R:d.re=0)(E:(Complex.exp d)^k=1)(W:∀i,w (.inr i)=conj (w (.inl i))+d)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)):
    (∀i,actualSplitDiagonalChiralReal (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitShiftedPair θ w i i).im≠0)∧
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=
      (p:ℂ)*∏i:Fin N,(actualSplitDiagonalChiralReal (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
        (actualSplitShiftedPair θ w i i).im:ℂ):=by
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let sc (i j:Fin N):ℂ:=actualSplitShiftedPair θ w i j
  let f(i j:Fin N):ℂ:=actualSplitUniversalChiral a b (sc i j)
  let h(i:Fin N):ℝ:=actualSplitDiagonalChiralReal a b (sc i i).im
  have D:conj d= -d:=by apply Complex.ext <;>simp [R]
  have refl (i j:Fin N):f j i=conj (f i j):=by
    unfold f sc
    rw [←actual_split_universal_chiral_reflect]
    congr 1
    unfold actualSplitShiftedPair
    rw [W i,W j]
    simp only [map_sub,map_add,map_mul,Complex.conj_conj,Complex.conj_I,Complex.conj_ofReal,D]
    ring
  have nz:∀i j,f i j≠0:=actual_split_chiral_nonzero_physical θ Bal w V
  have Q (i:Fin N):f i i=(h i:ℂ):=by
    apply actual_split_universal_chiral_imaginary
    unfold sc actualSplitShiftedPair
    rw [W i]
    simp [Complex.sub_re,Complex.add_re,Complex.mul_re,R]
  refine ⟨fun i L=>nz i i (by change h i=0 at L;rw [Q i,L,Complex.ofReal_zero]),?_⟩
  obtain ⟨p,hp,P⟩:=actual_paired_kernel_diagonal_factor f refl nz
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  let G:=physicalGaugeFactor k 1 Y z
  have J:=compensated_anti_physical_gauge_factor (τ:=1) (by simp) (Complex.exp_ne_zero d)
    (by simpa using E) (actual_angle_fugacity_unit θ) B z V.1.2.2.1 V.1.2.2.2
  rw [actual_split_paired_point_compensated_fixed w d R W] at J
  have F:conj G=G:=J.symm
  obtain ⟨g,hg,G'⟩:=real_nonzero_even_zpow_positive F (active_physicalGaugeFactor_nonzero V) 1
  have G2:G^2=(g:ℂ):=by simpa using G'
  refine ⟨g*p,mul_pos hg hp,?_⟩
  have H:handleElement k 1 Y (lowerTuple z) (upperTuple z)=G^2*
      ((-1:ℂ)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z)/(cartanWeight (lowerTuple z) (upperTuple z))^2):=by
    unfold G physicalGaugeFactor handleElement fullDenominator
    simp only [Fintype.card_fin,Nat.pow_two]
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [H,G2,actual_split_universal_chiral_physical_product θ Bal w]
  change (g:ℂ)*(∏i:Fin N,∏j:Fin N,f i j)= ((g*p:ℝ):ℂ)*(∏i:Fin N,(h i:ℂ))
  rw [P]
  simp_rw [Q]
  push_cast
  ring

theorem actual_split_paired_mixed_universal_handle_sign(θ:Fin 4→ℝ)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(B:balanced (actualPhysicalAngleFugacity θ))
    (w:CoeffPoint N)(d:ℂ)(R:d.re=0)(E:(Complex.exp d)^k=1)(W:∀i,w (.inr i)=conj (w (.inl i))+d)
    (V:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)):
    let bad:Finset (Fin N):=Finset.univ.filter fun i=>
      actualSplitDiagonalChiralReal (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
        (actualSplitShiftedPair θ w i i).im<0
    ∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=
      (-1:ℂ)^bad.card*(p:ℂ):=by
  dsimp only
  let h(i:Fin N):ℝ:=actualSplitDiagonalChiralReal (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
    (actualSplitShiftedPair θ w i i).im
  obtain ⟨nz,p,hp,P⟩:=actual_split_paired_mixed_universal_handle_factor θ Bal B w d R E W V
  refine ⟨p*∏i:Fin N,|h i|,mul_pos hp (prod_pos fun i _=>abs_pos.mpr (nz i)),?_⟩
  have J(i:Fin N):(h i:ℂ)=(if h i<0 then (-1:ℂ) else 1)*(|h i|:ℝ):=by
    by_cases H:h i<0
    · rw [if_pos H,abs_of_neg H,Complex.ofReal_neg,neg_one_mul,neg_neg]
    · rw [if_neg H,abs_of_nonneg (le_of_not_gt H),one_mul]
  rw [P]
  change (p:ℂ)*(∏i:Fin N,(h i:ℂ))=(-1:ℂ)^((Finset.univ.filter fun i=>h i<0).card)*
    ((p*∏i:Fin N,|h i|:ℝ):ℂ)
  simp_rw [J]
  rw [prod_mul_distrib,Finset.prod_ite,prod_const,prod_const_one,mul_one]
  push_cast
  ring

#print axioms actual_split_paired_mixed_universal_handle_sign
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
