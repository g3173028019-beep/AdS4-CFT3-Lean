import AdS4CFT3.TwistedABJMActualTripledGenericCompetingActiveSource
import AdS4CFT3.TwistedABJMActualSplitSelectedLiteralPairing
import AdS4CFT3.TwistedABJMActualSplitNaturalPairedPositiveHandle

/-! # Generic activated cyclic competitors themselves have positive signed weight

The true canonical triangular root has an exact literal
conjugate pairing with a common k-th-root compensation.
Its canonical cube-root lifts preserve the pairing after
inverting each sheet label, with a unit (3k)-th compensation.
Thus the lifted actual gauge factor is real, by the actual
anti and independent Weyl invariance, and nonzero at each
activated root. The actual complete signed normalized
four-chiral product of the lift is the cube of its base
product by the exact physical cyclic chiral and Cartan
identities. The base paired natural product is strictly
positive. It follows that the literal original g=3,n=-1
cyclic mixed candidate has positive weight at every actual
activated split source (not just the exactly similar
paired-antipodal locus). This does not force positivity of
other mixed vacua or their sum.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {m κ:ℕ}

theorem actual_tripled_sheet_inversion(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(s:Fin 3):
    ω^(-s).val=conj (ω^s.val):=by
  have U:‖ω‖=1:=hω.norm'_eq_one (by decide)
  have H:ω^2=conj ω:=by
    rw [←Complex.inv_eq_conj U,←one_div]
    apply (eq_div_iff (hω.ne_zero (by decide))).mpr
    rw [←pow_succ]
    exact hω.pow_eq_one
  fin_cases s
  · simp
  · change ω^2=conj (ω^1)
    simpa using H
  · change ω^1=conj (ω^2)
    rw [map_pow,←H,←pow_mul,pow_one]
    have E:ω^4=ω^3*ω:=by ring
    rw [show 2*2=4 by decide,E,hω.pow_eq_one,one_mul]

theorem actual_tripled_pairing_weyl (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(x y:Fin m→ℂ)
    (ell:ℂ)(U:‖ell‖=1)(P:∀i,y i=ell*conj (x i)):
    WeylEquivalent (compensatedAntiPoint ell (actualTripledMixedPoint ω x y))
      (actualTripledMixedPoint ω x y):=by
  let z:=actualTripledMixedPoint ω x y
  let f:Fin m×Fin 3≃Fin (m*3):=finProdFinEquiv
  let e:Equiv.Perm (Fin m×Fin 3):=(Equiv.refl _).prodCongr (Equiv.neg (Fin 3))
  let σ:Equiv.Perm (Fin (m*3)):=f.symm.trans (e.trans f)
  have S:ell*conj ell=1:=by rw [←Complex.inv_eq_conj U,mul_inv_cancel₀ (norm_pos_iff.mp (by rw [U];norm_num))]
  have R(i:Fin m)(s:Fin 3):lowerTuple (compensatedAntiPoint ell z) (f (i,s))=lowerTuple z (f (i,-s)):=by
    change ell*conj (sheet ω (f.symm (f (i,s))).2 (y (f.symm (f (i,s))).1))=
      sheet ω (f.symm (f (i,-s))).2 (x (f.symm (f (i,-s))).1)
    simp only [Equiv.symm_apply_apply,sheet,P,map_mul,Complex.conj_conj,map_pow,←actual_tripled_sheet_inversion ω hω s,S]
    calc
      _=ell*conj ell*(ω^(-s).val*x i):=by ring
      _=_:=by rw [S,one_mul]
  have L(i:Fin m)(s:Fin 3):upperTuple (compensatedAntiPoint ell z) (f (i,s))=upperTuple z (f (i,-s)):=by
    change ell*conj (sheet ω (f.symm (f (i,s))).2 (x (f.symm (f (i,s))).1))=
      sheet ω (f.symm (f (i,-s))).2 (y (f.symm (f (i,-s))).1)
    simp only [Equiv.symm_apply_apply,sheet,P,map_mul,map_pow,←actual_tripled_sheet_inversion ω hω s]
    ring
  refine ⟨σ,σ,?_ ,?_⟩
  · funext i
    have E:=f.apply_symm_apply i
    generalize f.symm i=q at E
    obtain ⟨j,s⟩:=q
    rw [←E]
    change lowerTuple (compensatedAntiPoint ell z) (f (j,s))=lowerTuple z (f (e (f.symm (f (j,s)))))
    rw [Equiv.symm_apply_apply]
    exact R j s
  · funext i
    have E:=f.apply_symm_apply i
    generalize f.symm i=q at E
    obtain ⟨j,s⟩:=q
    rw [←E]
    change upperTuple (compensatedAntiPoint ell z) (f (j,s))=upperTuple z (f (e (f.symm (f (j,s)))))
    rw [Equiv.symm_apply_apply]
    exact L j s

theorem actual_tripled_signed_chiral_power (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)
    (z:CoeffPoint m)(x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    let θ:=actualTripledMixedAngles φ
    let Z:=actualTripledMixedPoint ω x y
    (-1:ℂ)^((m*3)*(m*3))*chiralNumerator (actualPhysicalAngleFugacity θ) (lowerTuple Z) (upperTuple Z)/
      (cartanWeight (lowerTuple Z) (upperTuple Z))^2=
    ((-1:ℂ)^(m*m)*chiralNumerator (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)/
      (cartanWeight (lowerTuple z) (upperTuple z))^2)^3:=by
  dsimp only
  let F:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  let f:Fin (m*3)≃Fin m×Fin 3:=finProdFinEquiv.symm
  let u:=spread (d:=3) ω x
  let v:=spread (d:=3) ω y
  change (-1:ℂ)^((m*3)*(m*3))*chiralNumerator F (u∘f) (v∘f)/(cartanWeight (u∘f) (v∘f))^2=
    ((-1:ℂ)^(m*m)*chiralNumerator (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)/
      (cartanWeight (lowerTuple z) (upperTuple z))^2)^3
  have C:cartanWeight (u∘f) (v∘f)=cartanWeight u v:=by
    simp only [independent_cartan_factorization,Function.comp_apply,Fintype.card_congr f,
      Equiv.prod_comp f u,Equiv.prod_comp f v]
  rw [chiral_independent_order F u v f f,C]
  unfold u v
  rw [genuine_chiral_product hω (by decide),genuine_cartan_product hω,
    show powered 3 F=actualPhysicalAngleFugacity φ from actual_tripled_mixed_powered_fugacities φ,X,Y]
  have SG:(-1:ℂ)^((m*3)*(m*3))=((-1:ℂ)^(m*m))^3:=by
    rw [←pow_mul,show (m*3)*(m*3)=m*m*3+2*(3*m*m) by ring,pow_add,pow_mul]
    norm_num
  rw [SG]
  simp only [div_pow,mul_pow,←pow_mul]

theorem actual_tripled_selected_mixed_positive (hκ:0<κ)(hm:0<m)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (φ:Fin 4→ℝ)(P:actualSplitPhysicalAngles φ)
    (T:actualTripledTransverseDet ω κ φ (actualTripledLogLower (actualSplitSelectedLog hκ hm φ))
      (actualTripledLogUpper (actualSplitSelectedLog hκ hm φ))≠0):
    let w:=actualSplitSelectedLog hκ hm φ
    let Z:=actualTripledMixedPoint ω (actualTripledLogLower w) (actualTripledLogUpper w)
    ∃p:ℝ,0<p∧handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (lowerTuple Z) (upperTuple Z)=(p:ℂ):=by
  dsimp only
  let w:=actualSplitSelectedLog hκ hm φ
  let z:=actualExpCartanLogPoint w
  let x:=actualTripledLogLower w
  let y:=actualTripledLogUpper w
  let Z:=actualTripledMixedPoint ω x y
  let θ:=actualTripledMixedAngles φ
  let Y:=actualPhysicalAngleFugacity θ
  let d:=conj (actualPrincipalLabelShift κ 1)
  let ell:=Complex.exp (d/3)
  obtain ⟨D,E,W⟩:=actual_split_selected_triangular_literal_pair hκ hm φ P
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hκ hm φ P
  obtain ⟨V',NF,NR⟩:=actual_tripled_selected_active_mixed hκ hm ω hω φ P T
  have E':ell^(3*κ)=1:=by
    unfold ell
    rw [pow_mul,←Complex.exp_natCast_mul]
    have Q:(3:ℂ)*(d/3)=d:=by ring
    rw [show ((3:ℕ):ℂ)=(3:ℂ) by norm_num,Q]
    exact E
  have U:‖ell‖=1:=Complex.norm_eq_one_of_pow_eq_one E' (by omega)
  have W'(i:Fin m):y i=ell*conj (x i):=by
    change Complex.exp (w (.inr i)/3)=Complex.exp (d/3)*conj (Complex.exp (w (.inl i)/3))
    rw [show w (.inr i)=conj (w (.inl i))+d from W i,←Complex.exp_conj,←Complex.exp_add]
    congr 1
    simp only [map_div₀,map_ofNat]
    ring
  have WP:=actual_tripled_pairing_weyl ω hω x y ell U W'
  obtain ⟨P',B'⟩:=actual_tripled_mixed_angles_physical φ P.1 P.2
  have Bal:balanced Y:=actual_angle_fugacity_balance θ B'
  have Vanti:=compensated_anti_preserves_active (τ:=1) (by simp) (Complex.exp_ne_zero (d/3))
    (by simpa using E') (actual_angle_fugacity_unit θ) Bal V'
  let G:=physicalGaugeFactor (3*κ) 1 Y Z
  have J:=compensated_anti_physical_gauge_factor (τ:=1) (by simp) (Complex.exp_ne_zero (d/3))
    (by simpa using E') (actual_angle_fugacity_unit θ) Bal Z V'.1.2.2.1 V'.1.2.2.2
  have I:=originalGauge_Weyl_invariant (unit_chemical_ne_zero (actual_angle_fugacity_unit θ)) Bal WP Vanti.1 V'.1
  have Gc:conj G=G:=J.symm.trans I
  obtain ⟨g,hg,J'⟩:=real_nonzero_even_zpow_positive Gc (active_physicalGaugeFactor_nonzero V') 1
  have G2:G^2=(g:ℂ):=by simpa using J'
  obtain ⟨p,hp,P'⟩:=actual_split_paired_chiral_product_positive φ P.1 P.2 w S d D W
  have C:=actual_tripled_signed_chiral_power ω hω φ z x y (actual_tripled_log_lower_power w) (actual_tripled_log_upper_power w)
  rw [P'] at C
  refine ⟨g*p^3,mul_pos hg (pow_pos hp _),?_⟩
  have H:handleElement (3*κ) 1 Y (lowerTuple Z) (upperTuple Z)=G^2*
      ((-1:ℂ)^((m*3)*(m*3))*chiralNumerator Y (lowerTuple Z) (upperTuple Z)/(cartanWeight (lowerTuple Z) (upperTuple Z))^2):=by
    unfold G physicalGaugeFactor handleElement fullDenominator
    simp only [Fintype.card_fin,Nat.pow_two]
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [H,G2,C]
  push_cast
  rfl

#print axioms actual_tripled_selected_mixed_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
