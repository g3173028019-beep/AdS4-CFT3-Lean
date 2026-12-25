import AdS4CFT3.TwistedABJMCyclicRelativeDeterminantCharge
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorDecomposition
/-! # Actual determinant label constrains the genuine center stabilizer

The set-level cyclic product theorem is applied to the actual
original simple nonzero Cartan eigenvalues. A physical Weyl
orbit fixed by a primitive dth-root center rotation has closed
unordered spectra in both nodes, hence descends exactly to level
κ=k/d; its normalized actual determinant label has order dividing
κ. Thus any primitive order-k determinant-charge sector has
trivial diagonal center stabilizer and exactly k distinct
equal-weight center copies, even when gcd(N,k)>1. This restricts
where cyclic competitors can occur; it makes no claim that a
primitive sector is occupied or dominant. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

def actualLowerSpectrum(z:CoeffPoint N):Finset ℂ:=univ.image (lowerTuple z)
def actualUpperSpectrum(z:CoeffPoint N):Finset ℂ:=univ.image (upperTuple z)

theorem actual_spectrum_lower_nozero{z:CoeffPoint N}(R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    noZero (actualLowerSpectrum z):=by
  intro x hx
  obtain ⟨i,_,rfl⟩:=mem_image.mp hx
  exact R.1 i

theorem actual_spectrum_upper_nozero{z:CoeffPoint N}(R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    noZero (actualUpperSpectrum z):=by
  intro x hx
  obtain ⟨j,_,rfl⟩:=mem_image.mp hx
  exact R.2.1 j

theorem actual_spectrum_card_lower{z:CoeffPoint N}(X:Function.Injective (lowerTuple z)):
    (actualLowerSpectrum z).card=N:=by
  unfold actualLowerSpectrum
  rw [card_image_of_injective _ X,card_univ,Fintype.card_fin]

theorem actual_spectrum_card_upper{z:CoeffPoint N}(X:Function.Injective (upperTuple z)):
    (actualUpperSpectrum z).card=N:=by
  unfold actualUpperSpectrum
  rw [card_image_of_injective _ X,card_univ,Fintype.card_fin]

theorem actual_spectrum_rows {z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    setRows k τ Y (actualLowerSpectrum z) (actualUpperSpectrum z):=by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    unfold actualUpperSpectrum
    rw [prod_image (fun _ _ _ _ E=>V.2.1 E)]
    exact V.2.2.2.1 i
  · intro y hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    unfold actualLowerSpectrum
    rw [prod_image (fun _ _ _ _ E=>V.1 E)]
    exact V.2.2.2.2 j

theorem actual_spectrum_relative_det {z:CoeffPoint N}(X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z)):
    unorderedRelativeDeterminant (actualLowerSpectrum z) (actualUpperSpectrum z)=actualRelativeCartanDet z:=by
  unfold unorderedRelativeDeterminant actualRelativeCartanDet actualLowerSpectrum actualUpperSpectrum
  rw [prod_image (fun _ _ _ _ E=>Z E),prod_image (fun _ _ _ _ E=>X E)]

theorem actual_spectrum_center_closure(c:ℂ){z:CoeffPoint N}(E:WeylEquivalent (actualCenterPoint c z) z):
    rotationClosed c (actualLowerSpectrum z)∧rotationClosed c (actualUpperSpectrum z):=by
  obtain ⟨ex,ey,X,Z⟩:=E
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact mem_image.mpr ⟨ex i,mem_univ _,(congrFun X i).symm⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨ey j,mem_univ _,(congrFun Z j).symm⟩

theorem actual_cyclic_center_fixed_det_lower_order {d κ:ℕ}{ω:ℂ}(h:IsPrimitiveRoot ω d)(hd:0<d)
    (K:k=d*κ)(A:a^k=τ)(o:Quotient (activeWeylSetoid N k τ Y))
    (F:actualCenterOrbit (h.ne_zero hd.ne') (show ω^k=1 by rw [K,pow_mul,h.pow_eq_one,one_pow]) o=o):
    (actualNormalizedRelativeDet a o)^κ=1:=by
  revert F
  refine Quotient.inductionOn o ?_
  intro z F
  have E:WeylEquivalent (actualCenterPoint ω z.val) z.val:=
    (activeWeylSetoid_is_original_permutation _ _).mp (Quotient.exact F)
  obtain ⟨CU,CV⟩:=actual_spectrum_center_closure ω E
  have X:=actual_spectrum_card_lower z.property.1.1
  have Z:=actual_spectrum_card_upper z.property.1.2.1
  have A':a^(d*κ)=τ:=by rw [←K];exact A
  have S':setRows (d*κ) τ Y (actualLowerSpectrum z.val) (actualUpperSpectrum z.val):=by
    rw [←K]
    exact actual_spectrum_rows z.property.1
  have Q:=actual_cyclic_unordered_charge_lower_order h hd A' (actualLowerSpectrum z.val) (actualUpperSpectrum z.val)
    (actual_spectrum_lower_nozero z.property.1.2.2.1) (actual_spectrum_upper_nozero z.property.1.2.2.1)
    CU CV (X.trans Z.symm) S' 
  rw [X,actual_spectrum_relative_det z.property.1.1 z.property.1.2.1] at Q
  exact Q

theorem actual_center_fixed_requires_det_smaller_order(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(b:rootsOfUnity k ℂ)(F:b•o=o):
    (actualNormalizedRelativeDet a o)^(k/orderOf (b.val:ℂ))=1:=by
  let ω:ℂ:=b.val
  let d:=orderOf ω
  have h:IsPrimitiveRoot ω d:=IsPrimitiveRoot.orderOf ω
  have hd:0<d:=Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (actual_center_root_phase b)) hk
  have D:d∣k:=orderOf_dvd_of_pow_eq_one (actual_center_root_phase b)
  obtain ⟨κ,K⟩:=D
  have E:k/d=κ:=by rw [K,Nat.mul_div_cancel_left κ hd]
  rw [show k/orderOf (b.val:ℂ)=κ from E]
  exact actual_cyclic_center_fixed_det_lower_order h hd K A o F

theorem actual_primitive_det_center_fixed_trivial(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(P:IsPrimitiveRoot (actualNormalizedRelativeDet a o) k)
    (b:rootsOfUnity k ℂ)(F:b•o=o):b=1:=by
  let d:=orderOf (b.val:ℂ)
  have hd:0<d:=Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (actual_center_root_phase b)) hk
  have H:=actual_center_fixed_requires_det_smaller_order hk A o b F
  have D:k∣k/d:=P.dvd_of_pow_eq_one _ H
  have E:d∣k:=orderOf_dvd_of_pow_eq_one (actual_center_root_phase b)
  have positive:0<k/d:=Nat.div_pos (Nat.le_of_dvd hk E) hd
  have lle:k≤k/d:=Nat.le_of_dvd positive D
  have Q:d*(k/d)=k:=Nat.mul_div_cancel' E
  have done:d=1:=by
    by_contra nd
    have dd:1<d:=by omega
    have zz:d*(k/d)>k/d:=by nlinarith
    omega
  apply Subtype.ext
  apply Units.ext
  exact orderOf_eq_one_iff.mp done

theorem actual_primitive_det_center_free(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(P:IsPrimitiveRoot (actualNormalizedRelativeDet a o) k):
    Function.Injective (fun b:rootsOfUnity k ℂ=>b•o):=by
  intro b c eq
  change b•o=c•o at eq
  have on:(c⁻¹*b)•o=o:=by rw [mul_smul,eq,←mul_smul,inv_mul_cancel,one_smul]
  have one:=actual_primitive_det_center_fixed_trivial hk A o P (c⁻¹*b) on
  have E:=congrArg (fun x:rootsOfUnity k ℂ=>c*x) one
  simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_one] using E

def actualPrimitiveDetCenterBlockEquiv(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(P:IsPrimitiveRoot (actualNormalizedRelativeDet a o) k):
    rootsOfUnity k ℂ≃MulAction.orbit (rootsOfUnity k ℂ) o:=
  Equiv.ofBijective (fun b=>⟨b•o,MulAction.mem_orbit o b⟩)
    ⟨fun _ _ h=>actual_primitive_det_center_free hk A o P (congrArg Subtype.val h),
      fun ⟨p,⟨b,h⟩⟩=>⟨b,Subtype.ext h⟩⟩

theorem actual_primitive_det_center_block_count(hk:0<k)(A:a^k=τ)
    (o:Quotient (activeWeylSetoid N k τ Y))(P:IsPrimitiveRoot (actualNormalizedRelativeDet a o) k):
    Nat.card (MulAction.orbit (rootsOfUnity k ℂ) o)=k:=by
  rw [←Nat.card_congr (actualPrimitiveDetCenterBlockEquiv hk A o P)]
  letI:NeZero k:=⟨hk.ne'⟩
  exact Complex.card_rootsOfUnity k

#print axioms actual_cyclic_center_fixed_det_lower_order
#print axioms actual_center_fixed_requires_det_smaller_order
#print axioms actual_primitive_det_center_block_count

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
