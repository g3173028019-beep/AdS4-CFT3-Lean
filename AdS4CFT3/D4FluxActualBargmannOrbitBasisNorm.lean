import AdS4CFT3.D4FluxActualBargmannPolynomialGram
import AdS4CFT3.D4FluxActualResidualOrbitProductConstants

/-! # Genuine finite-N orbit-sum Gaussian norms

In the actual invariant polynomial basis, each weighted row
multiset is represented by the sum of all distinct actual
Cartesian monomials in that orbit (coefficient one). Its
Gaussian norm is the number of ordered assignments in the orbit
times the product of factorials of all coordinate exponents.
Repeated rows are counted once per distinct assignment. The
overlap against any true homogeneous invariant polynomial
recovers exactly its orbit coefficient times this positive
norm. These are free diagonal oscillator-model matrix elements.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm
open MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment Label label label_eq_iff label_surjective actualExponent actualExponent_injective actualExponent_permute permute)
open D4FluxActualResidualHilbertSpace (sector representative representative_label toCoeffs orbit_coeff coeff_raw_outside)
open D4FluxActualResidualOrbitProductConstants (orbitBasis orbit_basis_coefficient orbit_basis_output)
open D4FluxActualCartesianBargmannMonomials (factorialNorm factorialNorm_pos)
open D4FluxActualBargmannPolynomialGram (gram actual_gram)
variable {N k d:ℕ} [NeZero k]
def fiber (s:Label N k d):Finset (Assignment N k d):=by
  classical
  exact Finset.univ.filter (fun t=>label t=s)
theorem mem_fiber (s:Label N k d) (t:Assignment N k d):t∈fiber s↔label t=s:=by
  classical
  simp [fiber]
theorem orbit_support (s:Label N k d):
    (orbitBasis s).val.support=(fiber s).image actualExponent:=by
  classical
  ext e
  by_cases H:∃t:Assignment N k d,actualExponent t=e
  · obtain ⟨t,rfl⟩:=H
    rw [mem_support_iff,orbit_basis_coefficient,Finset.mem_image]
    constructor
    · intro E
      have Z:label t=s:=by
        by_contra H
        simp [H] at E
      exact ⟨t,(mem_fiber s t).mpr Z,rfl⟩
    · rintro ⟨u,hu,E⟩
      have R:u=t:=actualExponent_injective E
      subst u
      simp [(mem_fiber s t).mp hu]
  · have E:(orbitBasis s).val.coeff e=0:=coeff_raw_outside _ e H
    simp only [mem_support_iff,E,ne_self_iff_false,Finset.mem_image,false_iff]
    rintro ⟨u,hu,E⟩
    exact H ⟨u,E⟩
theorem factorial_permute (t:Assignment N k d) (π:Equiv.Perm (Fin N)):
    factorialNorm (actualExponent (permute π t))=factorialNorm (actualExponent t):=by
  rw [←actualExponent_permute π t]
  unfold factorialNorm
  let P:=π.prodCongr (Equiv.refl (Fin 4))
  change (∏s:Fin N×Fin 4,(((actualExponent t).mapDomain P) s).factorial)=_
  simp_rw [Finsupp.mapDomain_equiv_apply]
  exact Equiv.prod_comp P.symm (fun s=>((actualExponent t) s).factorial)
theorem same_orbit_factorial (t u:Assignment N k d) (H:label t=label u):
    factorialNorm (actualExponent t)=factorialNorm (actualExponent u):=by
  obtain ⟨π,rfl⟩:=(label_eq_iff t u).mp H
  exact factorial_permute u π
def orbitNorm (s:Label N k d):ℕ:=(fiber s).card*factorialNorm (actualExponent (representative s))
theorem orbitNorm_pos (s:Label N k d):0<orbitNorm s:=by
  apply Nat.mul_pos
  · apply Finset.card_pos.mpr
    exact ⟨representative s,(mem_fiber ..).mpr (representative_label s)⟩
  · exact factorialNorm_pos _
theorem gram_basis_any (s:Label N k d) (F:sector N k d):
    gram (orbitBasis s).val F.val=(orbitNorm s:ℂ)*toCoeffs F s:=by
  classical
  rw [actual_gram,orbit_support,Finset.sum_image]
  · have E (t:Assignment N k d) (ht:t∈fiber s):
        conj ((orbitBasis s).val.coeff (actualExponent t))*F.val.coeff (actualExponent t)*
          (factorialNorm (actualExponent t):ℂ)=
        toCoeffs F s*(factorialNorm (actualExponent (representative s)):ℂ):=by
      have H:label t=s:=(mem_fiber ..).mp ht
      rw [orbit_basis_coefficient,if_pos H,map_one,one_mul]
      have R:label t=label (representative s):=H.trans (representative_label s).symm
      rw [orbit_coeff F t (representative s) R,same_orbit_factorial _ _ R]
      rfl
    calc
      _=∑t∈fiber s,toCoeffs F s*(factorialNorm (actualExponent (representative s)):ℂ):=
        Finset.sum_congr rfl E
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul,orbitNorm,Nat.cast_mul];ring
  · intro t _ u _ E;exact actualExponent_injective E
theorem exact_orbit_gram (s t:Label N k d):
    gram (orbitBasis s).val (orbitBasis t).val=if s=t then (orbitNorm s:ℂ) else 0:=by
  rw [gram_basis_any,orbit_basis_output]
  by_cases H:s=t <;> simp [H]
end AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm
#print axioms AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm.gram_basis_any
#print axioms AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm.exact_orbit_gram
