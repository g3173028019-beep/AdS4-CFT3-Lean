import AdS4CFT3.TwistedABJMActualPreconditionedDeterminantComparison
import AdS4CFT3.TwistedABJMActualLogChartRegularMargin
import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
/-! # Exact normalized physical off-shell handle log modulus

In actual root-log coordinates, at unit fugacities each true four-chiral
factor is Y₀Y₁ times the fourth power of its lower root times the
product of the four normalized letter divisors. Combining with the
actual Cartan-weight denominator gives monomial contributes
2N∑(Re u−Re v). The exact original handle log modulus is then
 twice original det log modulus + this radial monomial
 + Σ over true four-chiral log divisors
 − 2Σ over the ordered same-node vector Weyl log divisors.
Diagonal vector terms are one, not zero. This formula is off shell;
all roots must be genuine matter-regular, same-node distinct, and
the original full determinant nonzero. No angular-only determinant
or approximate factor substitutes for the true handle.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualNormalizedChiralLogSum(Y:Flavors)(l:CoeffPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑a:Fin 4,
    Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖

def actualVectorLogSum(x:Fin N→ℂ):ℝ:=
  ∑i:Fin N,∑j:Fin N,Real.log ‖vectorEntry x i j‖

theorem complex_log_norm_prod {I:Type*}(s:Finset I)(f:I→ℂ)(H:∀i∈s,f i≠0):
    Real.log ‖∏i∈s,f i‖=∑i∈s,Real.log ‖f i‖:=by
  rw [norm_prod,Real.log_prod]
  exact fun i hi=>norm_ne_zero_iff.mpr (H i hi)

theorem four_chiral_normalized_factorization(Y:Flavors)(a b:ℂ)
    (ny:∀q,Y q≠0)(na:a≠0):
    fourChirals Y a b=(Y 0*Y 1)*a^4*(∏q:Fin 4,normalizedMatterFactor Y (b/a) q):=by
  rw [Fin.prod_univ_four]
  change (b-Y 0*a)*(b-Y 1*a)*(a-Y 2*b)*(a-Y 3*b)=
    (Y 0*Y 1)*a^4*((1-(b/a)/Y 0)*(1-(b/a)/Y 1)*(1-Y 2*(b/a))*(1-Y 3*(b/a)))
  field_simp [ny 0,ny 1,na] <;> ring

theorem actual_four_chiral_log_formula(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(i j:Fin N):
    Real.log ‖fourChirals Y (actualExpCartanLogPoint l (.inl i)) (actualExpCartanLogPoint l (.inr j))‖=
      4*(l (.inl i)).re+∑a:Fin 4,Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=by
  let z:=actualExpCartanLogPoint l
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have F:=actual_normalized_matter_factor_nonzero Y t ny TR
  have P:∏a:Fin 4,normalizedMatterFactor Y t a≠0:=prod_ne_zero_iff.mpr (fun a _=>F a)
  change Real.log ‖fourChirals Y (z (.inl i)) (z (.inr j))‖=
    4*(l (.inl i)).re+∑a:Fin 4,Real.log ‖normalizedMatterFactor Y t a‖
  have nz:z (.inl i)≠0:=Complex.exp_ne_zero _
  rw [four_chiral_normalized_factorization Y (z (.inl i)) (z (.inr j)) ny nz]
  have TE:z (.inr j)/z (.inl i)=t:=(actual_log_chart_ratio_eq l (.inl i) (.inr j)).symm
  rw [TE]
  change Real.log ‖Y 0*Y 1*(z (.inl i))^4*(∏a:Fin 4,normalizedMatterFactor Y t a)‖=_
  rw [norm_mul,norm_mul,norm_mul,U 0,U 1,one_mul,one_mul,norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr nz)) (norm_ne_zero_iff.mpr P),Real.log_pow,
    complex_log_norm_prod _ _ (fun a _=>F a)]
  simp [z,actualExpCartanLogPoint,Complex.norm_exp,Real.log_exp]

theorem actual_chiral_numerator_log_expansion(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l):
    Real.log ‖chiralNumerator Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))‖=
      4*(N:ℝ)*(∑i:Fin N,(l (.inl i)).re)+actualNormalizedChiralLogSum Y l:=by
  let z:=actualExpCartanLogPoint l
  have f(i j:Fin N):fourChirals Y (z (.inl i)) (z (.inr j))≠0:=by
    have E:fourChirals Y (z (.inl i)) (z (.inr j))=
        edgeNum Y (lowerTuple z i) (upperTuple z j)*edgeDen Y (lowerTuple z i) (upperTuple z j):=by
      unfold fourChirals edgeNum edgeDen lowerTuple upperTuple;ring
    rw [E]
    exact mul_ne_zero (regular_homogeneous_edge (R.1 i) (R.2.2 i j)).1
      (regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2
  change Real.log ‖∏i:Fin N,∏j:Fin N,fourChirals Y (z (.inl i)) (z (.inr j))‖=_
  rw [complex_log_norm_prod _ _ (fun i _=>prod_ne_zero_iff.mpr (fun j _=>f i j))]
  have G(i:Fin N):Real.log ‖∏j:Fin N,fourChirals Y (z (.inl i)) (z (.inr j))‖=
    ∑j:Fin N,Real.log ‖fourChirals Y (z (.inl i)) (z (.inr j))‖:=
    complex_log_norm_prod _ _ (fun j _=>f i j)
  have T(i j:Fin N):Real.log ‖fourChirals Y (z (.inl i)) (z (.inr j))‖=
      4*(l (.inl i)).re+∑a:Fin 4,Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=
    actual_four_chiral_log_formula U ny l R i j
  simp_rw [G,T]
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum,←mul_sum]
  unfold actualNormalizedChiralLogSum
  ring

theorem actual_log_cartan_weight_expansion(l:CoeffPoint N):
    Real.log ‖cartanWeight (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))‖=
      (N:ℝ)*((∑i:Fin N,(l (.inl i)).re)+(∑j:Fin N,(l (.inr j)).re)):=by
  let z:=actualExpCartanLogPoint l
  change Real.log ‖∏i:Fin N,(z (.inl i)*z (.inr i))^Fintype.card (Fin N)‖=_
  have nz(u:CoeffIndex N):z u≠0:=Complex.exp_ne_zero _
  rw [complex_log_norm_prod _ _ (fun i _=>pow_ne_zero _ (mul_ne_zero (nz (.inl i)) (nz (.inr i))))]
  have T(i:Fin N):Real.log ‖(z (.inl i)*z (.inr i))^Fintype.card (Fin N)‖=
      (N:ℝ)*((l (.inl i)).re+(l (.inr i)).re):=by
    rw [norm_pow,Real.log_pow,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (nz (.inl i)))
       (norm_ne_zero_iff.mpr (nz (.inr i)))]
    simp only [z,actualExpCartanLogPoint,Complex.norm_exp,Real.log_exp,Fintype.card_fin]
  simp_rw [T]
  rw [←mul_sum,Finset.sum_add_distrib]

theorem actual_vector_entry_nonzero(x:Fin N→ℂ)(X:Function.Injective x)(nx:∀i,x i≠0)(i j:Fin N):
    vectorEntry x i j≠0:=by
  by_cases E:j=i
  · simp [vectorEntry,E]
  · rw [vectorEntry,if_neg E]
    intro H
    have D:=sub_eq_zero.mp H
    exact E (X ((div_eq_one_iff_eq (nx i)).mp D.symm))

theorem actual_vector_log_expansion(x:Fin N→ℂ)(X:Function.Injective x)(nx:∀i,x i≠0):
    Real.log ‖vectorWeyl x‖=actualVectorLogSum x:=by
  unfold vectorWeyl actualVectorLogSum
  rw [complex_log_norm_prod _ _ (fun i _=>prod_ne_zero_iff.mpr (fun j _=>actual_vector_entry_nonzero x X nx i j))]
  apply sum_congr rfl
  intro i _
  exact complex_log_norm_prod _ _ (fun j _=>actual_vector_entry_nonzero x X nx i j)

theorem actual_handle_normalized_log_expansion(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(X:actualLogChartDistinct l)
    (DJ:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0):
    Real.log ‖handleElement k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))‖=
      2*Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖+
      2*(N:ℝ)*((∑i:Fin N,(l (.inl i)).re)-(∑j:Fin N,(l (.inr j)).re))+
      actualNormalizedChiralLogSum Y l-
      2*(actualVectorLogSum (lowerTuple (actualExpCartanLogPoint l))+
        actualVectorLogSum (upperTuple (actualExpCartanLogPoint l))):=by
  let z:=actualExpCartanLogPoint l
  let J:=originalJacobian k τ Y (lowerTuple z) (upperTuple z)
  let A:=cartanWeight (lowerTuple z) (upperTuple z)
  let L:=vectorWeyl (lowerTuple z)
  let U':=vectorWeyl (upperTuple z)
  let P:=chiralNumerator Y (lowerTuple z) (upperTuple z)
  have np:P≠0:=actual_chiralNumerator_nonzero R
  have na:A≠0:=prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i)))
  have nl:L≠0:=prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
    (fun j _=>actual_vector_entry_nonzero _ X.1 R.1 i j))
  have nu:U'≠0:=prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
    (fun j _=>actual_vector_entry_nonzero _ X.2 R.2.1 i j))
  have nj:J.det≠0:=DJ
  change Real.log ‖((-1:ℂ)^(Fintype.card (Fin N)^2)*J.det^2*P)/(A*(L*U'))^2‖=_
  rw [norm_div,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,norm_pow]
  rw [Real.log_div (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr nj)) (norm_ne_zero_iff.mpr np))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (mul_ne_zero na (mul_ne_zero nl nu)))),
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr nj)) (norm_ne_zero_iff.mpr np),
    Real.log_pow,Real.log_pow,norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr na) (mul_ne_zero (norm_ne_zero_iff.mpr nl) (norm_ne_zero_iff.mpr nu)),
    Real.log_mul (norm_ne_zero_iff.mpr nl) (norm_ne_zero_iff.mpr nu)]
  rw [show Real.log ‖P‖=_ from actual_chiral_numerator_log_expansion U ny l R,
    show Real.log ‖A‖=_ from actual_log_cartan_weight_expansion l,
    show Real.log ‖L‖=_ from actual_vector_log_expansion _ X.1 R.1,
    show Real.log ‖U'‖=_ from actual_vector_log_expansion _ X.2 R.2.1]
  change _=2*Real.log ‖J.det‖+_+_-_
  norm_num
  ring

#print axioms actual_handle_normalized_log_expansion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
