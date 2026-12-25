import AdS4CFT3.TwistedABJMGeneralCollisionDegree
/-! # Reciprocal holonomies, exchanged doublets, and the zero-radius boundary
Unlike reciprocal-pair parameter specialization, inversion of *all*
gauge roots corresponds to exchanging the two chiral doublets and
inverting the topological fugacity. This transformation preserves
the physical positive-angle chamber. The original scattering factors
are inverted, so every true row is inverted, and the necessary
positive-degree resonance condition is invariant under the map. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def exchangeDoublets:Equiv.Perm (Fin 4):=
  Equiv.swap 0 2 * Equiv.swap 1 3
def exchanged(Y:Flavors):Flavors:=Y∘exchangeDoublets
@[simp] theorem exchanged_zero(Y:Flavors):exchanged Y 0=Y 2:=rfl
@[simp] theorem exchanged_one(Y:Flavors):exchanged Y 1=Y 3:=rfl
@[simp] theorem exchanged_two(Y:Flavors):exchanged Y 2=Y 0:=rfl
@[simp] theorem exchanged_three(Y:Flavors):exchanged Y 3=Y 1:=rfl

theorem exchanged_balanced {Y:Flavors}(B:balanced Y):balanced (exchanged Y):=by
  unfold balanced at *
  exact (Equiv.prod_comp exchangeDoublets Y).trans B

theorem exchanged_homogeneousLink {Y:Flavors}(B:balanced Y)(x y:ℂ):
    homogeneousLink (exchanged Y) y x=(homogeneousLink Y x y)⁻¹:=by
  have T:Y 0*Y 1*(Y 2*Y 3)=1:=by
    unfold balanced at B;rw [Fin.prod_univ_four] at B;linear_combination B
  have L:edgeNum (exchanged Y) y x=edgeDen Y x y:=by
    simp only [edgeNum,edgeDen,exchanged_two,exchanged_three];ring
  have U:edgeDen (exchanged Y) y x=edgeNum Y x y:=by
    simp only [edgeNum,edgeDen,exchanged_zero,exchanged_one];ring
  unfold homogeneousLink
  rw [L,U,exchanged_zero,exchanged_one,mul_inv_rev,inv_div]
  have nn:Y 0*Y 1≠0:=left_ne_zero_of_mul (show Y 0*Y 1*(Y 2*Y 3)≠0 by rw [T];norm_num)
  have R:Y 2*Y 3=(Y 0*Y 1)⁻¹:=by
    apply mul_left_cancel₀ nn
    rw [T,mul_inv_cancel₀ nn]
  rw [R];ring

theorem exchanged_matter_inverse {Y:Flavors}(B:balanced Y){x y:ℂ}(nx:x≠0)(nz:y≠0):
    matter (exchanged Y) (y⁻¹/x⁻¹)=(matter Y (y/x))⁻¹:=by
  rw [inv_div_inv,←homogeneousLink_is_actual _ nz,exchanged_homogeneousLink B,
    homogeneousLink_is_actual _ nx]

theorem exchanged_original_regular {Y:Flavors}{x y:ℂ}(nx:x≠0)(nz:y≠0)
    (R:regular Y (y/x)):regular (exchanged Y) (y⁻¹/x⁻¹):=by
  rw [inv_div_inv]
  have A(c:ℂ):1-c*(x/y)= -(c-y/x)*(x/y):=by field_simp <;> ring
  have D(c:ℂ):c-x/y= -(1-c*(y/x))*(x/y):=by field_simp <;> ring
  unfold regular numerator denominator at *
  simp only [exchanged_zero,exchanged_one,exchanged_two,exchanged_three,A,D]
  exact ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (left_ne_zero_of_mul R.2)) (div_ne_zero nx nz))
    (mul_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul R.2)) (div_ne_zero nx nz)),
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (left_ne_zero_of_mul R.1)) (div_ne_zero nx nz))
    (mul_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul R.1)) (div_ne_zero nx nz))⟩

theorem exchanged_inverted_solutions {Y:Flavors}(B:balanced Y){k:ℕ}{τ:ℂ}{x y:J→ℂ}
    (R:configurationRegular Y x y)(S:solutions k τ Y x y):
    solutions k τ⁻¹ (exchanged Y) (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)∧
      configurationRegular (exchanged Y) (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹):=by
  have H(i j:J):matter (exchanged Y) ((y j)⁻¹/(x i)⁻¹)=(matter Y (y j/x i))⁻¹:=
    exchanged_matter_inverse B (R.1 i) (R.2.1 j)
  constructor
  · constructor
    · intro i;unfold lowRow
      simp only [H,inv_pow,prod_inv_distrib,←mul_inv]
      exact congrArg Inv.inv (S.1 i) |>.trans inv_one
    · intro j;unfold highRow
      simp only [H,inv_pow,prod_inv_distrib,←mul_inv]
      exact congrArg Inv.inv (S.2 j) |>.trans inv_one
  · exact ⟨fun i=>inv_ne_zero (R.1 i),fun j=>inv_ne_zero (R.2.1 j),
      fun i j=>exchanged_original_regular (R.1 i) (R.2.1 j) (R.2.2 i j)⟩

theorem exchanged_poleFactor(Y:Flavors)(a:Fin 4):
    poleFactor (exchanged Y) a=(poleFactor Y (exchangeDoublets a))⁻¹:=by
  fin_cases a
  · change Y 2=(Y 2)⁻¹⁻¹; simp
  · change Y 3=(Y 3)⁻¹⁻¹; simp
  · rfl
  · rfl

theorem exchanged_exponentValue(Y:Flavors)(e:Fin 4→ℤ):
    exponentValue (exchanged Y) e=(exponentValue Y (e∘exchangeDoublets.symm))⁻¹:=by
  unfold exponentValue
  simp_rw [exchanged_poleFactor,inv_zpow]
  rw [prod_inv_distrib]
  apply congrArg Inv.inv
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    (Equiv.prod_comp exchangeDoublets (fun a=>poleFactor Y a^(e (exchangeDoublets.symm a))))

theorem exchanged_exponentDegree(e:Fin 4→ℤ):
    exponentDegree (e∘exchangeDoublets.symm)=exponentDegree e:=
  Equiv.sum_comp exchangeDoublets.symm e

#print axioms exchanged_inverted_solutions
#print axioms exchanged_exponentValue
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
