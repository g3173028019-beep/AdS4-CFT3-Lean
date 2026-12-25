import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling

/-! # Explicit first scalar–Killing-polarization angular intertwiner

For each actual Cartesian scalar coordinate and a constant
spin polarization η, the Dirac gradient is exactly Γ_i η.
The degree-one harmonic spinor splits into the degree-one
monogenic field x_iη−slash(x)Γ_iη/8 and the normal partner
of the degree-zero monogenic Γ_iη/8. Prove both branches
really occur for any nonzero constant polarization: the
Clifford generators are invertible, and differentiating a
hypothetical vanished upper branch in a different
coordinate gives a nonzero double Clifford product.

This is an actual explicit low-mode angular coupling and
a regression of the general two-term spinor harmonic
split, not a mere dimension equality.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoordinateSpinIntertwiner
open D4FluxRaritaActualPolynomialOps (P F actual dp dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis Ops D slash D_apply slash_apply D_X gamma_square)
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply)
open D4FluxActualDiracLaplacianFischer (lower upper)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def constantField (η:Spin):F:=polarize η 1

theorem constant_injective:Function.Injective constantField:=by
  intro a b H
  funext c s
  have E:=congrArg (fun v:F=>v c s) H
  simp only [constantField,polarize_apply,mul_one] at E
  exact C_injective Axis ℂ E

theorem constant_nonzero {η:Spin} (h:η≠0):constantField η≠0:=by
  intro E
  have Z:constantField (0:Spin)=0:=by
    funext c s
    simp [constantField,polarize_apply]
  have Q:constantField η=constantField 0:=E.trans Z.symm
  exact h (constant_injective Q)

theorem constant_deriv (η:Spin) (j:Axis):actual.deriv j (constantField η)=0:=by
  rw [show actual.deriv j=dp j by rfl]
  funext c s
  simp only [dp_apply,constantField,polarize_apply,mul_one,pderiv_C,Pi.zero_apply]

theorem constant_dirac (η:Spin):D actual (constantField η)=0:=by
  simp [D_apply,constant_deriv]

theorem coordinate_product (η:Spin) (i:Axis):
    polarize η (X i)=actual.X i (constantField η):=by
  funext c s
  change C (η c s)*X i=X i*(C (η c s)*1)
  ring

theorem coordinate_dirac (η:Spin) (i:Axis):
    D actual (polarize η (X i))=actual.Γ i (constantField η):=by
  rw [coordinate_product,D_X,constant_dirac,map_zero,add_zero]

theorem coordinate_lower (η:Spin) (i:Axis):
    lower actual 0 (polarize η (X i))=(1/8:ℂ) • actual.Γ i (constantField η):=by
  rw [lower,coordinate_dirac]
  norm_num

theorem coordinate_upper (η:Spin) (i:Axis):
    upper actual 0 (polarize η (X i))=
      polarize η (X i)-(1/8:ℂ) • slash actual (actual.Γ i (constantField η)):=by
  rw [upper,coordinate_lower,map_smul]

theorem gamma_nonzero {A:Ops F} {f:F} (i:Axis) (h:f≠0):A.Γ i f≠0:=by
  intro E
  have H:=gamma_square A i f
  rw [E,map_zero] at H
  exact h H.symm

theorem lower_nonzero {η:Spin} (h:η≠0) (i:Axis):
    lower actual 0 (polarize η (X i))≠0:=by
  rw [coordinate_lower]
  exact smul_ne_zero (by norm_num) (gamma_nonzero i (constant_nonzero h))

theorem derivative_slash_const {f:F} (h:∀j,actual.deriv j f=0) (j:Axis):
    actual.deriv j (slash actual f)=actual.Γ j f:=by
  rw [slash_apply,map_sum]
  simp only [actual.dX,actual.dΓ,h,map_zero,add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi;simp [Ne.symm hi]
  · simp

theorem upper_nonzero {η:Spin} (h:η≠0) (i:Axis):
    upper actual 0 (polarize η (X i))≠0:=by
  intro E
  obtain ⟨j,hj⟩:=exists_ne i
  have V:∀a,actual.deriv a (actual.Γ i (constantField η))=0:=by
    intro a
    rw [actual.dΓ,constant_deriv,map_zero]
  have Q:=congrArg (actual.deriv j) E
  rw [coordinate_upper,coordinate_product,map_sub,map_smul,actual.dX,if_neg hj,
    constant_deriv,map_zero,add_zero,derivative_slash_const V,map_zero,zero_sub,neg_eq_zero] at Q
  have K:actual.Γ j (actual.Γ i (constantField η))≠0:=
    gamma_nonzero j (gamma_nonzero i (constant_nonzero h))
  exact (smul_ne_zero (by norm_num:(1/8:ℂ)≠0) K) Q

theorem two_nonzero_branches {η:Spin} (h:η≠0) (i:Axis):
    upper actual 0 (polarize η (X i))≠0∧lower actual 0 (polarize η (X i))≠0:=
  ⟨upper_nonzero h i,lower_nonzero h i⟩

end D4FluxActualCoordinateSpinIntertwiner
#print axioms AdS4CFT3.D4FluxActualCoordinateSpinIntertwiner.two_nonzero_branches
