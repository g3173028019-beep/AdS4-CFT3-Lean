import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
import AdS4CFT3.D4FluxRaritaCubicFischerSplit

/-! # Actual Fock chirality of the three-term Dirac Fischer primitive

The prior checked algebraic tangency right inverse and
cubic Fischer decomposition use D, normal slash, real
coordinate multiplication, derivatives, and radius².
Check their action on the actual Fock support condition:
D and slash reverse chirality, coordinate multiplication,
derivative and radius² preserve it. Hence the cubic
Fischer pieces of a fixed-output-Weyl polynomial have
chiralities b, !b, b, and all three explicit tangency
preimages have the original chirality b.

This is the actual Fock support input required to use
the new independent scalar-derived monogenic rank in a
genuine transverse kernel rank calculation, without
rebuilding the old spinor-shell dimension proof.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCubicChiralSupport
open D4FluxActualScalarSpinHarmonicCoupling (supported D_chiral slash_chiral)
open D4FluxRaritaActualPolynomialOps (F actual x_apply dp_apply gp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis radius2 radius2_apply)
open D4FluxRaritaCubicFischerSplit (Cpart rest Bpart Apart lift)
open D4FluxRaritaTangencyPreimages (preA preB preC)
set_option backward.isDefEq.respectTransparency false

theorem support_add {b:Bool} {f g:F} (h:supported b f) (k:supported b g):supported b (f+g):=by
  intro c hc s
  simp only [Pi.add_apply,h c hc s,k c hc s,zero_add]
theorem support_sub {b:Bool} {f g:F} (h:supported b f) (k:supported b g):supported b (f-g):=by
  intro c hc s
  simp only [Pi.sub_apply,h c hc s,k c hc s,sub_self]
theorem support_smul {b:Bool} {f:F} (h:supported b f) (r:ℂ):supported b (r • f):=by
  intro c hc s
  simp only [Pi.smul_apply,h c hc s,smul_zero]
theorem support_sum {I:Type*} [Fintype I] (b:Bool) (f:I→F) (h:∀i,supported b (f i)):
    supported b (∑i,f i):=by
  intro c hc s
  simp only [Finset.sum_apply,fun i=>(h i) c hc s,Finset.sum_const_zero]
theorem support_X {b:Bool} {f:F} (h:supported b f) (i:Axis):supported b (actual.X i f):=by
  intro c hc s
  simp only [D4FluxRaritaActualPolynomialOps.actual,x_apply,h c hc s,mul_zero]
theorem support_deriv {b:Bool} {f:F} (h:supported b f) (i:Axis):supported b (actual.deriv i f):=by
  intro c hc s
  simp only [D4FluxRaritaActualPolynomialOps.actual,dp_apply,h c hc s,map_zero]
theorem support_gamma {b:Bool} {f:F} (h:supported b f) (i:Axis):supported (!b) (actual.Γ i f):=by
  intro c hc s
  have E:(!c)≠b:=by cases b <;>cases c <;>simp_all
  simp only [D4FluxRaritaActualPolynomialOps.actual,gp_apply,h (!c) E,mul_zero]
theorem support_radius {b:Bool} {f:F} (h:supported b f):supported b (radius2 actual f):=by
  rw [radius2_apply]
  exact support_sum b _ (fun i=>support_X (support_X h i) i)

theorem C_support {b:Bool} (d:ℂ) {f:F} (h:supported b f):supported b (Cpart actual d f):=by
  have E:=D_chiral (D_chiral h)
  rw [Bool.not_not] at E
  exact support_smul E _
theorem rest_support {b:Bool} (d:ℂ) {f:F} (h:supported b f):supported b (rest actual d f):=
  support_sub h (support_radius (C_support d h))
theorem B_support {b:Bool} (d:ℂ) {f:F} (h:supported b f):supported (!b) (Bpart actual d f):=
  support_smul (D_chiral (rest_support d h)) _
theorem A_support {b:Bool} (d:ℂ) {f:F} (h:supported b f):supported b (Apart actual d f):=by
  have H:=slash_chiral (B_support d h)
  rw [Bool.not_not] at H
  exact support_sub (rest_support d h) H

theorem preA_support {b:Bool} (d:ℂ) {f:F} (h:supported b f) (i:Axis):supported b (preA actual d f i):=
  support_smul (support_deriv h i) _
theorem preB_support {b:Bool} (d:ℂ) {f:F} (h:supported b f) (i:Axis):supported (!b) (preB actual d f i):=
  support_smul (support_sub (support_gamma h i) (support_smul (slash_chiral (support_deriv h i)) _)) _
theorem preC_support {b:Bool} (d:ℂ) {f:F} (h:supported b f) (i:Axis):supported b (preC actual d f i):=by
  have E:=slash_chiral (support_gamma h i)
  rw [Bool.not_not] at E
  exact support_smul (support_sub (support_sub (support_X h i) (support_smul E _))
    (support_smul (support_radius (support_deriv h i)) _)) _

theorem lift_support {b:Bool} (d:ℂ) {f:F} (h:supported b f) (i:Axis):
    supported b (lift actual d f i):=by
  have H:=preB_support d (B_support d h) i
  rw [Bool.not_not] at H
  exact support_add (support_add (preA_support d (A_support d h) i) H)
    (preC_support d (C_support d h) i)

end D4FluxActualCubicChiralSupport
#print axioms AdS4CFT3.D4FluxActualCubicChiralSupport.lift_support
