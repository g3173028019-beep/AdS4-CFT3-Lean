import AdS4CFT3.TwistedABJMRankThreeRepeatedLowerTrueRows
import AdS4CFT3.TwistedABJMFiniteChiralRepeatedUpperPoleZero
import AdS4CFT3.TwistedABJMRepeatedSquareUpperScalar
/-! # True rank-three repeated-upper square row coefficients
The remaining upper label duplicates the first square upper
root z. For the genuine regular exterior lower label e set
t=z/ξ_e. The actual derivative of the full upper polynomial,
including the flavor-0 pole and topological fugacity, gives
τ z^k K M(t)=1. The regular exterior lower row gives
(z/t)^k M(t)^2 M(tY₁Y₂)=1. Exact Cartan conservation gives
τ³(Y₀Y₁)^k t^k=1. These are the true coefficients needed for
the dual repeated-square phase obstruction. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

theorem edgeNum_same_scale_upper(Y:Flavors)(z r:ℂ):
    edgeNum Y (z*r) z=z^2*(r-Y 2)*(r-Y 3):=by unfold edgeNum;ring
theorem edgeDen_same_scale_upper(Y:Flavors)(z r:ℂ):
    edgeDen Y (z*r) z=z^2*(Y 0*r-1)*(Y 1*r-1):=by unfold edgeDen;ring

theorem rank_three_repeated_upper_true_K
    {Y:Flavors}(R:SquareFlavorRegular Y){k:ℕ}{τ:ℂ}{ξ:Fin 3→ℂ}{z:ℂ}(nz:z≠0)
    {i h e:Fin 3}(ih:i≠h)(F:(univ\{i,h}:Finset (Fin 3))={e})(ne:ξ e≠0)
    (A:ξ i=Y 2*z)(D:Y 0*ξ h=z)
    (reg:regular Y (z/ξ e))
    (H:(upperRowPolynomial k τ Y ξ).derivative.eval z=0):
    τ*z^k*squareFlavorK Y*matter Y (z/ξ e)=1:=by
  let t:=z/ξ e
  have nt:t≠0:=div_ne_zero nz ne
  have E:=repeated_chiral_upper_row_actual_slope_pole_zero A D H
  simp only [Fintype.card_fin] at E
  obtain ⟨P,Q,ei,eh⟩:=rank_three_erase_pair ih F
  rw [P,Q,prod_pair eh.symm,prod_pair ei.symm] at E
  have I:ξ i=z*Y 2:=by rw [mul_comm];exact A
  have U:ξ h=z*(Y 0)⁻¹:=by
    apply mul_left_cancel₀ (R.ny 0)
    rw [D,mul_comm (Y 0),mul_assoc,inv_mul_cancel₀ (R.ny 0),mul_one]
  have Z:ξ e=z*t⁻¹:=by unfold t;rw [inv_div];field_simp [nz]
  change regular Y t at reg
  have G:τ*z^k*(Y 0*Y 1)^3*Y 2*(Y 2-Y 3)*
      ((Y 0)⁻¹-Y 2)*((Y 0)⁻¹-Y 3)*(t⁻¹-Y 2)*(t⁻¹-Y 3)=
      (Y 1*(Y 0)⁻¹-1)*(Y 0*Y 2-1)*(Y 1*Y 2-1)*(Y 0*t⁻¹-1)*(Y 1*t⁻¹-1):=by
    rw [I,U,Z,edgeNum_same_scale_upper,edgeNum_same_scale_upper,
      edgeDen_same_scale_upper,edgeDen_same_scale_upper] at E
    apply mul_right_cancel₀ (pow_ne_zero 5 nz)
    linear_combination E
  exact repeated_upper_scaled_slope_to_K R nt reg G

theorem rank_three_repeated_upper_cartan_ratio
    {Y:Flavors}{ξ η:Fin 3→ℂ}(nx:∀i,ξ i≠0)
    (L:AlternatingSquareLabels 3)(P:SquareValuePattern Y (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (F:(univ\{L.u,L.v}:Finset (Fin 3))={f})(dup:η f=η L.u)
    {k:ℕ}{τ:ℂ}(det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k):
    τ^3*(Y 0*Y 1)^k*(η L.u/ξ e)^k=1:=by
  rw [rank_three_product_split ξ L.lowerDistinct E,rank_three_product_split η L.upperDistinct F,dup] at det
  have U:η L.u*η L.v=(Y 0*Y 1)*(ξ L.x*ξ L.y):=by rw [P.poleC,P.poleD];ring
  rw [U] at det
  have H:((ξ L.x*ξ L.y)^k)*(ξ e)^k=
    ((ξ L.x*ξ L.y)^k)*(τ^3*(Y 0*Y 1)^k*(η L.u)^k):=by
    simp only [mul_pow] at det ⊢
    linear_combination det
  have A:=mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (nx _) (nx _))) H
  rw [div_pow,←mul_div_assoc,←A,div_self (pow_ne_zero _ (nx _))]

theorem rank_three_repeated_upper_exterior_row
    {Y:Flavors}{ξ η:Fin 3→ℂ}(ne:∀i,ξ i≠0)
    (L:AlternatingSquareLabels 3)(nz:η L.u≠0)(P:SquareValuePattern Y (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(F:(univ\{L.u,L.v}:Finset (Fin 3))={f})
    (dup:η f=η L.u){k:ℕ}(row:lowRow k Y ξ η e=1):
    let z:=η L.u
    let t:=z/ξ e
    (z/t)^k*((matter Y t)^2*matter Y (t*Y 1*Y 2))=1:=by
  let z:=η L.u
  let t:=z/ξ e
  have I:ξ e=z/t:=by
    change ξ e=η L.u/(η L.u/ξ e)
    field_simp [ne e,nz]
  have H:η L.v/ξ e=t*Y 1*Y 2:=by
    unfold t z
    rw [P.poleD,P.zeroA]
    ring
  unfold lowRow at row
  rw [rank_three_product_split _ L.upperDistinct F,dup,H] at row
  change (z/t)^k*((matter Y t)^2*matter Y (t*Y 1*Y 2))=1
  rw [←I]
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using row

#print axioms rank_three_repeated_upper_true_K
#print axioms rank_three_repeated_upper_cartan_ratio
#print axioms rank_three_repeated_upper_exterior_row
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
