import AdS4CFT3.TwistedABJMFiniteChiralRepeatedRowSlope
import AdS4CFT3.TwistedABJMRepeatedSquareLowerScalar
import AdS4CFT3.TwistedABJMRankThreeSquareExterior
import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
/-! # Genuine rank-three repeated-lower square row coefficients
The rank-three square is written with its first lower root z
duplicated by the exterior lower label e. The exterior upper
label f remains fully regular. The multiplicity derivative of
the actual lower polynomial yields z^k(-K)M(t)=1 at t=η_f/z.
The full regular upper exterior row and the global determinant
equation yield precisely the other two scalar constraints of
the repeated-square phase obstruction. No approximate singular
defect rate, hypothetical root derivative, or arbitrary exterior
coefficient is used. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

theorem rank_three_erase_pair {u v f:Fin 3}(uv:u≠v)
    (E:(univ\{u,v}:Finset (Fin 3))={f}):
    (univ.erase u:Finset (Fin 3))={v,f}∧(univ.erase v:Finset (Fin 3))={u,f}∧
      f≠u∧f≠v:=by
  have F:f∉({u,v}:Finset (Fin 3)):=by
    have H:f∈(univ\{u,v}:Finset (Fin 3)):=by rw [E];simp
    exact (mem_sdiff.mp H).2
  have fu:f≠u:=fun H=>F (by simp [H])
  have fv:f≠v:=fun H=>F (by simp [H])
  refine ⟨?_,?_,fu,fv⟩
  · ext j;rcases rank_three_pair_complement_cases E j with rfl|rfl|rfl <;>
      simp [uv,uv.symm,fu,fu.symm,fv,fv.symm]
  · ext j;rcases rank_three_pair_complement_cases E j with rfl|rfl|rfl <;>
      simp [uv,uv.symm,fu,fu.symm,fv,fv.symm]

theorem edgeNum_same_scale(Y:Flavors)(z r:ℂ):
    edgeNum Y z (z*r)=z^2*(1-Y 2*r)*(1-Y 3*r):=by unfold edgeNum;ring
theorem edgeDen_same_scale(Y:Flavors)(z r:ℂ):
    edgeDen Y z (z*r)=z^2*(Y 0-r)*(Y 1-r):=by unfold edgeDen;ring

theorem rank_three_repeated_lower_true_K
    {Y:Flavors}(R:SquareFlavorRegular Y){k:ℕ}{η:Fin 3→ℂ}{z:ℂ}(nz:z≠0)
    {u v f:Fin 3}(uv:u≠v)(F:(univ\{u,v}:Finset (Fin 3))={f})
    (A:z=Y 2*η u)(D:Y 1*z=η v)
    (reg:regular Y (η f/z))
    (H:(lowerRowPolynomial k Y η).derivative.eval z=0):
    z^k*(-squareFlavorK Y)*matter Y (η f/z)=1:=by
  let t:=η f/z
  have E:=repeated_chiral_lower_row_actual_slope A D H
  simp only [Fintype.card_fin] at E
  obtain ⟨P,Q,fu,fv⟩:=rank_three_erase_pair uv F
  rw [P,Q,prod_pair fv.symm,prod_pair fu.symm] at E
  have U:η u=z*(Y 2)⁻¹:=by
    apply mul_left_cancel₀ (R.ny 2)
    rw [←A,mul_comm (Y 2),mul_assoc,inv_mul_cancel₀ (R.ny 2),mul_one]
  have V:η v=z*Y 1:=by rw [mul_comm];exact D.symm
  have Z:η f=z*t:=by unfold t;field_simp [nz]
  -- Preserve t as the genuine exterior ratio even when rewriting ηf.
  change regular Y t at reg
  have G:z^k*(Y 0*Y 1)^3*(1-Y 3*(Y 2)⁻¹)*(1-Y 2*Y 1)*(1-Y 3*Y 1)*
      (1-Y 2*t)*(1-Y 3*t)=
      Y 1*(Y 0-Y 1)*(Y 0-(Y 2)⁻¹)*(Y 1-(Y 2)⁻¹)*(Y 0-t)*(Y 1-t):=by
    rw [U,V,Z,edgeNum_same_scale,edgeNum_same_scale,edgeDen_same_scale,edgeDen_same_scale] at E
    change z^k*(Y 0*Y 1)^3*(z-Y 3*(z*(Y 2)⁻¹))*
      _=Y 1*(Y 0*z-z*Y 1)*_ at E
    apply mul_right_cancel₀ (pow_ne_zero 5 nz)
    linear_combination E
  exact repeated_lower_scaled_slope_to_K R reg G

theorem rank_three_repeated_lower_cartan_ratio
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:Fin 3→ℂ}(nx:∀i,ξ i≠0)
    (L:AlternatingSquareLabels 3)(P:SquareValuePattern Y (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (F:(univ\{L.u,L.v}:Finset (Fin 3))={f})(dup:ξ e=ξ L.x)
    {k:ℕ}{τ:ℂ}(det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k):
    τ^3*(Y 0*Y 1)^k*(η f/ξ L.x)^k=1:=by
  rw [rank_three_product_split ξ L.lowerDistinct E,rank_three_product_split η L.upperDistinct F,
    dup,P.poleC,P.poleD] at det
  have H:((ξ L.x*ξ L.y)^k)*(ξ L.x)^k=
    ((ξ L.x*ξ L.y)^k)*(τ^3*(Y 0*Y 1)^k*(η f)^k):=by
    simp only [mul_pow] at det ⊢
    linear_combination det
  have A:=mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (nx _) (nx _))) H
  rw [div_pow,←mul_div_assoc,←A,div_self (pow_ne_zero _ (nx _))]

theorem rank_three_repeated_lower_exterior_row
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:Fin 3→ℂ}(nx:∀i,ξ i≠0)
    (L:AlternatingSquareLabels 3)(P:SquareValuePattern Y (ξ L.x) (ξ L.y) (η L.u) (η L.v))
    {e f:Fin 3}(E:(univ\{L.x,L.y}:Finset (Fin 3))={e})
    (dup:ξ e=ξ L.x){k:ℕ}{τ:ℂ}(row:highRow k τ Y ξ η f=1):
    let z:=ξ L.x
    let t:=η f/z
    τ*(z*t)^k*((matter Y t)^2*matter Y (t*Y 0*Y 2))=1:=by
  let z:=ξ L.x
  let t:=η f/z
  have F:η f=z*t:=by
    change η f=ξ L.x*(η f/ξ L.x)
    field_simp [nx L.x]
  have H:η f/ξ L.y=t*Y 0*Y 2:=by
    unfold t z
    field_simp [nx L.x,nx L.y]
    rw [P.zeroA,P.poleC]
    ring
  unfold highRow at row
  rw [rank_three_product_split _ L.lowerDistinct E,dup,H] at row
  change τ*(z*t)^k*((matter Y t)^2*matter Y (t*Y 0*Y 2))=1
  rw [←F]
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using row

#print axioms rank_three_repeated_lower_true_K
#print axioms rank_three_repeated_lower_cartan_ratio
#print axioms rank_three_repeated_lower_exterior_row
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
