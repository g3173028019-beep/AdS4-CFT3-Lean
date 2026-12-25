import AdS4CFT3.TwistedABJMRankThreePureWeylBothRemaindersConverseCore
/-! # Original full quotient node mirror, including repeated roots

For τ=1, invert all four nonzero balanced chemical fugacities
and exchange the two gauge nodes. This preserves the actual
monic quotient zero equations even at repeated characteristic
roots: the two entire cleared row polynomials are exchanged
up to the same nonzero scalar (Y₀Y₁)^(-N), preserving their
full characteristic divisibilities and physical matter regularity.
This is stronger than pointwise rational Bethe-row mirror
symmetry and does not impose Weyl distinctness. It will allow
a proved repeated-lower boundary exclusion to be transferred
to the corresponding repeated-upper branch without discarding
root multiplicities. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{Y:Flavors}

def quotientInverseFlavor(Y:Flavors):Flavors:=fun i=>(Y i)⁻¹

def quotientNodeSwap(z:CoeffPoint N):CoeffPoint N:=joinTuples (upperTuple z) (lowerTuple z)

theorem quotient_inverse_flavor_nonzero(ny:∀a,Y a≠0):∀a,quotientInverseFlavor Y a≠0:=
  fun a=>inv_ne_zero (ny a)

theorem quotient_inverse_flavor_balanced(B:balanced Y):balanced (quotientInverseFlavor Y):=by
  unfold balanced quotientInverseFlavor
  rw [prod_inv_distrib,B,inv_one]

theorem quotient_inverse_flavor_edge_num(ny:∀a,Y a≠0)(x y:ℂ):
    edgeNum (quotientInverseFlavor Y) y x=edgeNum Y x y/(Y 2*Y 3):=by
  unfold edgeNum quotientInverseFlavor
  field_simp [ny 2,ny 3] <;>ring

theorem quotient_inverse_flavor_edge_den(ny:∀a,Y a≠0)(x y:ℂ):
    edgeDen (quotientInverseFlavor Y) y x=edgeDen Y x y/(Y 0*Y 1):=by
  unfold edgeDen quotientInverseFlavor
  field_simp [ny 0,ny 1] <;>ring

theorem quotient_inverse_flavor_swap_regular(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular (quotientInverseFlavor Y) (lowerTuple (quotientNodeSwap z)) (upperTuple (quotientNodeSwap z)):=by
  change configurationRegular (quotientInverseFlavor Y) (upperTuple z) (lowerTuple z)
  refine ⟨R.2.1,R.1,?_⟩
  intro i j
  have E:=regular_homogeneous_edge (R.1 j) (R.2.2 j i)
  apply regular_homogeneous_ratio (R.2.1 i)
  rw [regularEdge,quotient_inverse_flavor_edge_num ny,quotient_inverse_flavor_edge_den ny]
  exact ⟨div_ne_zero E.1 (mul_ne_zero (ny 2) (ny 3)),div_ne_zero E.2 (mul_ne_zero (ny 0) (ny 1))⟩

theorem inverse_flavor_actual_balance_factor(ny:∀a,Y a≠0)(B:balanced Y):
    Y 2*Y 3=(Y 0*Y 1)⁻¹:=by
  have E: (Y 0*Y 1)*(Y 2*Y 3)=1:=by
    unfold balanced at B
    rw [Fin.prod_univ_four] at B
    linear_combination B
  apply mul_left_cancel₀ (mul_ne_zero (ny 0) (ny 1))
  rw [E,mul_inv_cancel₀ (mul_ne_zero (ny 0) (ny 1))]

theorem inverse_flavor_scale_row_eval (m k:ℕ){a b:ℂ}(na:a≠0)(B:b=a⁻¹)(z H D:ℂ):
    z^k*(a⁻¹)^m*(H/b^m)-D/a^m=(a^m)⁻¹*(z^k*a^m*H-D):=by
  rw [B,inv_pow]
  field_simp [pow_ne_zero m na] <;>ring

theorem actual_inverse_flavor_lower_polynomial_mirror(ny:∀a,Y a≠0)(B:balanced Y)(x:Fin N→ℂ):
    lowerRowPolynomial k (quotientInverseFlavor Y) x=
      C (((Y 0*Y 1)^N)⁻¹)*upperRowPolynomial k 1 Y x:=by
  apply Polynomial.funext
  intro z
  rw [actual_lower_polynomial_eval,eval_mul,eval_C,actual_upper_polynomial_eval]
  simp_rw [quotient_inverse_flavor_edge_num ny,quotient_inverse_flavor_edge_den ny]
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,card_univ,Fintype.card_fin]
  change z^k*((Y 0)⁻¹*(Y 1)⁻¹)^N*((∏j:Fin N,edgeNum Y (x j) z)/(Y 2*Y 3)^N)-
    (∏j:Fin N,edgeDen Y (x j) z)/(Y 0*Y 1)^N=_
  rw [show (Y 0)⁻¹*(Y 1)⁻¹=(Y 0*Y 1)⁻¹ by rw [mul_inv_rev,mul_comm (Y 0)⁻¹],one_mul]
  exact inverse_flavor_scale_row_eval N k (mul_ne_zero (ny 0) (ny 1)) (inverse_flavor_actual_balance_factor ny B) z _ _

theorem actual_inverse_flavor_upper_polynomial_mirror(ny:∀a,Y a≠0)(B:balanced Y)(y:Fin N→ℂ):
    upperRowPolynomial k 1 (quotientInverseFlavor Y) y=
      C (((Y 0*Y 1)^N)⁻¹)*lowerRowPolynomial k Y y:=by
  apply Polynomial.funext
  intro z
  rw [actual_upper_polynomial_eval,eval_mul,eval_C,actual_lower_polynomial_eval]
  simp_rw [quotient_inverse_flavor_edge_num ny,quotient_inverse_flavor_edge_den ny]
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,one_mul]
  change z^k*((Y 0)⁻¹*(Y 1)⁻¹)^N*((∏j:Fin N,edgeNum Y z (y j))/(Y 2*Y 3)^N)-
    (∏j:Fin N,edgeDen Y z (y j))/(Y 0*Y 1)^N=_
  rw [show (Y 0)⁻¹*(Y 1)⁻¹=(Y 0*Y 1)⁻¹ by rw [mul_inv_rev,mul_comm (Y 0)⁻¹]]
  exact inverse_flavor_scale_row_eval N k (mul_ne_zero (ny 0) (ny 1)) (inverse_flavor_actual_balance_factor ny B) z _ _

theorem actual_inverse_flavor_node_swap_quotient_zero(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (Q:quotientRows k 1 Y (coefficientMap z)=0):
    quotientRows k 1 (quotientInverseFlavor Y) (coefficientMap (quotientNodeSwap z))=0:=by
  obtain ⟨L,U⟩:=quotient_zero_full_original_divisibility ny B z Q
  apply actual_full_original_divisibility_implies_quotient_zero (quotient_inverse_flavor_nonzero ny) (quotient_inverse_flavor_balanced B)
  · change characteristic (upperTuple z)∣lowerRowPolynomial k (quotientInverseFlavor Y) (lowerTuple z)
    rw [actual_inverse_flavor_lower_polynomial_mirror ny B]
    exact dvd_mul_of_dvd_right U _
  · change characteristic (lowerTuple z)∣upperRowPolynomial k 1 (quotientInverseFlavor Y) (upperTuple z)
    rw [actual_inverse_flavor_upper_polynomial_mirror ny B]
    exact dvd_mul_of_dvd_right L _

theorem actual_inverse_flavor_node_swap_preserves_regular_quotient(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(Q:quotientRows k 1 Y (coefficientMap z)=0):
    configurationRegular (quotientInverseFlavor Y) (lowerTuple (quotientNodeSwap z)) (upperTuple (quotientNodeSwap z))∧
      quotientRows k 1 (quotientInverseFlavor Y) (coefficientMap (quotientNodeSwap z))=0:=
  ⟨quotient_inverse_flavor_swap_regular ny z R,actual_inverse_flavor_node_swap_quotient_zero ny B z Q⟩

#print axioms actual_inverse_flavor_lower_polynomial_mirror
#print axioms actual_inverse_flavor_upper_polynomial_mirror
#print axioms actual_inverse_flavor_node_swap_preserves_regular_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
