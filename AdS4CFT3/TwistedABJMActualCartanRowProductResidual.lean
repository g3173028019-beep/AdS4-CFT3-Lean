import AdS4CFT3.TwistedABJMActualRelativeCartanLogWinding
/-! # Exact global product of the original approximate Cartan rows

Away from genuine matter poles, the common all-pair scattering
product in the lower and upper rows cancels *before* invoking the
Bethe equations. For any candidate logarithmic configuration with
nonzero actual rows, the ratio of their products equals the true
relative determinant constraint. Taking actual row logarithms
therefore gives an exact winding integer corrected by the sum of
logarithmic row defects. This is a microscopic residual identity,
not an assumed continuum row equation.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualLowerCartanRow(k:ℕ)(Y:Flavors)(z:CoeffPoint N)(i:Fin N):ℂ:=
  lowRow k Y (lowerTuple z) (upperTuple z) i

def actualUpperCartanRow(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N)(j:Fin N):ℂ:=
  highRow k τ Y (lowerTuple z) (upperTuple z) j

def actualGlobalLogRowResidual(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (∑j:Fin N,Complex.log (actualUpperCartanRow k τ Y z j))-
    ∑i:Fin N,Complex.log (actualLowerCartanRow k Y z i)

theorem actual_cartan_row_product_ratio
    (Lower:∀i,actualLowerCartanRow k Y z i≠0):
    (∏j:Fin N,actualUpperCartanRow k τ Y z j)/(∏i:Fin N,actualLowerCartanRow k Y z i)=
      τ^N*actualRelativeCartanDet z^k:=by
  let M:=∏i:Fin N,∏j:Fin N,matter Y (upperTuple z j/lowerTuple z i)
  have L:(∏i:Fin N,actualLowerCartanRow k Y z i)=(∏i:Fin N,lowerTuple z i)^k*M:=by
    simp only [actualLowerCartanRow,lowRow,prod_mul_distrib,M]
    rw [prod_pow]
  have U:(∏j:Fin N,actualUpperCartanRow k τ Y z j)=τ^N*(∏j:Fin N,upperTuple z j)^k*M:=by
    simp only [actualUpperCartanRow,highRow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,M]
    rw [prod_pow,prod_comm]
    ring
  have nm:M≠0:=by
    intro E
    have Z:∏i:Fin N,actualLowerCartanRow k Y z i=0:=by rw [L,E,mul_zero]
    exact (prod_ne_zero_iff.mpr (fun i _=>Lower i)) Z
  rw [U,L,mul_div_mul_right _ _ nm,actualRelativeCartanDet,div_pow,mul_div_assoc]

theorem actual_cartan_global_log_residual_exp
    (Lower:∀i,actualLowerCartanRow k Y z i≠0)
    (Upper:∀j,actualUpperCartanRow k τ Y z j≠0):
    Complex.exp (actualGlobalLogRowResidual k τ Y z)=τ^N*actualRelativeCartanDet z^k:=by
  unfold actualGlobalLogRowResidual
  rw [Complex.exp_sub,Complex.exp_sum,Complex.exp_sum]
  have EL(i:Fin N):Complex.exp (Complex.log (actualLowerCartanRow k Y z i))=actualLowerCartanRow k Y z i:=
    Complex.exp_log (Lower i)
  have EU(j:Fin N):Complex.exp (Complex.log (actualUpperCartanRow k τ Y z j))=actualUpperCartanRow k τ Y z j:=
    Complex.exp_log (Upper j)
  simp_rw [EL,EU]
  exact actual_cartan_row_product_ratio Lower

theorem actual_cartan_global_log_residual_winding
    (Lower:∀i,actualLowerCartanRow k Y z i≠0)
    (Upper:∀j,actualUpperCartanRow k τ Y z j≠0)
    (u v:Fin N→ℂ)(U:∀i,Complex.exp (u i)=lowerTuple z i)
    (V:∀j,Complex.exp (v j)=upperTuple z j)(T:Complex.exp η=τ):
    ∃l:ℤ,(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-
      actualGlobalLogRowResidual k τ Y z=(l:ℂ)*(2*(Real.pi:ℂ)*I):=by
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_sub,Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_natCast_mul,
    T,actual_relative_unwrapped_log_exp_det u v U V,actual_cartan_global_log_residual_exp Lower Upper]
  have E:τ^N*actualRelativeCartanDet z^k≠0:=by
    rw [←actual_cartan_global_log_residual_exp Lower Upper]
    exact Complex.exp_ne_zero _
  exact div_self E

#print axioms actual_cartan_row_product_ratio
#print axioms actual_cartan_global_log_residual_winding
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
