import AdS4CFT3.TwistedABJMActualRelativeDeterminantLocalCharge
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Exact sum rule for the microscopic logarithmic Cartan variables

For actual nonzero regular Bethe roots exponentiated from any
unwrapped logarithms u_i,v_i, the exact multiplicative global row
product fixes N η + k Σ(v_i-u_i) to 2πi times an integer, where
exp η=τ. At unit τ the sum of the original lower radial logarithms
therefore equals the sum of the upper radial logarithms exactly,
with no matching, spacing, or continuum assumption. The integer
modulo k is the genuine normalized relative determinant charge
when a=exp(η/k). This tracks the otherwise lost branch integer in
the physical large-N logarithmic coordinates.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualRelativeUnwrappedLog(u v:Fin N→ℂ):ℂ:=
  ∑i:Fin N,(v i-u i)

theorem actual_relative_unwrapped_log_exp_det(u v:Fin N→ℂ)
    (U:∀i,Complex.exp (u i)=lowerTuple z i)(V:∀j,Complex.exp (v j)=upperTuple z j):
    Complex.exp (actualRelativeUnwrappedLog u v)=actualRelativeCartanDet z:=by
  unfold actualRelativeUnwrappedLog actualRelativeCartanDet
  rw [sum_sub_distrib,Complex.exp_sub,Complex.exp_sum,Complex.exp_sum]
  simp_rw [U,V]

theorem actual_relative_cartan_log_winding_exists
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (u v:Fin N→ℂ)(U:∀i,Complex.exp (u i)=lowerTuple z i)
    (V:∀j,Complex.exp (v j)=upperTuple z j)(T:Complex.exp η=τ):
    ∃l:ℤ,(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I):=by
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_natCast_mul,T,
    actual_relative_unwrapped_log_exp_det u v U V,actual_relative_cartan_det_constraint R S]

theorem actual_relative_cartan_log_winding_unique
    {x:ℂ}{l m:ℤ}(L:x=(l:ℂ)*(2*(Real.pi:ℂ)*I))(M:x=(m:ℂ)*(2*(Real.pi:ℂ)*I)):l=m:=by
  have nz:(2:ℂ)*(Real.pi:ℂ)*I≠0:=mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have E:=mul_right_cancel₀ nz (L.symm.trans M)
  exact_mod_cast E

theorem actual_relative_cartan_log_radial_sum_zero(hk:0<k)(Unit:‖τ‖=1)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (u v:Fin N→ℂ)(U:∀i,Complex.exp (u i)=lowerTuple z i)
    (V:∀j,Complex.exp (v j)=upperTuple z j)(T:Complex.exp η=τ):
    ∑i:Fin N,(v i).re=∑i:Fin N,(u i).re:=by
  obtain ⟨l,L⟩:=actual_relative_cartan_log_winding_exists R S u v U V T
  have F:Real.exp η.re=1:=by rw [←Complex.norm_exp,T,Unit]
  have Fr:η.re=0:=Real.exp_injective (F.trans Real.exp_zero.symm)
  have E:=congrArg Complex.re L
  have reZero:((l:ℂ)*(2*(Real.pi:ℂ)*I)).re=0:=by
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [reZero] at E
  have F':(k:ℝ)*(actualRelativeUnwrappedLog u v).re=0:=by
    simpa only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      Fr,mul_zero,zero_mul,sub_self,sub_zero,zero_add] using E
  have Q:(actualRelativeUnwrappedLog u v).re=0:=
    (mul_eq_zero.mp F').resolve_left (by exact_mod_cast hk.ne')
  unfold actualRelativeUnwrappedLog at Q
  rw [Complex.re_sum] at Q
  simp only [Complex.sub_re,sum_sub_distrib,sub_eq_zero] at Q
  exact Q

theorem actual_relative_cartan_log_winding_label(hk:0<k)
    (u v:Fin N→ℂ)(U:∀i,Complex.exp (u i)=lowerTuple z i)
    (V:∀j,Complex.exp (v j)=upperTuple z j){l:ℤ}
    (L:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I)):
    actualRootNormalizedDet (Complex.exp (η/k)) z=
      Complex.exp ((l:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)):=by
  unfold actualRootNormalizedDet
  rw [←actual_relative_unwrapped_log_exp_det u v U V,←Complex.exp_natCast_mul,←Complex.exp_add]
  congr 1
  apply (eq_div_iff (show (k:ℂ)≠0 by exact_mod_cast hk.ne')).mpr
  calc
    _=(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v:=by
      field_simp <;> ring
    _=_:=L

#print axioms actual_relative_cartan_log_winding_exists
#print axioms actual_relative_cartan_log_radial_sum_zero
#print axioms actual_relative_cartan_log_winding_label
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
