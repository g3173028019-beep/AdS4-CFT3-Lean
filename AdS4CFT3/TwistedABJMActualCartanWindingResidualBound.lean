import AdS4CFT3.TwistedABJMActualCartanRowProductResidual
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-! # Quantitative global winding precision from actual microscopic row errors

If every original multiplicative Bethe row of a candidate has
distance at most ε≤1/2 from 1, its principal logarithmic defect
is bounded by (3/2)ε. The exact global product identity then places
the candidate total relative logarithmic winding within 3Nε of an
integer multiple of 2πi. Equivalently its mean relative logarithm,
shifted by η/k, lies within 3ε/k of the lattice 2πi Z/(Nk).
This estimate concerns actual original rows, so a continuum trial
residual alone cannot be substituted for ε without a microscopic
bound. The lattice spacing explicitly explains the need for
o(1/N) uniform row precision to resolve the winding integer by
this global estimate.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}{z:CoeffPoint N}

theorem actual_row_log_defect_norm_le {w:ℂ}(Q:‖w-1‖≤1/2):
    ‖Complex.log w‖≤(3/2:ℝ)*‖w-1‖:=by
  have E:=Complex.norm_log_one_add_half_le_self Q
  rw [show 1+(w-1)=w by ring] at E
  exact E

theorem actual_global_log_row_residual_bound {ε:ℝ}(εhalf:ε≤1/2)
    (L:∀i:Fin N,‖actualLowerCartanRow k Y z i-1‖≤ε)
    (U:∀j:Fin N,‖actualUpperCartanRow k τ Y z j-1‖≤ε):
    ‖actualGlobalLogRowResidual k τ Y z‖≤3*(N:ℝ)*ε:=by
  have LL(i:Fin N):‖Complex.log (actualLowerCartanRow k Y z i)‖≤(3/2:ℝ)*ε:=
    (actual_row_log_defect_norm_le ((L i).trans εhalf)).trans
      (mul_le_mul_of_nonneg_left (L i) (by norm_num))
  have UU(j:Fin N):‖Complex.log (actualUpperCartanRow k τ Y z j)‖≤(3/2:ℝ)*ε:=
    (actual_row_log_defect_norm_le ((U j).trans εhalf)).trans
      (mul_le_mul_of_nonneg_left (U j) (by norm_num))
  have P:‖∑i:Fin N,Complex.log (actualLowerCartanRow k Y z i)‖≤
      (N:ℝ)*((3/2:ℝ)*ε):=by
    calc
      _≤∑i:Fin N,‖Complex.log (actualLowerCartanRow k Y z i)‖:=norm_sum_le _ _
      _≤∑_i:Fin N,(3/2:ℝ)*ε:=sum_le_sum fun i _=>LL i
      _=_:=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have Q:‖∑j:Fin N,Complex.log (actualUpperCartanRow k τ Y z j)‖≤
      (N:ℝ)*((3/2:ℝ)*ε):=by
    calc
      _≤∑j:Fin N,‖Complex.log (actualUpperCartanRow k τ Y z j)‖:=norm_sum_le _ _
      _≤∑_j:Fin N,(3/2:ℝ)*ε:=sum_le_sum fun j _=>UU j
      _=_:=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold actualGlobalLogRowResidual
  exact (norm_sub_le _ _).trans (by linarith)

theorem actual_cartan_approximate_winding_total_bound
    {ε:ℝ}(εhalf:ε≤1/2)
    (L:∀i:Fin N,‖actualLowerCartanRow k Y z i-1‖≤ε)
    (U:∀j:Fin N,‖actualUpperCartanRow k τ Y z j-1‖≤ε)
    (u v:Fin N→ℂ)(UL:∀i,Complex.exp (u i)=lowerTuple z i)
    (VL:∀j,Complex.exp (v j)=upperTuple z j)(T:Complex.exp η=τ):
    ∃l:ℤ,‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-
      (l:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε:=by
  have nL(i:Fin N):actualLowerCartanRow k Y z i≠0:=by
    intro E
    have F:=L i
    rw [E,zero_sub,norm_neg,norm_one] at F
    linarith
  have nU(j:Fin N):actualUpperCartanRow k τ Y z j≠0:=by
    intro E
    have F:=U j
    rw [E,zero_sub,norm_neg,norm_one] at F
    linarith
  obtain ⟨l,W⟩:=actual_cartan_global_log_residual_winding nL nU u v UL VL T
  refine ⟨l,?_⟩
  have E:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-(l:ℂ)*(2*(Real.pi:ℂ)*I)=
      actualGlobalLogRowResidual k τ Y z:=by linear_combination W
  rw [E]
  exact actual_global_log_row_residual_bound εhalf L U

theorem actual_cartan_approximate_winding_mean_bound(hN:0<N)(hk:0<k)
    {ε:ℝ}(εhalf:ε≤1/2)
    (L:∀i:Fin N,‖actualLowerCartanRow k Y z i-1‖≤ε)
    (U:∀j:Fin N,‖actualUpperCartanRow k τ Y z j-1‖≤ε)
    (u v:Fin N→ℂ)(UL:∀i,Complex.exp (u i)=lowerTuple z i)
    (VL:∀j,Complex.exp (v j)=upperTuple z j)(T:Complex.exp η=τ):
    ∃l:ℤ,‖actualRelativeUnwrappedLog u v/(N:ℂ)+η/(k:ℂ)-
        (l:ℂ)*(2*(Real.pi:ℂ)*I)/((N:ℂ)*k)‖≤3*ε/(k:ℝ):=by
  obtain ⟨l,W⟩:=actual_cartan_approximate_winding_total_bound εhalf L U u v UL VL T
  have nN:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have nk:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have E:actualRelativeUnwrappedLog u v/(N:ℂ)+η/(k:ℂ)-
      (l:ℂ)*(2*(Real.pi:ℂ)*I)/((N:ℂ)*k)=
        ((N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-(l:ℂ)*(2*(Real.pi:ℂ)*I))/((N:ℂ)*k):=by
    field_simp [nN,nk]
    ring
  refine ⟨l,?_⟩
  rw [E,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _≤(3*(N:ℝ)*ε)/((N:ℝ)*k):=div_le_div_of_nonneg_right W (by positivity)
    _=_:=by
      field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne']

#print axioms actual_cartan_approximate_winding_total_bound
#print axioms actual_cartan_approximate_winding_mean_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
