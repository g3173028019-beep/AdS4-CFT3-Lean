import AdS4CFT3.TwistedABJMActualRelativeTopologicalPrincipalAngles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # True finite-rank relative chemical period and principal absorption coverage

At fixed nonzero level k, the relative chemical period is 1/k:
exp(2πi k s)=1 for s=m/k, any signed integer m. In a principal
angle interval supporting both endpoints, the full complex original
active index (with compatible physical half lifts) is exactly equal.
Moreover whenever the open admissible tilt interval has width >1/k,
every target unit holonomy can be absorbed into it by a suitable
lift of the relative phase. Narrower intervals need not support
all choices of holonomy; this theorem does not cross their endpoints. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem relative_unit_phase_add(s t:ℝ):
    relativeUnitPhase (s+t)=relativeUnitPhase s*relativeUnitPhase t:=by
  unfold relativeUnitPhase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem relative_unit_phase_int(m:ℤ):relativeUnitPhase (m:ℝ)=1:=by
  unfold relativeUnitPhase
  have E:2*(Real.pi:ℂ)*I*((m:ℝ):ℂ)=(m:ℂ)*(2*(Real.pi:ℂ)*I):=by push_cast;ring
  rw [E,Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem relative_unit_phase_period(s:ℝ)(m:ℤ):relativeUnitPhase (s+(m:ℝ))=relativeUnitPhase s:=by
  rw [relative_unit_phase_add,relative_unit_phase_int,mul_one]

theorem relative_topological_principal_period {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)(m:ℤ)
    (P:-min (θ.val 0) (θ.val 1)<(m:ℝ)/(k:ℝ)∧(m:ℝ)/(k:ℝ)<min (θ.val 2) (θ.val 3))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ)(τ:ℂ):
    principalActiveIndex g n N k τ (relativeTopologicalPrincipalTilt θ ((m:ℝ)/(k:ℝ)) P)=
      principalActiveIndex g n N k τ θ:=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have E:=relative_topological_principal_absorb θ ((m:ℝ)/(k:ℝ)) P g n Bn N k τ
  rw [show (k:ℝ)*((m:ℝ)/(k:ℝ))=(m:ℝ) by field_simp [K],relative_unit_phase_int,mul_one] at E
  exact E

theorem relative_unit_phase_exists_argument {z:ℂ}(U:‖z‖=1):∃s:ℝ,relativeUnitPhase s=z:=by
  refine ⟨z.arg/(2*Real.pi),?_⟩
  have E:=Complex.norm_mul_exp_arg_mul_I z
  rw [U,Complex.ofReal_one,one_mul] at E
  calc
    _=Complex.exp ((z.arg:ℂ)*I):=by
      unfold relativeUnitPhase
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero] <;>ring
    _=z:=E

theorem relative_unit_phase_in_open_interval {k:ℕ}(hk:0<k){a b:ℝ}
    (W:1/(k:ℝ)<b-a){z:ℂ}(U:‖z‖=1):
    ∃s:ℝ,a<s∧s<b∧relativeUnitPhase ((k:ℝ)*s)=z:=by
  obtain ⟨r,R⟩:=relative_unit_phase_exists_argument U
  let m:ℤ:=⌊(k:ℝ)*a-r⌋+1
  let s:ℝ:=(r+(m:ℝ))/(k:ℝ)
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have M0:(k:ℝ)*a-r<(m:ℝ):=by
    unfold m
    push_cast
    exact Int.lt_floor_add_one _
  have M1:(m:ℝ)≤(k:ℝ)*a-r+1:=by
    unfold m
    push_cast
    linarith [Int.floor_le ((k:ℝ)*a-r)]
  have WB:1<(k:ℝ)*(b-a):=by simpa only [mul_comm] using (div_lt_iff₀ K).mp W
  refine ⟨s,?_,?_,?_⟩
  · unfold s
    exact (lt_div_iff₀ K).mpr (by nlinarith)
  · unfold s
    exact (div_lt_iff₀ K).mpr (by nlinarith)
  · have E:(k:ℝ)*s=r+(m:ℝ):=by unfold s;field_simp [K.ne']
    rw [E,relative_unit_phase_period,R]

theorem relative_principal_absorb_arbitrary_unit {k:ℕ}(hk:0<k)(θ:PrincipalAnglePoint)
    (W:1/(k:ℝ)<min (θ.val 0) (θ.val 1)+min (θ.val 2) (θ.val 3))
    {τ σ:ℂ}(T:‖τ‖=1)(S:‖σ‖=1):
    ∃s:ℝ,∃P:-min (θ.val 0) (θ.val 1)<s∧s<min (θ.val 2) (θ.val 3),
      ∀(g:ℕ)(n:Fin 4→ℤ)(_Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N:ℕ),
        principalActiveIndex g n N k σ (relativeTopologicalPrincipalTilt θ s P)=
          principalActiveIndex g n N k τ θ:=by
  have U:‖τ/σ‖=1:=by rw [norm_div,T,S,div_one]
  obtain ⟨s,A,D,E⟩:=relative_unit_phase_in_open_interval hk
    (a:= -min (θ.val 0) (θ.val 1)) (b:=min (θ.val 2) (θ.val 3)) (by simpa [sub_neg_eq_add,add_comm] using W) U
  refine ⟨s,⟨A,D⟩,?_⟩
  intro g n Bn N
  have Q:=relative_topological_principal_absorb θ s ⟨A,D⟩ g n Bn N k σ
  have ns:σ≠0:=norm_ne_zero_iff.mp (by rw [S];exact one_ne_zero)
  rw [E,show σ*(τ/σ)=τ by field_simp [ns]] at Q
  exact Q

#print axioms relative_topological_principal_period
#print axioms relative_principal_absorb_arbitrary_unit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
