import AdS4CFT3.TwistedABJMActualRelativeTopologicalPressure
import AdS4CFT3.TwistedABJMPrincipalPhysicalDirectionalSource
/-! # Principal physical angle form of exact topological source absorption

For τ' = τ exp(-2π i k s) shift the two lower doublet angles by +s
and the upper doublet angles by -s. The physical half-lifts also match
exactly, with no orientation sign or choice of log branch inserted by
hand. The necessary and sufficient open principal interval for s is
(-min(θ₀,θ₁), min(θ₂,θ₃)). Within it this is the complete original
active index equality, genuine complex phases and arbitrary genus.
Outside the interval the general algebraic source covariance still
holds, but not this principal-angle identification. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def relativeRealTilt(s:ℝ):Angles:=fun a=>if a.val<2 then s else -s

def relativeTiltAngles(θ:Angles)(s:ℝ):Angles:=θ+relativeRealTilt s

def relativeUnitPhase(s:ℝ):ℂ:=Complex.exp (2*(Real.pi:ℂ)*I*(s:ℂ))

def relativeUnitHalfPhase(s:ℝ):ℂ:=Complex.exp ((Real.pi:ℂ)*I*(s:ℂ))

theorem relative_real_tilt_sum(s:ℝ):∑a:Fin 4,relativeRealTilt s a=0:=by
  rw [Fin.sum_univ_four]
  norm_num [relativeRealTilt]

theorem relative_tilt_principal_iff {θ:Angles}(B:∑a:Fin 4,θ a=1)(s:ℝ):
    principalAngles (relativeTiltAngles θ s)↔
      -min (θ 0) (θ 1)<s∧s<min (θ 2) (θ 3):=by
  constructor
  · intro P
    have h0:=P.1 (0:Fin 4)
    have h1:=P.1 (1:Fin 4)
    have h2:=P.1 (2:Fin 4)
    have h3:=P.1 (3:Fin 4)
    change 0<θ 0+s at h0
    change 0<θ 1+s at h1
    change 0<θ 2+(-s) at h2
    change 0<θ 3+(-s) at h3
    have E:-s<min (θ 0) (θ 1):=lt_min (by linarith) (by linarith)
    exact ⟨by linarith,lt_min (by linarith) (by linarith)⟩
  · rintro ⟨A,D⟩
    have A':-s<min (θ 0) (θ 1):=by linarith
    have A0:=lt_of_lt_of_le A' (min_le_left _ _)
    have A1:=lt_of_lt_of_le A' (min_le_right _ _)
    rw [lt_min_iff] at D
    refine ⟨?_,?_⟩
    · intro a
      fin_cases a
      · change 0<θ 0+s
        linarith [A0]
      · change 0<θ 1+s
        linarith [A1]
      · change 0<θ 2+(-s)
        linarith [D.1]
      · change 0<θ 3+(-s)
        linarith [D.2]
    · unfold relativeTiltAngles
      simp only [Pi.add_apply,sum_add_distrib,B,relative_real_tilt_sum,add_zero]

theorem relative_unit_phase_nonzero(s:ℝ):relativeUnitPhase s≠0:=Complex.exp_ne_zero _

theorem relative_unit_half_phase_nonzero(s:ℝ):relativeUnitHalfPhase s≠0:=Complex.exp_ne_zero _

theorem relative_unit_phase_norm(s:ℝ):‖relativeUnitPhase s‖=1:=by
  rw [relativeUnitPhase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem relative_unit_half_phase_square(s:ℝ):relativeUnitHalfPhase s^2=relativeUnitPhase s:=by
  unfold relativeUnitHalfPhase relativeUnitPhase
  rw [pow_two,←Complex.exp_add]
  congr 1
  ring

theorem relative_unit_phase_nat_pow(s:ℝ)(k:ℕ):relativeUnitPhase s^k=relativeUnitPhase ((k:ℝ)*s):=by
  unfold relativeUnitPhase
  rw [←Complex.exp_mul_natCast]
  congr 1
  push_cast
  ring

theorem relative_tilt_phase_fugacity(θ:Angles)(s:ℝ):
    phaseFugacity (relativeTiltAngles θ s)=relativeTopologicalFlavor (relativeUnitPhase s) (phaseFugacity θ):=by
  funext a
  fin_cases a
  · change Complex.exp (2*(Real.pi:ℂ)*I*((θ 0+s:ℝ):ℂ))=relativeUnitPhase s*phaseFugacity θ 0
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,relativeUnitPhase,phaseFugacity,mul_comm]
  · change Complex.exp (2*(Real.pi:ℂ)*I*((θ 1+s:ℝ):ℂ))=relativeUnitPhase s*phaseFugacity θ 1
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,relativeUnitPhase,phaseFugacity,mul_comm]
  · change Complex.exp (2*(Real.pi:ℂ)*I*((θ 2+(-s):ℝ):ℂ))=phaseFugacity θ 2/relativeUnitPhase s
    unfold relativeUnitPhase phaseFugacity
    rw [←Complex.exp_sub]
    congr 1
    push_cast
    ring
  · change Complex.exp (2*(Real.pi:ℂ)*I*((θ 3+(-s):ℝ):ℂ))=phaseFugacity θ 3/relativeUnitPhase s
    unfold relativeUnitPhase phaseFugacity
    rw [←Complex.exp_sub]
    congr 1
    push_cast
    ring

theorem relative_tilt_principal_half_fugacity(θ:Angles)(s:ℝ):
    principalHalfFugacity (relativeTiltAngles θ s)=relativeTopologicalFlavor (relativeUnitHalfPhase s) (principalHalfFugacity θ):=by
  funext a
  fin_cases a
  · change Complex.exp ((Real.pi:ℂ)*I*((θ 0+s:ℝ):ℂ))=relativeUnitHalfPhase s*principalHalfFugacity θ 0
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,relativeUnitHalfPhase,principalHalfFugacity,mul_comm]
  · change Complex.exp ((Real.pi:ℂ)*I*((θ 1+s:ℝ):ℂ))=relativeUnitHalfPhase s*principalHalfFugacity θ 1
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,relativeUnitHalfPhase,principalHalfFugacity,mul_comm]
  · change Complex.exp ((Real.pi:ℂ)*I*((θ 2+(-s):ℝ):ℂ))=principalHalfFugacity θ 2/relativeUnitHalfPhase s
    unfold relativeUnitHalfPhase principalHalfFugacity
    rw [←Complex.exp_sub]
    congr 1
    push_cast
    ring
  · change Complex.exp ((Real.pi:ℂ)*I*((θ 3+(-s):ℝ):ℂ))=principalHalfFugacity θ 3/relativeUnitHalfPhase s
    unfold relativeUnitHalfPhase principalHalfFugacity
    rw [←Complex.exp_sub]
    congr 1
    push_cast
    ring

def relativeTopologicalPrincipalTilt(θ:PrincipalAnglePoint)(s:ℝ)
    (P:-min (θ.val 0) (θ.val 1)<s∧s<min (θ.val 2) (θ.val 3)):PrincipalAnglePoint:=
  ⟨relativeTiltAngles θ.val s,(relative_tilt_principal_iff θ.property.2 s).mpr P⟩

theorem relative_topological_principal_full_index (θ:PrincipalAnglePoint)(s:ℝ)
    (P:-min (θ.val 0) (θ.val 1)<s∧s<min (θ.val 2) (θ.val 3))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N k:ℕ)(τ:ℂ):
    principalActiveIndex g n N k (relativeTopologicalHolonomy k (relativeUnitPhase s) τ)
      (relativeTopologicalPrincipalTilt θ s P)=principalActiveIndex g n N k τ θ:=by
  rw [principal_active_index_is_original g n Bn,principal_active_index_is_original g n Bn]
  have E:=relative_topological_full_index (N:=N) (k:=k) (τ:=τ) (Y:=phaseFugacity θ.val)
    (H:=principalHalfFugacity θ.val) (relative_unit_phase_nonzero s) (phaseFugacity_nonzero θ.val)
    (phaseFugacity_balanced θ.property) (relative_unit_half_phase_nonzero s)
    (relative_unit_half_phase_square s) g n Bn
  change originalActiveAllGenusIndex g n Bn N k _ _ _ (principalHalfFugacity (relativeTiltAngles θ.val s))=_
  -- Rewrite the underlying explicit chemical and half lifts; proof irrelevance
  -- identifies the accompanying nonzero and balance proofs.
  simpa only [relativeTopologicalPrincipalTilt,relative_tilt_phase_fugacity,relative_tilt_principal_half_fugacity] using E

/- The same covariance for a real topological source τ exp(2π i k s).
No small-angle or genus assumption; only the open principal interval. -/
theorem relative_topological_principal_absorb (θ:PrincipalAnglePoint)(s:ℝ)
    (P:-min (θ.val 0) (θ.val 1)<s∧s<min (θ.val 2) (θ.val 3))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N k:ℕ)(τ:ℂ):
    principalActiveIndex g n N k τ (relativeTopologicalPrincipalTilt θ s P)=
      principalActiveIndex g n N k (τ*relativeUnitPhase ((k:ℝ)*s)) θ:=by
  have E:=relative_topological_principal_full_index θ s P g n Bn N k (τ*relativeUnitPhase ((k:ℝ)*s))
  rw [relativeTopologicalHolonomy,relative_unit_phase_nat_pow,mul_div_cancel_right₀ _ (relative_unit_phase_nonzero _)] at E
  exact E

#print axioms relative_topological_principal_full_index
#print axioms relative_topological_principal_absorb
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
