import AdS4CFT3.TwistedABJMActualTripledMixedHandleRatio
import AdS4CFT3.TwistedABJMActualTripledSelectedShapeCompetition
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions

/-! # The exact extensive pressure condition for the actual mixed cyclic sequence

At fixed κ and physical φ, each true rank-m base root gives
an original rank-3m mixed candidate (actual regular lift
proved independently). The remaining activation and pressure
are governed exactly by one physical determinant correction:
  R_m = (log |T_m| − 2 log |D_m|)/(m√m).
The full genuine lifted log pressure tends to
 (C+2 R/3)/√3 if the genuine base pressure tends to C,
the transverse determinant is eventually nonzero and R_m→R.
The finite Weyl-sheet normalization contributes O(m) only.
Thus subleading transverse correction is precisely the input
that transports the base coefficient as C/√3. On the proven
open shape-gap set this exceeds the original conventional
selected coefficient, conditional on the actual microscopic
limits. No unconditional mixed domination or phase floor.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem actual_tripled_extensive_scale(m:ℕ):
    physicalExtensiveScale (m*3)=3*Real.sqrt 3*physicalExtensiveScale m:=by
  unfold physicalExtensiveScale
  push_cast
  rw [Real.sqrt_mul (by positivity : 0≤(m:ℝ))]
  ring

theorem actual_tripled_linear_sheet_cost_negligible:
    Tendsto (fun m:ℕ=>(m:ℝ)/physicalExtensiveScale m) atTop (𝓝 0):=by
  have K:Tendsto (fun m:ℕ=>Real.sqrt (m:ℝ)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have L:Tendsto (fun m:ℕ=>(1:ℝ)/Real.sqrt (m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop K
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  unfold physicalExtensiveScale
  have H:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  field_simp [H.ne', (Real.sqrt_pos.2 H).ne']

theorem actual_tripled_mixed_physical_pressure_limit (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(κ:ℕ)(φ:Fin 4→ℝ)
    (z:∀m:ℕ,CoeffPoint m)(x y:∀m:ℕ,Fin m→ℂ)
    (V:∀m,ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (z m))
    (X:∀m,quotientPoint 3 (x m)=lowerTuple (z m))(Y:∀m,quotientPoint 3 (y m)=upperTuple (z m))
    (T:∀ᶠm in atTop,actualTripledTransverseDet ω κ φ (x m) (y m)≠0)
    (C R:ℝ)
    (L:Tendsto (fun m:ℕ=>Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ)
      (lowerTuple (z m)) (upperTuple (z m))‖/physicalExtensiveScale m) atTop (𝓝 C))
    (K:Tendsto (fun m:ℕ=>(Real.log ‖actualTripledTransverseDet ω κ φ (x m) (y m)‖-
      2*Real.log ‖actualTripledBaseJacobian κ φ (z m)‖)/physicalExtensiveScale m) atTop (𝓝 R)):
    Tendsto (fun m:ℕ=>Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (lowerTuple (actualTripledMixedPoint ω (x m) (y m)))
      (upperTuple (actualTripledMixedPoint ω (x m) (y m)))‖/physicalExtensiveScale (m*3))
      atTop (𝓝 ((C+2*R/3)/Real.sqrt 3)):=by
  have M:=actual_tripled_linear_sheet_cost_negligible
  have A:=((L.const_mul (3:ℝ)).add (K.const_mul (2:ℝ))).sub (M.const_mul (8*Real.log 3))
  have B:=A.div_const (3*Real.sqrt 3)
  have E:(3*C+2*R-8*Real.log 3*0)/(3*Real.sqrt 3)=(C+2*R/3)/Real.sqrt 3:=by ring
  rw [E] at B
  refine B.congr' ?_
  filter_upwards [T,eventually_ge_atTop (1:ℕ)] with m H hm
  rw [actual_tripled_mixed_exact_log_modulus ω hω φ (z m) (V m) (x m) (y m) (X m) (Y m) H,
    actual_tripled_extensive_scale]
  ring

#print axioms actual_tripled_mixed_physical_pressure_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
