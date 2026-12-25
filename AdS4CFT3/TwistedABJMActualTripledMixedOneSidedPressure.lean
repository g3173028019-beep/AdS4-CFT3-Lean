import AdS4CFT3.TwistedABJMActualTripledMixedPressureTransfer

/-! # Only a ONE-sided transverse estimate is needed to establish true mixed pressure competition

For an actual base active sequence and its true three-sheet
activated mixed lifts, the exact physical determinant formula
does not require an upper bound on the transverse correction
to demonstrate that a mixed branch competes. If its corrected
extensive transverse logarithm has liminf ≥ 0 (e.g. a genuine
-O(m log m) lower bound), every pressure strictly below the
actual base limit / √3 is eventually beaten by the actual
mixed lift itself. This is the precise one-sided interface
for the complementary-angle determinant comparison; all
original Bethe and handle factors are retained.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem actual_tripled_mixed_physical_pressure_one_sided(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(κ:ℕ)(φ:Fin 4→ℝ)
    (z:∀m:ℕ,CoeffPoint m)(x y:∀m:ℕ,Fin m→ℂ)
    (V:∀m,ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (z m))
    (X:∀m,quotientPoint 3 (x m)=lowerTuple (z m))(Y:∀m,quotientPoint 3 (y m)=upperTuple (z m))
    (T:∀ᶠm in atTop,actualTripledTransverseDet ω κ φ (x m) (y m)≠0)
    (C:ℝ)
    (L:Tendsto (fun m:ℕ=>Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ)
      (lowerTuple (z m)) (upperTuple (z m))‖/physicalExtensiveScale m) atTop (𝓝 C))
    (K:∀ε:ℝ,0<ε→∀ᶠm:ℕ in atTop,
      -ε<(Real.log ‖actualTripledTransverseDet ω κ φ (x m) (y m)‖-
        2*Real.log ‖actualTripledBaseJacobian κ φ (z m)‖)/physicalExtensiveScale m)
    (γ:ℝ)(H:γ<C/Real.sqrt 3):
    ∀ᶠm:ℕ in atTop,γ<
      Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
        (lowerTuple (actualTripledMixedPoint ω (x m) (y m)))
        (upperTuple (actualTripledMixedPoint ω (x m) (y m)))‖/physicalExtensiveScale (m*3):=by
  have s0:0<Real.sqrt 3:=by positivity
  have h:γ*Real.sqrt 3<C:=(lt_div_iff₀ s0).mp H
  let ε:ℝ:=(C-γ*Real.sqrt 3)/3
  have e:0<ε:=by unfold ε;linarith
  have M:Tendsto (fun m:ℕ=>8*Real.log 3*((m:ℝ)/physicalExtensiveScale m)) atTop (𝓝 0):=by
    simpa only [mul_zero] using actual_tripled_linear_sheet_cost_negligible.const_mul (8*Real.log 3)
  have E:∀ᶠm:ℕ in atTop,8*Real.log 3*((m:ℝ)/physicalExtensiveScale m)<ε:=
    M.eventually (gt_mem_nhds e)
  have J:∀ᶠm:ℕ in atTop,C-ε<
      Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ)
        (lowerTuple (z m)) (upperTuple (z m))‖/physicalExtensiveScale m:=L.eventually (lt_mem_nhds (by linarith))
  filter_upwards [T,J,K ε e,E,eventually_ge_atTop (1:ℕ)] with m A B D F hm
  rw [actual_tripled_mixed_exact_log_modulus ω hω φ (z m) (V m) (x m) (y m) (X m) (Y m) A,
    actual_tripled_extensive_scale]
  let a:=Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple (z m)) (upperTuple (z m))‖
  let b:=Real.log ‖actualTripledTransverseDet ω κ φ (x m) (y m)‖
  let d:=Real.log ‖actualTripledBaseJacobian κ φ (z m)‖
  let s:=physicalExtensiveScale m
  have spos:0<s:=by
    unfold s physicalExtensiveScale
    have Q:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
    exact mul_pos Q (Real.sqrt_pos.2 Q)
  change C-ε<a/s at B
  change -ε<(b-2*d)/s at D
  change 8*Real.log 3*((m:ℝ)/s)<ε at F
  change γ<(3*a+2*b-4*d-8*(m:ℝ)*Real.log 3)/(3*Real.sqrt 3*s)
  have hE:γ*Real.sqrt 3<(3*(a/s)+2*((b-2*d)/s)-8*Real.log 3*((m:ℝ)/s))/3:=by
    dsimp only [ε] at B D F
    linarith
  apply (lt_div_iff₀ (mul_pos (by positivity) spos)).mpr
  have K':(γ*Real.sqrt 3)*3 <
      3*(a/s)+2*((b-2*d)/s)-8*Real.log 3*((m:ℝ)/s):=(lt_div_iff₀ (by positivity)).mp hE
  have K'':((γ*Real.sqrt 3)*3)*s<
      (3*(a/s)+2*((b-2*d)/s)-8*Real.log 3*((m:ℝ)/s))*s:=mul_lt_mul_of_pos_right K' spos
  rw [show (3*(a/s)+2*((b-2*d)/s)-8*Real.log 3*((m:ℝ)/s))*s=
      3*a+2*b-4*d-8*(m:ℝ)*Real.log 3 by field_simp [spos.ne'] <;>ring] at K''
  nlinarith only [K'']

#print axioms actual_tripled_mixed_physical_pressure_one_sided
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
