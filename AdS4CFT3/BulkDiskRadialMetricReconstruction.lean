import AdS4CFT3.BulkDiskFirstLawInversion

/-!
# Solving the homogeneous AdS disk constraint, not merely testing it

Given any continuous reduced matter density c=T_nn/z⁴ and a free
normalizable Brown–York coefficient b, solve the equation
P′=−8πGL² c with P(0)=3b, then solve (z³h)′=z²P.
The scaled h(z)=∫₀¹t²P(zt)dt removes the apparent division at z=0.
This gives actual initial-data existence and the physical entropic
area variation for every disk. The full four-dimensional evolution
is not asserted merely from a Hamiltonian constraint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Reconstruction

def charge (L G b : ℝ) (c : ℝ→ℝ) (z : ℝ) :=
  3*b-8*π*G*L^2*(∫w in (0:ℝ)..z,c w)
def profile (P : ℝ→ℝ) (z : ℝ) := ∫t in (0:ℝ)..1,t^2*P (z*t)
def scaled (P : ℝ→ℝ) (z : ℝ) := ∫w in (0:ℝ)..z,w^2*P w

theorem profile_cont {P : ℝ→ℝ} (C : Continuous P) : Continuous (profile P) := by
  have J : Continuous (fun w:ℝ×ℝ=>w.2^2*P (w.1*w.2)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun z t:ℝ=>t^2*P (z*t)) (μ:=volume) J 0 1

theorem scaled_identity (P : ℝ→ℝ) (z : ℝ) : scaled P z=z^3*profile P z := by
  have C:=intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun w:ℝ=>w^2*P w) z
  simp only [smul_eq_mul,mul_zero,mul_one] at C
  change _=scaled P z at C
  have D : (∫t in (0:ℝ)..1,(z*t)^2*P (z*t))=z^2*profile P z := by
    unfold profile; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _; ring
  rw [D] at C; rw [←C]; ring

theorem profile_zero (P : ℝ→ℝ) : profile P 0=P 0/3 := by
  have I : (∫t in (0:ℝ)..1,t^2)=1/3 := by
    norm_num
  unfold profile; simp only [zero_mul]; rw [intervalIntegral.integral_mul_const,I]; ring

theorem scaled_d {P : ℝ→ℝ} (C : Continuous P) (z : ℝ) : HasDerivAt (scaled P) (z^2*P z) z := by
  have I:=(continuous_id.pow 2).mul C
  exact intervalIntegral.integral_hasDerivAt_right (I.intervalIntegrable 0 z) I.stronglyMeasurable.stronglyMeasurableAtFilter I.continuousAt

theorem profile_d {P : ℝ→ℝ} (C : Continuous P) {z : ℝ} (Z : z≠0) :
    HasDerivAt (profile P) ((P z-3*profile P z)/z) z := by
  have E : profile P =ᶠ[𝓝 z] (fun w=>scaled P w/w^3) := by
    filter_upwards [eventually_ne_nhds Z] with w W; rw [scaled_identity]; field_simp [W]
  have H:=(scaled_d C z).fun_div ((hasDerivAt_id' z).fun_pow 3) (pow_ne_zero 3 Z)
  apply (H.congr_of_eventuallyEq E).congr_deriv; rw [scaled_identity]; field_simp [Z] <;> ring

theorem prescribed_current {P : ℝ→ℝ} (C : Continuous P) : normalCurrent (profile P)=P := by
  funext z; by_cases Z:z=0
  · subst z; unfold normalCurrent; rw [profile_zero]; ring
  · unfold normalCurrent; rw [(profile_d C Z).deriv]; field_simp [Z] <;> ring

theorem solved_current {c : ℝ→ℝ} (C : Continuous c) (L G b z : ℝ) :
    HasDerivAt (charge L G b c) (-8*π*G*L^2*c z) z := by
  have U:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 z) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  apply ((U.const_mul (8*π*G*L^2)).const_sub (3*b)).congr_deriv; ring

theorem inverse_constraint {c : ℝ→ℝ} (C : Continuous c) (L G b : ℝ) :
    let h:=profile (charge L G b c)
    NormalizableFG h := by
  have P : Continuous (charge L G b c) := continuous_iff_continuousAt.mpr fun z=>(solved_current C L G b z).continuousAt
  have D : deriv (charge L G b c)=(fun z=> -8*π*G*L^2*c z) := funext fun z=>(solved_current C L G b z).deriv
  dsimp only
  refine ⟨profile_cont P,fun z Z=>(profile_d P Z.ne').differentiableAt,?_,?_,?_⟩
  · rw [prescribed_current P]; exact P.continuousOn
  · rw [prescribed_current P]; exact fun z _=>(solved_current C L G b z).differentiableAt
  · rw [prescribed_current P,D]; exact RadialDensity.of_cont (C.const_mul _)

theorem boundary_coefficient (L G b : ℝ) (c : ℝ→ℝ) : profile (charge L G b c) 0=b := by
  rw [profile_zero]; simp [charge]

theorem reproduced_source {L G : ℝ} (LP : 0<L) (GP : 0<G) {c : ℝ→ℝ} (C : Continuous c) (b : ℝ) :
    fgMatter L G (profile (charge L G b c))=c := by
  have P : Continuous (charge L G b c) := continuous_iff_continuousAt.mpr fun z=>(solved_current C L G b z).continuousAt
  funext z; unfold fgMatter; rw [prescribed_current P,(solved_current C L G b z).deriv]
  field_simp [LP.ne',GP.ne',pi_ne_zero] <;> ring

theorem canonical_solution {L G R : ℝ} (LP : 0<L) (GP : 0<G) (rp : 0<R) {c : ℝ→ℝ} (C : Continuous c) (b : ℝ) :
    let h:=profile (charge L G b c)
    HasDerivAt (entropicArea L G R h) (boundaryModular R (CFTDensity L G b)-modularRaw L R c) 0 := by
  have H:=constraint_implies_first_law LP GP (inverse_constraint C L G b)
    (show EqOn c (fgMatter L G (profile (charge L G b c))) (Ioi 0) by rw [reproduced_source LP GP C]; exact fun _ _=>rfl) rp
  unfold DiskBalance at H; rwa [boundary_coefficient] at H

#print axioms prescribed_current
#print axioms inverse_constraint
#print axioms canonical_solution
end AdS4CFT3.BulkDiskModular.Reconstruction
