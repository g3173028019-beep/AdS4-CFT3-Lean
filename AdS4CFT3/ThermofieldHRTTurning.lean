import AdS4CFT3.ThermofieldHRTAction

/-!
# HRT turning-point potential and the membrane energy in AdS₄

A connected half-space sheet turns at the first interior root of its
radial polynomial. For a nonextremal RN brane the entire physical
branch 1<r<z_m is isolated using V'(r), without excluding charge.
The critical conserved energy is the independently normalized static
membrane speed. An exact quartic factorization resolves the turning
coordinate and displays the double root at the late-time endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane.Charged

def potential (α z : ℝ) := -lapse α z/z^4
def maxDepth (α : ℝ) := critical α 0
def turnEnergy (α r : ℝ) := sqrt (potential α r)
def distanceToCritical (α r : ℝ) := 4-(1+α)*r^3
def tipP (α r s : ℝ) :=
  let h:=1-s^2; s^2*(1+2*h+3*h^2)+distanceToCritical α r*h^3

theorem potential_formula {z : ℝ} (Z : z≠0) (α : ℝ) :
    potential α z=(1+α)/z-1/z^4-α := by unfold potential lapse f; field_simp [Z]; ring

theorem potential_d {z : ℝ} (Z : 0<z) (α : ℝ) :
    HasDerivAt (potential α) (distanceToCritical α z/z^5) z := by
  have H : HasDerivAt (fun x:ℝ=>(1+α)/x-1/x^4-α) (distanceToCritical α z/z^5) z := by
    apply ((((hasDerivAt_const z (1+α)).fun_div (hasDerivAt_id' z) Z.ne').fun_sub
      ((hasDerivAt_const z (1:ℝ)).fun_div ((hasDerivAt_id' z).fun_pow 4) (pow_ne_zero _ Z.ne'))).sub_const α).congr_deriv
    unfold distanceToCritical; field_simp [Z.ne']; ring
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds Z] with t T; exact potential_formula (show 0<t from T).ne' α

theorem max_depth_properties {α : ℝ} (A : 0≤α) (S : α<3) :
    1<maxDepth α ∧ (1+α)*(maxDepth α)^3=4 := by
  obtain ⟨p,E⟩ := cdepth_properties (v:=0) A (by norm_num)
  simp only [zero_pow (by decide : 2≠0),sub_zero,mul_one] at E
  change 1<critical α 0 ∧ _
  refine ⟨?_,E⟩
  by_contra! Z
  have N := mul_le_mul_of_nonneg_left (pow_le_one₀ p.le Z (n:=3)) (show 0≤1+α by linarith)
  rw [mul_one,E] at N
  linarith only [N,S]

theorem delta_positive {α r : ℝ} (A : 0≤α) (S : α<3) (rp : 0≤r) (lt : r<maxDepth α) :
    0<distanceToCritical α r := by
  have P := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt rp (by decide : (3:ℕ)≠0)) (show 0<1+α by linarith)
  rw [(max_depth_properties A S).2] at P
  exact sub_pos.mpr P

theorem radial_strict {α : ℝ} (A : 0≤α) (S : α<3) :
    StrictMonoOn (potential α) (Icc 1 (maxDepth α)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro z Z; exact (potential_d (zero_lt_one.trans_le Z.1) α).continuousAt.continuousWithinAt
  · intro z Z; rw [interior_Icc] at Z
    have P := zero_lt_one.trans Z.1
    rw [(potential_d P α).deriv]
    exact div_pos (delta_positive A S P.le Z.2) (pow_pos P 5)

theorem physical_turn_energy {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) :
    0<turnEnergy α r ∧ turnEnergy α r^2=potential α r := by
  have M := radial_strict A S (show (1:ℝ)∈Icc 1 (maxDepth α) from ⟨le_rfl,(max_depth_properties A S).1.le⟩)
    (Ioo_subset_Icc_self R) R.1
  have H : potential α 1=0 := by simp [potential,lapse,f] <;> ring
  rw [H] at M; exact ⟨sqrt_pos.mpr M,sq_sqrt M.le⟩

theorem energy_endpoint {α : ℝ} (A : 0≤α) : turnEnergy α (maxDepth α)=vEnt α := by
  have H := critical_spacelike (v:=0) A (by norm_num)
  simp only [zero_pow (by decide : 2≠0),zero_sub] at H
  unfold turnEnergy potential vEnt tension localDensity maxDepth lapse
  simp only [zero_pow (by decide : 2≠0),zero_sub]
  rw [sqrt_div H,show critical α 0^4=(critical α 0^2)^2 by ring,sqrt_sq (sq_nonneg _)]

theorem turn_energy_limit {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (turnEnergy α) (𝓝[<] (maxDepth α)) (𝓝 (vEnt α)) := by
  rw [←energy_endpoint A]
  exact ((potential_d (zero_lt_one.trans (max_depth_properties A S).1) α).continuousAt.sqrt).continuousWithinAt

theorem exact_radial_factor {α e r : ℝ} (R : 0<r) (E : e^2=potential α r) (h : ℝ) :
    radialPoly α e (r*h)=(1-h)*((1-h)*(1+2*h+3*h^2)+distanceToCritical α r*h^3) := by
  unfold radialPoly; rw [E]; unfold potential lapse f distanceToCritical
  field_simp [R.ne']; ring

theorem tip_factor {α e r : ℝ} (R : 0<r) (E : e^2=potential α r) (s : ℝ) :
    radialPoly α e (r*(1-s^2))=s^2*tipP α r s := by
  rw [exact_radial_factor R E]; unfold tipP; ring

theorem ordinary_tip_positive {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    {s : ℝ} (U : s∈Icc (0:ℝ) 1) : 0<tipP α r s := by
  have d := delta_positive A S (zero_lt_one.trans R.1).le R.2
  have h := sub_nonneg.mpr (pow_le_one₀ U.1 U.2 (n:=2))
  by_cases zero : s=0
  · simpa [zero,tipP] using d
  · have H : 0<1+2*(1-s^2)+3*(1-s^2)^2 := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero zero) H) (mul_nonneg d.le (pow_nonneg h 3))

theorem degenerate_tip {α : ℝ} (A : 0≤α) (S : α<3) (s : ℝ) :
    tipP α (maxDepth α) s=s^2*(1+2*(1-s^2)+3*(1-s^2)^2) := by
  simp [tipP,distanceToCritical,(max_depth_properties A S).2]

#print axioms radial_strict
#print axioms turn_energy_limit
#print axioms tip_factor
end AdS4CFT3.ThermofieldHRT
