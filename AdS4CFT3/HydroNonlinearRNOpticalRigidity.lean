import AdS4CFT3.HydroNonlinearRNPolarizedKernel

/-!
# What absence of crossings in both null-area channels would force

At fixed K two independent, measured null directions exist for the
indefinite isothermal area matrix. If neither detects a nontrivial
positive-frequency crossing, *every* absorptive polarization is
proportional to its own integrated area with the same scalar spectral
shape. This is an all-frequency falsifiable alternative, not the claim
that the factorization holds for a generic charged background.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def Bipolar (F : ℝ → ℝ) : Prop :=
  ∃x y z:ℝ,0<x ∧ 0<y ∧ 0<z ∧ z∈uIcc x y ∧ 0<F x ∧ F y<0 ∧ F z=0

theorem positive_axis_bipolar {F : ℝ → ℝ} (c : Continuous F) (even : ∀x,F (-x)=F x) (z : F 0=0)
    (p : ∃x,0<F x) (n : ∃x,F x<0) : Bipolar F := by
  obtain ⟨x,xp,h⟩:=positive_witness even z p
  have m:∃x,0< -F x := n.imp (fun x q=>neg_pos.mpr q)
  obtain ⟨y,yp,q⟩:=positive_witness (F:=fun t=> -F t) (fun t=>by rw [even]) (by simp [z]) m
  have neg:F y<0 := neg_pos.mp q
  obtain ⟨s,sm,eq⟩:=intermediate_value_uIcc c.continuousOn (mem_uIcc.mpr (Or.inr ⟨neg.le,h.le⟩))
  exact ⟨x,y,s,xp,yp,(lt_min xp yp).trans_le sm.1,sm,h,neg,eq⟩

theorem null_area_alternative {F : ℝ → ℝ} (c : Continuous F) (even : ∀x,F (-x)=F x) (z : F 0=0)
    (I : Integrable F) (m : (∫x:ℝ,F x)=0) : Bipolar F ∨ ∀x,F x=0 := by
  by_cases e:F=0
  · exact Or.inr (fun x=>congrFun e x)
  have non:¬F=ᵐ[volume] 0 := fun h=>e ((c.ae_eq_iff_eq volume continuous_const).mp h)
  obtain ⟨n,p⟩:=neither_sign I m non
  apply Or.inl; apply positive_axis_bipolar c even z
  · by_contra! no; exact p (ae_of_all _ no)
  · by_contra! no; exact n (ae_of_all _ no)

def commonShape (β α b K ω : ℝ) :=
  difference β α b K metric electricSource ω/(momentScale β K*densityShift β α b)

theorem mixed_area {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    measuredArea β α b K metric electricSource=momentScale β K*densityShift β α b := by
  rw [finite_bias_matrix bp ap lt kn]; simp [metric,electricSource]

theorem shape_calibration {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Integrable (commonShape β α b K) ∧ Continuous (commonShape β α b K) ∧
    (∫ω:ℝ,commonShape β α b K ω)=1 := by
  have d:0<momentScale β K := mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have h:=mul_pos d (density_shift_positive bp lt)
  refine ⟨(difference_sum bp ap (ap.trans lt) kn metric electricSource).1.div_const _,
    (continuous_difference bp ap (ap.trans lt) kn metric electricSource).div_const _,?_⟩
  unfold commonShape
  rw [integral_div]; change measuredArea β α b K metric electricSource/_=1
  rw [mixed_area bp ap lt kn,div_self h.ne']

theorem silent_nulls_factor {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0)
    (J : ∀ω,difference β α b K electricSource electricSource ω=0)
    (null : ∀ω,difference β α b K (mixedDetector (nullSlope β α b)) (mixedDetector (nullSlope β α b)) ω=0) :
    ∀(u:Source) (ω:ℝ),difference β α b K u u ω=commonShape β α b K ω*measuredArea β α b K u u := by
  intro u ω
  let D:=difference β α b K; let m:=momentScale β K
  let a:=pressureShift β α b; let n:=densityShift β α b
  let A:=D metric metric ω; let B:=D metric electricSource ω
  have np:0<n := density_shift_positive bp lt
  have mp:0<m := mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have e:=null ω
  rw [quadratic_difference _ _ _ _ _ (mixedDetector (nullSlope β α b)),J] at e
  change 1^2*A+2*1*(-3*a/(2*n))*B+(-3*a/(2*n))^2*0=0 at e
  simp only [one_pow,one_mul,mul_one,mul_zero,add_zero] at e
  have ratio:n*A=3*a*B := by
    field_simp [np.ne'] at e
    linear_combination (norm:=ring) e
  rw [quadratic_difference _ _ _ _ _ u,J,finite_bias_matrix bp ap lt kn]
  change u.1^2*A+2*u.1*u.2*B+u.2^2*0=B/(m*n)*(m*(3*a*u.1*u.1+n*(u.1*u.2+u.2*u.1)))
  field_simp [mp.ne',np.ne']; linear_combination (norm:=ring) u.1^2*ratio

theorem crossing_or_common_shape {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let n:=mixedDetector (nullSlope β α b)
    Bipolar (difference β α b K electricSource electricSource) ∨ Bipolar (difference β α b K n n) ∨
      ∀(u:Source) (ω:ℝ),difference β α b K u u ω=commonShape β α b K ω*measuredArea β α b K u u := by
  let n:=mixedDetector (nullSlope β α b)
  have check (u:Source) (mass:measuredArea β α b K u u=0) := null_area_alternative
    (continuous_difference bp ap (ap.trans lt) kn u u) (difference_even β α b K u u)
    (by simp [difference]) (difference_sum bp ap (ap.trans lt) kn u u).1 mass
  have j:=check electricSource (current_redistribution bp ap (ap.trans lt) kn).2
  have null:measuredArea β α b K n n=0 := by
    simpa [n] using tuned_detector_sum bp ap lt kn 0
  rcases j with c|h; exact Or.inl c
  rcases check n null with c|h'; exact Or.inr (Or.inl c)
  exact Or.inr (Or.inr (silent_nulls_factor bp ap lt kn h h'))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
