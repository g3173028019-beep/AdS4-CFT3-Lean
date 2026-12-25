import AdS4CFT3.DiskBlackBraneFlux

/-!
# Nonperturbative depth barrier for an extremal thermal disk

For a smooth anchored rotational extremal graph in the exterior of the
neutral planar black brane, the conjugate momentum is increasing and is
zero at the smooth axis. Inserting its sign into the exact quadratic
Legendre relation yields a differential barrier, and hence

`exp(-3u(t)) ≥ 1 + 3 m t⁵/5`.

At the tip this is an explicit strict penetration bound for positive
mass. No linearized metric, perturbative surface, or existence or
uniqueness of the nonlinear boundary-value solution is assumed/proved.
The variational equation is an explicit premise in classical strong form;
both of its derivatives were derived from the unexpanded area.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def radialFlux (m : ℝ) (u p : ℝ → ℝ) (t : ℝ) : ℝ :=
  momentum t (load m t (u t)) (p t)

/-- A classical radial extremal entirely in the exterior. Regularity at
the axis asks only that the graph slope extend continuously there. The
coordinate singularity at the boundary is excluded for that slope. -/
structure Extremal (m : ℝ) (u p : ℝ → ℝ) : Prop where
  anchored : u 0 = 0
  continuous : ContinuousOn u (Icc 0 1)
  regular : ContinuousOn p (Ioc 0 1)
  tangent : ∀ t ∈ Ioo 0 1, HasDerivAt u (p t) t
  exterior : ∀ t ∈ Ioc 0 1, load m t (u t) < 1
  equation : ∀ t ∈ Ioo 0 1, HasDerivAt (radialFlux m u p)
    (force t (load m t (u t)) (p t)) t

theorem path_load_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t => load m t (u t)) (Ioc 0 1) := by
  have cu : ContinuousOn u (Ioc 0 1) := s.continuous.mono Ioc_subset_Icc_self
  unfold load
  fun_prop

theorem path_ang_cont : Continuous ang := by unfold ang; fun_prop

theorem path_taper_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t => taper t (load m t (u t))) (Ioc 0 1) :=
  continuousOn_const.sub (path_ang_cont.continuousOn.mul (path_load_cont s))

theorem path_gram_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t => gram t (load m t (u t)) (p t)) (Ioc 0 1) := by
  have d : ContinuousOn (fun t => 1-load m t (u t)) (Ioc 0 1) :=
    continuousOn_const.sub (path_load_cont s)
  exact (((path_ang_cont.continuousOn.mul
    ((continuousOn_const.add (continuousOn_id.mul s.regular)).pow 2)).div d
    (fun t ht => (sub_pos.mpr (s.exterior t ht)).ne')).add
    (((path_ang_cont.continuousOn.mul s.regular).sub continuousOn_id).pow 2))

theorem path_gram_pos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < gram t (load m t (u t)) (p t) := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact gram_pos ⟨ht.1,h⟩ (s.exterior t ht) (p t)
  · subst t; rw [axis_gram]; norm_num

theorem flux_continuous {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (radialFlux m u p) (Ioc 0 1) := by
  have hf : ∀ t ∈ Ioc (0:ℝ) 1, 1-load m t (u t) ≠ 0 :=
    fun t ht => (sub_pos.mpr (s.exterior t ht)).ne'
  have den : ContinuousOn (fun t => 1-load m t (u t)) (Ioc 0 1) :=
    continuousOn_const.sub (path_load_cont s)
  have A := (path_ang_cont.continuousOn.mul (path_taper_cont s)).div den hf
  have B := ((path_ang_cont.continuousOn.mul continuousOn_id).mul (path_load_cont s)).div den hf
  apply ((A.mul s.regular).add B).div
  · exact (continuousOn_id.pow 2).mul (continuous_sqrt.comp_continuousOn (path_gram_cont s))
  · intro t ht
    exact (mul_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr (path_gram_pos s ht))).ne'

theorem load_nonneg {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (u : ℝ) :
    0 ≤ load m t u := by unfold load; positivity

/-- The smooth cap has zero radial flux, not a separately imposed
boundary condition. This fixes the direction of the momentum
inequality between an interior point and the cap. -/
theorem radialFlux_nonpos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : radialFlux m u p a ≤ 0 := by
  have sub : Icc a 1 ⊆ Ioc (0:ℝ) 1 := fun _ ht => ⟨ha.1.trans_le ht.1,ht.2⟩
  have mono : MonotoneOn (radialFlux m u p) (Icc a 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a 1) ((flux_continuous s).mono sub)
    · intro t ht
      rw [interior_Icc] at ht
      exact (s.equation t ⟨ha.1.trans ht.1,ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have H : t ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans ht.1,ht.2⟩
      rw [(s.equation t H).deriv]
      exact force_nonneg H (load_nonneg hm H.1.le _) _
  have bound := mono (show a ∈ Icc a 1 from ⟨le_rfl,ha.2⟩)
    (show 1 ∈ Icc a 1 from ⟨ha.2,le_rfl⟩) ha.2
  simpa only [radialFlux,axis_momentum] using bound

theorem slope_times_taper {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    taper t (load m t (u t))*p t ≤ -t*load m t (u t) := by
  let k := load m t (u t)
  have H : momentum t k (p t) ≤ 0 :=
    radialFlux_nonpos s hm ⟨ht.1,ht.2.le⟩
  have hk : k < 1 := s.exterior t ⟨ht.1,ht.2.le⟩
  have N : coeffA t k*p t + coeffB t k ≤ 0 := by
    have D := denom_pos ht hk (p t)
    have h := (div_le_iff₀ D).mp H
    simpa using h
  have E : coeffA t k*p t+coeffB t k =
      (ang t/(1-k))*(taper t k*p t+t*k) := by
    unfold coeffA coeffB
    ring
  rw [E] at N
  have pos := div_pos (ang_pos ht) (sub_pos.mpr hk)
  have W := nonpos_of_mul_nonpos_right N pos
  dsimp [k] at W
  linarith

theorem slope_barrier {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    p t ≤ -m * exp (3*u t) * t^4 := by
  let k := load m t (u t)
  have k0 : 0 ≤ k := load_nonneg hm ht.1.le _
  have hk : k < 1 := s.exterior t ⟨ht.1,ht.2.le⟩
  have P : taper t k*p t ≤ -t*k := slope_times_taper s hm ht
  have D := taper_pos ht hk
  have hD : taper t k ≤ 1 := by
    unfold taper
    linarith [mul_nonneg (ang_pos ht).le k0]
  have tk := mul_nonneg ht.1.le k0
  have pp : p t ≤ 0 :=
    nonpos_of_mul_nonpos_right (P.trans (by linarith)) D
  have M := mul_le_mul_of_nonpos_right hD pp
  have E : -t*k = -m * exp (3*u t) * t^4 := by unfold k load; ring
  linarith

def radialBarrier (m : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-(3*u t)) - (3*m/5)*t^5

theorem barrier_monotone {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m) :
    MonotoneOn (radialBarrier m u) (Icc 0 1) := by
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (radialBarrier m u)
      (-3*p t*exp (-(3*u t))-3*m*t^4) t := by
    apply (((((s.tangent t ht).const_mul 3).neg).exp).fun_sub
      (((hasDerivAt_id' t).fun_pow 5).const_mul (3*m/5))).congr_deriv
    simp only [Pi.neg_apply]
    ring
  have cu := s.continuous
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold radialBarrier
    fun_prop
  · intro t ht
    rw [interior_Icc] at ht
    exact (d t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(d t ht).deriv]
    have h := mul_le_mul_of_nonneg_right (slope_barrier s hm ht) (exp_pos (-(3*u t))).le
    have cancel : exp (3*u t) * exp (-(3*u t)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have eq : (-m * exp (3*u t) * t^4)*exp (-(3*u t)) = -m*t^4 := by
      calc
        _ = (-m*t^4) * (exp (3*u t)*exp (-(3*u t))) := by ring
        _ = _ := by rw [cancel,mul_one]
    rw [eq] at h
    linarith

theorem exp_depth_bound {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1+(3*m/5)*t^5 ≤ exp (-(3*u t)) := by
  have H := barrier_monotone s hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) ht ht.1
  simp [radialBarrier,s.anchored] at H
  linarith

/-- No smooth positive-mass extremal can coincide with or bulge outside
the vacuum hemisphere at any non-boundary ray. -/
theorem logRadius_negative {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 < m)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : u t < 0 := by
  have H := exp_depth_bound s hm.le ⟨ht.1.le,ht.2⟩
  have hplus : 0 < (3*m/5)*t^5 := by have := ht.1; positivity
  have z : exp 0 < exp (-(3*u t)) := by rw [exp_zero]; linarith
  have v := exp_lt_exp.mp z
  linarith

/-- Cubed radius version works without fractional-power conventions. -/
theorem radius_cube_bound {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1+(3*m/5)*t^5)*(exp (u t))^3 ≤ 1 := by
  have e : (exp (u t))^3 = exp (3*u t) := by rw [←Real.exp_natCast_mul]; norm_num
  rw [e]
  have h := mul_le_mul_of_nonneg_right (exp_depth_bound s hm ht) (exp_pos (3*u t)).le
  rwa [←exp_add,neg_add_cancel,exp_zero] at h

/-- Dimensionful tip: (z_*=R\exp u(1)), (m=M R^3). -/
theorem tip_depth {M R : ℝ} {u p : ℝ → ℝ} (s : Extremal (M*R^3) u p)
    (hM : 0 ≤ M) (hR : 0 < R) :
    (1+3*M*R^3/5) * (R*exp (u 1))^3 ≤ R^3 := by
  have h := radius_cube_bound s (mul_nonneg hM (pow_nonneg hR.le 3))
    (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  norm_num only [one_pow,mul_one] at h
  have E := mul_le_mul_of_nonneg_right h (pow_nonneg hR.le 3)
  calc
    _ = ((1+3*(M*R^3)/5)*exp (u 1)^3)*R^3 := by ring
    _ ≤ _ := by simpa using E

#print axioms radialFlux_nonpos
#print axioms slope_barrier
#print axioms exp_depth_bound
#print axioms tip_depth
end AdS4CFT3.DiskThermal.BlackBrane
