import AdS4CFT3.DiskBlackBraneCap
import Mathlib.Topology.Order.Compact

/-!
# No radial folding of the smooth thermal disk

It is not a consequence of "graph in angle" alone that bulk depth
increases inward: its derivative contains `1+t p`. Here the exact
Euler equation rules out a zero by a one-sided crossing argument.
The canonical momentum at a would-be fold is independent of the brane
mass. Its running threshold has positive derivative, whereas the true
force vanishes at a fold. The final sign follows from regularity at
the cap, not an imposed positivity condition on the height derivative.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def incline (p : ℝ → ℝ) (t : ℝ) : ℝ := 1+t*p t

/-- Momentum of a slope with zero bulk height derivative. -/
def turnFlux (t : ℝ) : ℝ := 1-1/t^2

theorem turn_value {t k : ℝ} (ht : 0 < t) (hk : k < 1) :
    momentum t k (-1/t) = turnFlux t := by
  have f : 1-k ≠ 0 := (sub_pos.mpr hk).ne'
  have J : 1+t*(-1/t)=0 := by field_simp [ht.ne']; norm_num
  have A : ang t*(-1/t)-t = -1/t := by unfold ang; field_simp [ht.ne']; ring
  have G : gram t k (-1/t) = (-1/t)^2 := by simp [gram,J,A]
  have S : sqrt (gram t k (-1/t))=1/t := by
    rw [G,Real.sqrt_sq_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ)≤0) ht.le)]
    ring
  unfold momentum turnFlux coeffA coeffB taper ang
  rw [S]
  field_simp [ht.ne',f] <;> ring

theorem zero_of_incline {p : ℝ → ℝ} {t : ℝ} (ht : 0<t) (h : incline p t=0) :
    p t = -1/t := by
  apply (eq_div_iff ht.ne').mpr
  unfold incline at h
  linarith only [h, mul_comm t (p t)]

theorem turnFlux_deriv {t : ℝ} (ht : 0<t) :
    HasDerivAt turnFlux (2/t^3) t := by
  apply (((hasDerivAt_const t (1:ℝ)).fun_div ((hasDerivAt_id' t).fun_pow 2)
    (pow_ne_zero 2 ht.ne')).const_sub 1).congr_deriv
  field_simp [ht.ne'] <;> ring

theorem momentum_above_turn {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : 0 < incline p t) :
    turnFlux t < radialFlux m u p t := by
  have L := s.exterior t ⟨ht.1,ht.2.le⟩
  rw [←turn_value ht.1 L]
  apply momentum_strictMono ht L
  apply (div_lt_iff₀ ht.1).mpr
  unfold incline at h
  linarith only [h, mul_comm t (p t)]

theorem incline_pos {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p)
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : 0 < incline p a := by
  have cap : 0 < incline p 1 := by
    rw [incline,axis_slope s,one_mul]
    linarith [s.exterior 1 ⟨zero_lt_one,le_rfl⟩]
  by_contra hn
  have a0 := le_of_not_gt hn
  have sub : Icc a 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨ha.1.trans_le h.1,h.2⟩
  have C : ContinuousOn (incline p) (Icc a 1) :=
    continuousOn_const.add (continuousOn_id.mul (s.regular.mono sub))
  let K := Icc a 1 ∩ incline p ⁻¹' Iic 0
  have compactK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (C.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨x,hx⟩ := compactK.exists_isGreatest
    (show K.Nonempty from ⟨a,⟨⟨le_rfl,ha.2⟩, a0⟩⟩)
  have xacc : x ∈ Icc a 1 := hx.1.1
  have x0 : incline p x ≤ 0 := hx.1.2
  have xlt : x<1 := lt_of_le_of_ne xacc.2 (fun eq => by rw [eq] at x0; exact cap.not_ge x0)
  have xp : 0<x := ha.1.trans_le xacc.1
  have xint : x ∈ Ioo (0:ℝ) 1 := ⟨xp,xlt⟩
  have next (t : ℝ) (ht : t ∈ Ioo x 1) : 0 < incline p t := by
    by_contra hc
    have mem : t ∈ K := ⟨⟨xacc.1.trans ht.1.le,ht.2.le⟩,le_of_not_gt hc⟩
    exact ht.1.not_ge (hx.2 mem)
  have xn : Icc a 1 ∈ 𝓝[>] x :=
    mem_of_superset (Ioo_mem_nhdsGT xlt) (fun _ h => ⟨xacc.1.trans h.1.le,h.2.le⟩)
  have hv : Tendsto (incline p) (𝓝[>] x) (𝓝 (incline p x)) :=
    (C x xacc).mono_of_mem_nhdsWithin xn
  have xl : 0 ≤ incline p x := by
    apply ge_of_tendsto hv
    filter_upwards [Ioo_mem_nhdsGT xlt] with t ht
    exact (next t ht).le
  have xx := le_antisymm x0 xl
  have hturn := zero_of_incline xp xx
  have xt : radialFlux m u p x=turnFlux x := by
    unfold radialFlux
    rw [hturn, turn_value xp (s.exterior x ⟨xp,xlt.le⟩)]
  have F : force x (load m x (u x)) (p x)=0 := by
    change 1+x*p x=0 at xx
    simp [force,xx]
  let W := fun t => radialFlux m u p t-turnFlux t
  have d : HasDerivAt W (-(2/x^3)) x := by
    have L := (s.equation x xint).fun_sub (turnFlux_deriv xp)
    rwa [F,zero_sub] at L
  have wz : W x=0 := sub_eq_zero.mpr xt
  have S := (hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (by simp)).mp d.hasDerivWithinAt
  have B : ∀ᶠ t in 𝓝[>] x,0 ≤ slope W x t := by
    filter_upwards [Ioo_mem_nhdsGT xlt] with t ht
    rw [slope_def_field,wz,sub_zero]
    exact div_nonneg (sub_nonneg.mpr (momentum_above_turn s ⟨xp.trans ht.1,ht.2⟩ (next t ht)).le)
      (sub_nonneg.mpr ht.1.le)
  have wrong : 0 ≤ -(2/x^3) := ge_of_tendsto S B
  have good : 0 < 2/x^3 := by positivity
  linarith

theorem height_deriv_pos {m R : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hR : 0<R)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (height R u) t := by
  have h := (((s.tangent t ht).exp).const_mul R).fun_mul (hasDerivAt_id' t)
  have eq : deriv (height R u) t = R*exp (u t)*incline p t := by
    unfold height incline
    rw [h.deriv]
    ring
  rw [eq]
  exact mul_pos (mul_pos hR (exp_pos _)) (incline_pos s ⟨ht.1,ht.2.le⟩)

/-- The whole anchored radial disk is a single-valued graph in bulk
height, including the turning axis, not merely a local polar graph. -/
theorem height_strictMono {m R : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hR : 0<R) :
    StrictMonoOn (height R u) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (continuousOn_const.mul (continuous_exp.comp_continuousOn s.continuous)).mul continuousOn_id
  · intro t ht
    rw [interior_Icc] at ht
    exact height_deriv_pos s hR ht

#print axioms incline_pos
#print axioms height_strictMono
end AdS4CFT3.DiskThermal.BlackBrane
