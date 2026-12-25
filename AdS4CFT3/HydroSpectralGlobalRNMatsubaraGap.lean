import AdS4CFT3.HydroSpectralGlobalRNHydroConcentration

/-!
# Nonzero-frequency versus static Euclidean susceptibility at small momentum

Taking long wavelength at fixed x>0 kills every physical source pair.
This conclusion is uniform along *arbitrary* sequences of frequencies
separated from zero, hence over all positive thermal Matsubara indices.
Taking frequency to zero first instead gives the full susceptibility
matrix, including its mixed sign and strictly positive diagonal.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem euclidean_to_static {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (u v : Source) :
    Tendsto (euclidean ha ν u v q) (𝓝[>](0:ℝ)) (𝓝 ((boundary ha ν u v q 0).re)) := by
  have C:=(trace_differentiable (causal_analytic (ν:=ν) ap ha qn u v)).continuousOn
  have L:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝[half](0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x p; exact (show 0<x from p).le
  have t:=Complex.continuous_re.continuousAt.tendsto.comp ((C 0 (by change (0:ℝ)≤0; exact le_rfl)).tendsto.comp L)
  rw [causal_static_real ap ha qn,Complex.ofReal_re] at t
  exact t

theorem fixed_positive_longwave {a ν x : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (xp : 0<x)
    (u v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>euclidean ha ν u v (q n) x) atTop (𝓝 0) := by
  have C : Continuous (screen x) := (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const)
    (fun ω=>(add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos xp)).ne')
  have t:=mixed_weak ap ha vn u v qp qz C.aestronglyMeasurable C.continuousAt zero_le_one
    (fun ω=>by rw [Real.norm_of_nonneg (screen_bounds xp ω).1]; exact (screen_bounds xp ω).2.le)
  rw [show screen x 0=0 by simp [screen],zero_mul] at t
  have L:=t.div_const Real.pi; rw [zero_div] at L
  apply L.congr; intro n
  rw [response_integral ap ha (qp n).ne' vn xp]; field_simp

theorem zero_frequency_longwave {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>(boundary ha ν u v (q n) 0).re) atTop (𝓝 (covariance a ν u v)) := by
  have G : sameResponse (boundary ha ν u v) (measuredResponse ap ha ν u v) := exact_germ ap ha vn u v
  exact G.static qz (mixed_static ap ha vn u v qp qz)

theorem euclidean_polarization {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (u v : Source) :
    euclidean ha ν (u+v) (u+v) q x-euclidean ha ν (u-v) (u-v) q x=4*euclidean ha ν u v q x := by
  let F:=fun (p t:Source) (ω:ℝ)=>screen x ω*staticSpectrum ha ν p t q ω
  have I (p t:Source) : Integrable (F p t) := (positive_frequency_formula ap ha qn vn xp p t).1
  have e : (fun ω=>F (u+v) (u+v) ω-F (u-v) (u-v) ω)=fun ω=>4*F u v ω := by
    funext ω; unfold F; rw [←mul_sub,static_pairing ap ha qn vn]; ring
  have t:=integral_sub (I (u+v) (u+v)) (I (u-v) (u-v))
  rw [e,integral_const_mul] at t
  unfold F at t; simp only [response_integral ap ha qn vn xp] at t
  apply (mul_left_cancel₀ Real.pi_ne_zero)
  linear_combination (norm:=ring) -t

theorem euclidean_nonnegative {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (v : Source) : 0≤euclidean ha ν v v q x := by
  by_cases z:v=0
  · simp [z,euclidean,physical,causal,Optical.vertex]
  · exact (euclidean_strict ap ha qn vn xp v z).le

theorem gapped_diagonal {a ν x : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (xp : 0<x)
    (v : Source) {q y : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) (gap : ∀n,x≤y n) :
    Tendsto (fun n=>euclidean ha ν v v (q n) (y n)) atTop (𝓝 0) := by
  by_cases z:v=0
  · simp [z,euclidean,physical,causal,Optical.vertex]
  apply squeeze_zero' (Eventually.of_forall fun n=>euclidean_nonnegative ap ha (qp n).ne' vn (xp.trans_le (gap n)) v)
    _ (fixed_positive_longwave ap ha vn xp v v qp qz)
  apply Eventually.of_forall; intro n
  rcases (gap n).eq_or_lt with e|h
  · rw [e]
  · exact (strict_frequency_order ap ha (qp n).ne' vn xp h v z).le

theorem gapped_longwave {a ν x : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (xp : 0<x)
    (u v : Source) {q y : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) (gap : ∀n,x≤y n) :
    Tendsto (fun n=>euclidean ha ν u v (q n) (y n)) atTop (𝓝 0) := by
  have t:=((gapped_diagonal ap ha vn xp (u+v) qp qz gap).sub (gapped_diagonal ap ha vn xp (u-v) qp qz gap)).div_const 4
  rw [sub_zero,zero_div] at t; apply t.congr; intro n
  rw [euclidean_polarization ap ha (qp n).ne' vn (xp.trans_le (gap n))]; ring

/-- Thermal indices may themselves vary without bound. Only the zero
Matsubara index escapes the uniform long-wavelength suppression. -/
theorem nonzero_matsubara_longwave {a ν β : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (bp : 0<β)
    (u v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) (N : ℕ → ℕ)
    (npos : ∀n,N n≠0) :
    Tendsto (fun n=>euclidean ha ν u v (q n) (matsubara β (N n))) atTop (𝓝 0) := by
  apply gapped_longwave ap ha vn (x:=2*Real.pi/β) (by positivity) u v qp qz
  intro n; unfold matsubara
  calc 2*Real.pi/β=(2*Real.pi/β)*1 := (mul_one _).symm
       _≤_ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (npos n)) (by positivity)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
