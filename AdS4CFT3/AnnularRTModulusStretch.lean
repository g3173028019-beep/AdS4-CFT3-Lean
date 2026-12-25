import AdS4CFT3.AnnularRTLargeGap

/-!
# Compressing or stretching the logarithmic boundary gap

Multiplication of the cyclic log-scale coordinate by k>0 changes the
circle modulus by exactly k and leaves the polar height path unchanged.
Compression decreases the integrand, while stretching admits a
quadratic upper bound relative to the zero-gap path. The cancellation
in the latter bound is essential: bounding by k times the full area
would multiply the ultraviolet divergence and give no finite estimate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def MeridianCurve.stretch (c : MeridianCurve) (k : ℝ) : MeridianCurve :=
  ⟨c.height,fun s=>k*c.logScale s,c.heightRate,fun s=>k*c.scaleRate s⟩

theorem stretched_good {a δ : ℝ} {c : MeridianCurve} {D : MeridianCuts} (G : D.good c a δ) (k : ℝ) :
    D.good (c.stretch k) a δ := by
  obtain ⟨o,p,C,T,top,L,R⟩ := G
  refine ⟨o,p,⟨?_,C.2.1,continuousOn_const.mul C.2.2⟩,T,top,L,R⟩
  intro s S; exact ⟨(C.1 s S).1,(C.1 s S).2.const_mul k⟩

theorem stretched_width (c : MeridianCurve) (D : MeridianCuts) (k δ : ℝ) :
    D.width (c.stretch k) δ=k*D.width c δ := by unfold MeridianCuts.width MeridianCurve.stretch; dsimp; ring

theorem stretched_approaches {a w : ℝ} {c : MeridianCurve} {D : MeridianCuts} (U : D.approaches c a w) (k : ℝ) :
    D.approaches (c.stretch k) a (k*w) := by
  refine ⟨U.1.mono (fun _ h=>stretched_good h k),U.2.1,U.2.2.1,?_⟩
  have h := U.2.2.2.const_mul k; rw [show k*(2*w)=2*(k*w) by ring] at h
  exact h.congr (fun δ=>(stretched_width c D k δ).symm)

theorem compression_cost {t k : ℝ} (T : t∈Ioo (0:ℝ) 1) (K : k∈Icc (0:ℝ) 1) (v w : ℝ) :
    meridianLength t v (k*w)≤meridianLength t v w := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sqrt_le_sqrt; apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ (ang_pos T).le
  rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg w) (pow_le_one₀ K.1 K.2)

theorem stretching_cost {t k : ℝ} (T : t∈Ioo (0:ℝ) 1) (K : 1≤k) (v w : ℝ) :
    meridianLength t v (k*w)≤k^2*meridianLength t v w-(k^2-1)*meridianLength t v 0 := by
  let B := sqrt (v^2)
  let C := sqrt (v^2+ang t*w^2)
  let J := sqrt (v^2+ang t*(k*w)^2)
  have aux : 0≤ang t*w^2 := mul_nonneg (ang_pos T).le (sq_nonneg _)
  have BC : B≤C := sqrt_le_sqrt (le_add_of_nonneg_right aux)
  have C0 : 0≤C := sqrt_nonneg _
  have k2 : 0≤k^2-1 := by nlinarith only [K,sq_nonneg (k-1)]
  have RHS : 0≤k^2*C-(k^2-1)*B := by nlinarith only [C0,mul_nonneg k2 (sub_nonneg.mpr BC)]
  have CS : C^2=v^2+ang t*w^2 := sq_sqrt (add_nonneg (sq_nonneg _) aux)
  have BS : B^2=v^2 := sq_sqrt (sq_nonneg _)
  have JS : J^2=v^2+ang t*(k*w)^2 := sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (ang_pos T).le (sq_nonneg _)))
  have E : (k^2*C-(k^2-1)*B)^2-J^2=k^2*(k^2-1)*(C-B)^2 := by
    linear_combination (norm:=ring_nf) k^2*CS-(k^2-1)*BS-JS
  have h : J≤k^2*C-(k^2-1)*B := (sq_le_sq₀ (sqrt_nonneg _) RHS).mp
    (by linarith only [E,mul_nonneg (mul_nonneg (sq_nonneg k) k2) (sq_nonneg (C-B))])
  unfold meridianLength; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
  calc _ ≤ (k^2*C-(k^2-1)*B)/t^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
       _ = _ := by dsimp [B,C]; ring

theorem stretch_cut_integrable {a δ : ℝ} {c : MeridianCurve} {D : MeridianCuts}
    (G : D.good c a δ) (k : ℝ) : IntervalIntegrable (c.stretch k).cost volume (D.left δ) (D.right δ) := by
  obtain ⟨o,p,C,T,_,_,_⟩ := stretched_good G k
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (o.trans p)]
  exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)

theorem compressed_renormalized {a δ k : ℝ} (A : a∈Ioo (0:ℝ) 1) {c : MeridianCurve} {D : MeridianCuts}
    (G : D.good c a δ) (K : k∈Icc (0:ℝ) 1) : D.renormalized (c.stretch k) a δ≤D.renormalized c a δ := by
  have G' := G
  obtain ⟨o,p,C,T,_,_,_⟩ := G
  have J : ContinuousOn c.cost (uIcc (D.left δ) (D.right δ)) := by
    rw [uIcc_of_le (o.trans p)]; exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)
  have H := intervalIntegral.integral_mono_on (μ:=volume) (o.trans p) (stretch_cut_integrable G' k) J.intervalIntegrable
    (fun s S=>compression_cost (show c.height s∈Ioo (0:ℝ) 1 from ⟨(T s S).1,(T s S).2.trans_lt A.2⟩) K (c.heightRate s) (c.scaleRate s))
  unfold MeridianCuts.renormalized MeridianCuts.regulated; linarith

theorem stretched_renormalized {a δ k : ℝ} (A : a∈Ioo (0:ℝ) 1) {c : MeridianCurve} {D : MeridianCuts}
    (G : D.good c a δ) (K : 1≤k) :
    D.renormalized (c.stretch k) a δ≤k^2*D.renormalized c a δ-(k^2-1)*D.renormalized (c.stretch 0) a δ := by
  have G' := G
  obtain ⟨o,p,C,T,_,_,_⟩ := G
  have J : ContinuousOn c.cost (uIcc (D.left δ) (D.right δ)) := by
    rw [uIcc_of_le (o.trans p)]; exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)
  let z := c.stretch 0
  have kz := stretch_cut_integrable G' 0
  have r := (J.intervalIntegrable (μ:=volume)).const_mul (k^2)
  have l := kz.const_mul (k^2-1)
  have H := intervalIntegral.integral_mono_on (μ:=volume) (o.trans p) (stretch_cut_integrable G' k) (r.sub l)
    (fun s S=>by
      have V := stretching_cost (show c.height s∈Ioo (0:ℝ) 1 from ⟨(T s S).1,(T s S).2.trans_lt A.2⟩) K (c.heightRate s) (c.scaleRate s)
      simpa only [MeridianCurve.cost,MeridianCurve.stretch,zero_mul] using V)
  rw [intervalIntegral.integral_sub r l,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  unfold MeridianCuts.renormalized MeridianCuts.regulated; linarith

#print axioms compressed_renormalized
#print axioms stretched_renormalized
end AdS4CFT3.AnnularRT
