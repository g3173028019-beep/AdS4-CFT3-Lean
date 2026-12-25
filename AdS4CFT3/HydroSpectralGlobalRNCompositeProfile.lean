import AdS4CFT3.HydroSpectralGlobalRNEuclideanScaling

/-!
# Composite Euclidean probe resolving charged diffusion and sound

The two scales x/q² and x/q enter different physical vertices. The
profile combines them without duplicating the acoustic plateau. For
diagonal bulk sources it is nonnegative, decreasing and bounded by the
static covariance. Both fixed-scale bulk limits are recovered exactly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def centralVertex (a : ℝ) (u v : Source) := u.2*v.2*(RN.horizonOverlap a)^2
def soundLaw (A t : ℝ) := A/(1+2*t^2)
def heatLaw (H d t : ℝ) := H/(d+t)
def composite (a ν : ℝ) (u v : Source) (q x : ℝ) :=
  soundLaw (acousticPlateau a ν u v) (x/q)+heatLaw (centralVertex a u v) (RN.diffWidth a) (x/q^2)

theorem acousticLaw_eq (a ν σ : ℝ) (u v : Source) :
    acousticCrossover a ν σ u v=soundLaw (acousticPlateau a ν u v) σ := by
  unfold acousticCrossover soundLaw acousticPlateau
  have d : σ^2+1/2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg σ) (by norm_num : (0:ℝ)<1/2)).ne'
  have e : 1+2*σ^2≠0 := by positivity
  field_simp [d,e]; ring

theorem thermalLaw_eq (a ν σ : ℝ) (u v : Source) :
    heatCrossover a ν σ u v=acousticPlateau a ν u v+heatLaw (centralVertex a u v) (RN.diffWidth a) σ := rfl

theorem trapezoid_static (a ν : ℝ) (u v : Source) :
    acousticPlateau a ν u v+centralVertex a u v/RN.diffWidth a=covariance a ν u v := by
  unfold acousticPlateau centralVertex covariance heatWeight; ring

theorem sound_antitone {A : ℝ} (a : 0≤A) : AntitoneOn (soundLaw A) (Ici 0) := by
  intro x hx y hy xy
  have x2:x^2≤y^2 := pow_le_pow_left₀ hx xy _
  exact div_le_div_of_nonneg_left a (by positivity) (by linarith only [x2] : 1+2*x^2≤1+2*y^2)

theorem heat_antitone {H d : ℝ} (h : 0≤H) (p : 0<d) : AntitoneOn (heatLaw H d) (Ici 0) := by
  intro x hx y hy xy
  exact div_le_div_of_nonneg_left h (add_pos_of_pos_of_nonneg p hx) (add_le_add_right xy d)

theorem charge_factors {a ν : ℝ} (ap : 0<a) (v : Source) :
    0≤acousticPlateau a ν v v ∧ 0≤centralVertex a v v := by
  constructor
  · unfold acousticPlateau RN.soundWeight; rw [mul_assoc (2*_ ),←sq]; positivity
  · unfold centralVertex; rw [←sq]; positivity

theorem composite_antitone {a ν q : ℝ} (ap : 0<a) (qp : 0<q) (v : Source) :
    AntitoneOn (composite a ν v v q) (Ici 0) := by
  obtain ⟨A,H⟩:=charge_factors (ν:=ν) ap v
  intro x hx y hy xy
  change 0≤x at hx; change 0≤y at hy
  exact add_le_add (sound_antitone A (div_nonneg hx qp.le) (div_nonneg hy qp.le)
      (div_le_div_of_nonneg_right xy qp.le)) (heat_antitone H (RN.diff_width_pos ap)
      (show 0≤x/q^2 from div_nonneg hx (sq_nonneg q)) (show 0≤y/q^2 from div_nonneg hy (sq_nonneg q)) (div_le_div_of_nonneg_right xy (sq_nonneg _)))

theorem composite_at_zero (a ν q : ℝ) (u v : Source) :
    composite a ν u v q 0=covariance a ν u v := by
  simp only [composite,soundLaw,heatLaw,zero_div,zero_pow (by decide : 2≠0),mul_zero,add_zero,div_one,trapezoid_static]

theorem composite_range {a ν q x : ℝ} (ap : 0<a) (qp : 0<q) (xp : 0≤x) (v : Source) :
    composite a ν v v q x∈Icc 0 (covariance a ν v v) := by
  obtain ⟨A,H⟩:=charge_factors (ν:=ν) ap v
  refine ⟨add_nonneg (div_nonneg A (by positivity))
    (div_nonneg H (add_nonneg (RN.diff_width_pos ap).le (div_nonneg xp (sq_nonneg _)))),?_⟩
  rw [←composite_at_zero a ν q v v]
  exact composite_antitone ap qp v (by simp : (0:ℝ)∈Ici 0) xp xp

theorem sound_continuous (A : ℝ) : Continuous (soundLaw A) :=
  continuous_const.div (continuous_const.add ((continuous_id.pow 2).const_mul 2)) (fun x=>show 1+2*x^2≠0 from by positivity)

theorem heat_infinity (H d : ℝ) : Tendsto (heatLaw H d) atTop (𝓝 0) := by
  have u:Tendsto (fun t:ℝ=>d+t) atTop atTop := by
    apply tendsto_atTop.mpr; intro x; filter_upwards [eventually_ge_atTop (x-d)] with y h; linarith
  change Tendsto (fun t:ℝ=>H/(d+t)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp u).const_mul H

theorem composite_heat_ray {a ν : ℝ} (u v : Source) (σ : ℝ) {q : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>composite a ν u v (q n) ((q n)^2*σ)) atTop (𝓝 (heatCrossover a ν σ u v)) := by
  let A:=acousticPlateau a ν u v; let H:=centralVertex a u v
  have qt:=qz.mul_const σ; rw [zero_mul] at qt
  have S:=((sound_continuous A).tendsto 0).comp qt
  have E:soundLaw A 0=A := by simp [soundLaw]
  rw [E] at S
  rw [thermalLaw_eq]
  apply (S.add_const (heatLaw H (RN.diffWidth a) σ)).congr; intro n
  unfold composite
  rw [show q n^2*σ/q n=q n*σ by field_simp [(qp n).ne'],mul_div_cancel_left₀ _ (pow_ne_zero 2 (qp n).ne')]; rfl

theorem composite_sound_ray {a ν : ℝ} (u v : Source) {σ : ℝ} (sp : 0<σ) {q : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>composite a ν u v (q n) (q n*σ)) atTop (𝓝 (acousticCrossover a ν σ u v)) := by
  let A:=acousticPlateau a ν u v; let H:=centralVertex a u v
  have pq:Tendsto q atTop (𝓝[>](0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨qz,Eventually.of_forall qp⟩
  have inf : Tendsto (fun n=>σ*(q n)⁻¹) atTop atTop := ((tendsto_inv_nhdsGT_zero.comp pq).const_mul_atTop sp)
  have t:=(heat_infinity H (RN.diffWidth a)).comp inf
  have T:=t.const_add (soundLaw A σ); rw [add_zero] at T
  rw [acousticLaw_eq]; apply T.congr; intro n
  unfold composite; rw [mul_div_cancel_left₀ _ (qp n).ne',show q n*σ/q n^2=σ*(q n)⁻¹ by field_simp [(qp n).ne']]; rfl

/-- Explicit inverse calibrations: a target below the sound plateau is
reached by a positive acoustic frequency ratio, and one above the
plateau by a positive diffusion ratio. Degenerate pure-source cases
require no divisions by a zero vertex in their accessible bands. -/
theorem sound_level {A t : ℝ} (p : 0<t) (h : t<A) : ∃s>0,soundLaw A s=t := by
  let c:=(A/t-1)/2
  have cp:0<c := div_pos (sub_pos.mpr ((one_lt_div p).mpr h)) (by norm_num)
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr cp,?_⟩
  rw [soundLaw,Real.sq_sqrt cp.le]; unfold c
  field_simp [p.ne',show 1+2*((A/t-1)/2)≠0 by change 1+2*c≠0; positivity]; ring

theorem heat_level {A H d t : ℝ} (dp : 0<d) (h₁ : A<t) (h₂ : t<A+H/d) :
    ∃s>0,A+heatLaw H d s=t := by
  have c:0<t-A := sub_pos.mpr h₁
  have hp:0<H := by
    have k:0<H/d := by linarith
    exact (div_pos_iff_of_pos_right dp).mp k
  have lt:(t-A)*d<H := (lt_div_iff₀ dp).mp (by linarith)
  refine ⟨H/(t-A)-d,sub_pos.mpr ((lt_div_iff₀ c).mpr (by linarith)),?_⟩
  rw [heatLaw,show d+(H/(t-A)-d)=H/(t-A) by ring,div_div_eq_mul_div]
  field_simp [c.ne',hp.ne']; ring

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
