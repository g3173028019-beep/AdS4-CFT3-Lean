import AdS4CFT3.ThermalHairSchwarzPolarDeformation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Positivity on all nonextremal compact hyperbolic Schwarzschild–AdS saddles

The physical mass parameter is μ=R(R²−1), including negative masses
when 1/√3<R<1. The potentially dangerous gravitational denominator
L=λ+2+3μ/r has no exterior zero: rL=(λ+2)(r−R)+R(λ+3R²−1).
No positive-mass restriction or large-eigenvalue approximation is needed.
Any optical primitive τ′=1/f has τ→−∞ at the nonextremal horizon;
this is proved by comparison with a logarithm rather than assumed as a
boundary behavior of a perturbation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Real
open scoped Topology

def mass (R : ℝ) :=R*(R^2-1)
def f (R r : ℝ) :=r^2-1-mass R/r
def drift (R r : ℝ) := 2*r+mass R/r^2
def ell (R lam r : ℝ) :=lam+2+3*mass R/r

theorem factor {r : ℝ} (rn : r≠0) (R : ℝ) :
    f R r=(r-R)*(r^2+r*R+R^2-1)/r := by
  dsimp [f,mass];field_simp [rn];ring

theorem physical_speed {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (er : R<r) : 0<f R r := by
  have rr:=rp.trans er
  have q:0<r^2+r*R+R^2-1:=by nlinarith [mul_pos (sub_pos.mpr er) (by linarith : 0<r+2*R)]
  rw [factor rr.ne'];exact div_pos (mul_pos (sub_pos.mpr er) q) rr

theorem physical_angular {R lam r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0≤lam) (er : R≤r) :
    0<ell R lam r := by
  have rr:=rp.trans_le er
  have e:r*ell R lam r=(lam+2)*(r-R)+R*(lam+3*R^2-1):=by
    dsimp [ell,mass];field_simp [rr.ne'];ring
  apply pos_of_mul_pos_right (a:=r) _ rr.le
  rw [e];exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sub_nonneg.mpr er)) (mul_pos rp (by linarith))

theorem physical_profile {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0≤lam) :
    VacuumProfile R lam (f R) (drift R) (ell R lam) := by
  refine ⟨rp,fun _ h=>physical_speed rp hot h,fun r e=>physical_angular rp hot lp e.le,?_,?_,?_⟩
  · intro r er
    apply ((((hasDerivAt_id' r).fun_pow 2).sub_const 1).fun_sub
      ((hasDerivAt_const r (mass R)).fun_div (hasDerivAt_id' r) (rp.trans er).ne')).congr_deriv
    dsimp [drift];ring
  · intro r er;dsimp [drift,f,ell];field_simp [(rp.trans er).ne'];ring
  · intro r er
    apply (((hasDerivAt_const r (3*mass R)).fun_div (hasDerivAt_id' r) (rp.trans er).ne').const_add (lam+2)).congr_deriv
    dsimp [ell];field_simp [(rp.trans er).ne'];ring

theorem horizon_geometry {R lam : ℝ} (rp : 0<R) :
    Tendsto (f R) (𝓝[>]R) (𝓝 0) ∧ Tendsto (ell R lam) (𝓝[>]R) (𝓝 (lam+3*R^2-1)) := by
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · have v:=((t.pow 2).sub_const 1).sub ((tendsto_const_nhds (x:=mass R)).div t rp.ne')
    rw [show R^2-1-mass R/R=0 by dsimp [mass];field_simp [rp.ne'] <;> ring] at v
    exact v
  · have v:=((tendsto_const_nhds (x:=3*mass R)).div t rp.ne').const_add (lam+2)
    rw [show lam+2+3*mass R/R=lam+3*R^2-1 by dsimp [mass];field_simp [rp.ne'] <;> ring] at v
    exact v

theorem chart_boundary (R lam : ℝ) : Tendsto (ell R lam) atTop (𝓝 (lam+2)) := by
  change Tendsto (fun r : ℝ=>lam+2+3*mass R/r) atTop (𝓝 (lam+2))
  simpa only [div_eq_mul_inv,mul_zero,add_zero] using
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (3*mass R)).const_add (lam+2)

def upperSlope (R : ℝ) :=((R+1)^2+(R+1)*R+R^2+1)/R

theorem simple_upper {R r : ℝ} (rp : 0<R) (er : R<r) (cap : r≤R+1) :
    0<upperSlope R ∧ f R r≤upperSlope R*(r-R) := by
  have rr:=rp.trans er
  have b:0<(R+1)^2+(R+1)*R+R^2+1:=by positivity
  have A:r^2+r*R+R^2-1≤(R+1)^2+(R+1)*R+R^2+1:=by
    nlinarith [sq_le_sq' (by linarith : -(R+1)≤r) cap,mul_le_mul_of_nonneg_right cap rp.le]
  refine ⟨div_pos b rp,?_⟩
  rw [factor rr.ne'];unfold upperSlope
  have g: (r^2+r*R+R^2-1)/r≤((R+1)^2+(R+1)*R+R^2+1)/R:=
    (div_le_div_of_nonneg_right A rr.le).trans (div_le_div_of_nonneg_left b.le rp er.le)
  convert mul_le_mul_of_nonneg_right g (sub_nonneg.mpr er.le) using 1 <;> ring

theorem horizon_clock {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) {τ : ℝ→ℝ}
    (clock : ∀r,R<r → HasDerivAt τ (1/f R r) r) : Tendsto τ (𝓝[>]R) atBot := by
  let b:=R+1/2;let K:=upperSlope R
  have eb:R<b:=by dsimp [b];linarith
  have kb:0<K:=(simple_upper rp eb (by dsimp [b];linarith)).1
  let U:=fun r=>τ r-K⁻¹*Real.log (r-R)
  have J (r : ℝ) (e : R<r) : HasDerivAt U (1/f R r-K⁻¹/(r-R)) r:=by
    apply ((clock r e).fun_sub ((((hasDerivAt_id' r).sub_const R).log (sub_ne_zero.mpr e.ne')).const_mul K⁻¹)).congr_deriv;ring
  have mono:MonotoneOn U (Ioc R b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc R b)
    · intro r e;exact (J r e.1).continuousAt.continuousWithinAt
    · intro r e;exact (J r (interior_subset e).1).differentiableAt.differentiableWithinAt
    · intro r e;have m:=interior_subset e;rw [(J r m.1).deriv,sub_nonneg]
      have l: r≤R+1:=by have h:=m.2;dsimp [b] at h;linarith
      have pos:=physical_speed rp hot m.1
      have one:=one_div_le_one_div_of_le pos (simple_upper rp m.1 l).2
      simpa only [K,one_div,div_eq_mul_inv,mul_inv,one_mul] using one
  have t:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (show Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R) from tendsto_id.mono_left nhdsWithin_le_nhds).sub_const R,
      by filter_upwards [self_mem_nhdsWithin] with r e;change 0<r-R;exact sub_pos.mpr (show R<r from e)⟩
  have bound:∀ᶠ r in 𝓝[>]R,τ r≤K⁻¹*Real.log (r-R)+U b:=by
    filter_upwards [Ioo_mem_nhdsGT eb] with r h
    have v:=mono ⟨h.1,h.2.le⟩ ⟨eb,le_rfl⟩ h.2.le
    change τ r-K⁻¹*Real.log (r-R)≤U b at v;linarith
  exact tendsto_atBot_mono' _ bound (((Real.tendsto_log_nhdsGT_zero.comp t).const_mul_atBot (inv_pos.mpr kb)).atBot_add tendsto_const_nhds)

#print axioms physical_profile
#print axioms horizon_clock
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
