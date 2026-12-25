import AdS4CFT3.ThermalHairSchwarzBFExplicitRobinGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strong BF logarithmic data of the explicit positive-growth scalar

The actual physical logarithmic renormalization scale is arbitrary.
The normal remainder multiplied by the logarithm vanishes, not just
the weaker first limit. The exact mixed boundary source vanishes for
κ=log μ while the Dirichlet source equals 2 and is nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
open Real Set Filter
open scoped Topology

def normalizedRoot (r : ℝ) :=sqrt (1-(r⁻¹)^2)
def bfNormal (r : ℝ) :=r/(f r)*push r*r

theorem ratio_root {r : ℝ} (h : 1<r) : root r=r*normalizedRoot r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have n:0≤1-r⁻¹^2:=by
    have e:0<r⁻¹:=inv_pos.mpr rp
    have f:r⁻¹<1:=inv_lt_one_of_one_lt₀ h
    nlinarith
  have a:sqrt (1-r⁻¹^2)^2=1-r⁻¹^2:=sq_sqrt n
  have b:root r^2=f r:=sq_sqrt fp.le
  have sq : (r*sqrt (1-r⁻¹^2))^2=f r:=by
    rw [mul_pow,a];dsimp [f];field_simp [rp.ne'] <;> ring
  have p':0≤r*sqrt (1-r⁻¹^2):=mul_nonneg rp.le (sqrt_nonneg _)
  have e:|root r|=|r*sqrt (1-r⁻¹^2)|:=(sq_eq_sq_iff_abs_eq_abs _ _).mp (b.trans sq.symm)
  rw [abs_of_nonneg tp.le,abs_of_nonneg p'] at e;exact e

theorem root_normalized_positive {r : ℝ} (h : 1<r) : 0<normalizedRoot r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  rw [ratio_root h] at tp
  exact pos_of_mul_pos_right tp rp.le

theorem normalized_root_limit : Tendsto normalizedRoot atTop (𝓝 1):=by
  have q:=((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.pow 2)).sqrt
  change Tendsto (fun t : ℝ=>sqrt (1-(t⁻¹)^2)) atTop (𝓝 (sqrt (1-0^2))) at q
  change Tendsto (fun t : ℝ=>sqrt (1-(t⁻¹)^2)) atTop (𝓝 1)
  simpa only [zero_pow (by decide : (2:ℕ)≠0),sub_zero,sqrt_one] using q

theorem logs_over_radius : Tendsto (fun r : ℝ=>log r/r) atTop (𝓝 0):=by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem shifted_logs_over_radius {μ : ℝ} (mp : 0<μ) :
    Tendsto (fun r : ℝ=>log (r/μ)/r) atTop (𝓝 0):=by
  have a:=logs_over_radius.sub (tendsto_inv_atTop_zero.const_mul (log μ))
  apply (show Tendsto (fun r=>log r/r-log μ*r⁻¹) atTop (𝓝 0) by simpa using a).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [log_div rp.ne' mp.ne'];field_simp [rp.ne'] <;> ring

theorem rationalized_root {r : ℝ} (h : 1<r) :
    (normalizedRoot r)⁻¹-1=(r⁻¹)^2/(normalizedRoot r*(1+normalizedRoot r)):=by
  have p:=root_normalized_positive h
  have n : normalizedRoot r^2=1-r⁻¹^2:=by
    apply sq_sqrt
    have t:=inv_pos.mpr (show 0<r by linarith)
    have b:=inv_lt_one_of_one_lt₀ h;nlinarith
  apply (eq_div_iff (mul_ne_zero p.ne' (show 1+normalizedRoot r≠0 by linarith))).mpr
  calc ((normalizedRoot r)⁻¹-1)*(normalizedRoot r*(1+normalizedRoot r))=1-normalizedRoot r^2:=by
          field_simp [p.ne'] <;> ring
    _=(r⁻¹)^2:=by rw [n];ring

theorem exact_bf_finite {μ : ℝ} (mp : 0<μ) :
    Tendsto (fun r : ℝ=>master r-2*log (r/μ)) atTop (𝓝 (2*log μ)):=by
  have e:=(logs_over_radius.mul tendsto_inv_atTop_zero).const_mul (2:ℝ)
  have d:=normalized_root_limit.mul (normalized_root_limit.const_add 1)
  have E:=((e.div d (by norm_num : (1:ℝ)*(1+1)≠0))).add (tendsto_const_nhds (x:=2*log μ))
  apply (show Tendsto (fun r : ℝ=>2*(log r/r*r⁻¹)/(normalizedRoot r*(1+normalizedRoot r))+2*log μ) atTop (𝓝 (2*log μ)) by simpa using E).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have qp:=root_normalized_positive h
  rw [log_div rp.ne' mp.ne'];unfold master;rw [ratio_root h]
  have eq:=rationalized_root h
  have C:2*r*log r/(r*normalizedRoot r)=2*log r*(normalizedRoot r)⁻¹:=by field_simp [rp.ne',qp.ne'] <;> ring
  rw [C]
  calc _=2*log r*((normalizedRoot r)⁻¹-1)+2*log μ:=by rw [eq];ring
    _= _:=by ring

def normalReading (r : ℝ):=2*r/root r-2*r*log r/(root r)^3

theorem true_bf_normal {r : ℝ} (h : 1<r) : bfNormal r=normalReading r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have sq:root r^2=f r:=sq_sqrt fp.le
  dsimp [bfNormal,normalReading,push];rw [←sq]
  field_simp [rp.ne',tp.ne'] <;> ring

theorem exact_bf_strong {μ : ℝ} (mp : 0<μ) :
    Tendsto (fun r : ℝ=>log (r/μ)*(bfNormal r-2)) atTop (𝓝 0):=by
  have N:=normalized_root_limit
  have z:=shifted_logs_over_radius mp
  have a:=((z.mul tendsto_inv_atTop_zero).const_mul (2:ℝ)).div
    (N.mul (N.const_add 1)) (by norm_num : (1:ℝ)*(1+1)≠0)
  have b:=((z.mul logs_over_radius).const_mul (2:ℝ)).div (N.pow 3) (by norm_num : (1:ℝ)^3≠0)
  apply (show Tendsto (fun r : ℝ=>2*(log (r/μ)/r*r⁻¹)/(normalizedRoot r*(1+normalizedRoot r))-
      2*(log (r/μ)/r*(log r/r))/(normalizedRoot r)^3) atTop (𝓝 0) by simpa using a.sub b).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have qp:=root_normalized_positive h
  rw [true_bf_normal h];dsimp [normalReading];rw [ratio_root h]
  have eq:=rationalized_root h
  have C:2*r/(r*normalizedRoot r)=2*(normalizedRoot r)⁻¹:=by field_simp [rp.ne',qp.ne'] <;> ring
  rw [C]
  calc _=2*log (r/μ)*((normalizedRoot r)⁻¹-1)-2*log (r/μ)*log r/(r^2*(normalizedRoot r)^3):=by
          rw [eq];field_simp [rp.ne',qp.ne'] <;> ring
    _= _:=by field_simp [rp.ne',qp.ne'] <;> ring

theorem exact_source {μ : ℝ} (mp : 0<μ) (κ : ℝ) :
    Tendsto (fun r : ℝ=>κ*2-(master r-2*log (r/μ))) atTop (𝓝 (2*(κ-log μ))) :=by
  convert (tendsto_const_nhds (x:=κ*2)).sub (exact_bf_finite mp) using 1 <;> ring

#print axioms exact_bf_finite
#print axioms exact_bf_strong
#print axioms exact_source
end AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
