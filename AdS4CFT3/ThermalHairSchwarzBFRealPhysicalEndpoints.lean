import AdS4CFT3.ThermalHairSchwarzBFPositiveIncomingBranch
import AdS4CFT3.ThermalHairSchwarzBFRealRobinThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The physical future-horizon and strong BF data for the real Weyl theorem

For positive real growth, divide the two ordinary BF master fields
by the same strictly positive optical phase. Their limits are
R^(3/2) times the scalar's tip amplitude and sqrt(R) times z times
that amplitude. A future-normal derivative does not need a sign
assumption. At infinity the ordinary BF normal N and master
momentum P have P=(f/r²)N: the actual metric falloff makes their
strong logarithmic remainders equivalent.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealWeyl
open Set Filter Real
open scoped Topology

def advancedMaster (phase a : ℝ→ℝ) (r : ℝ):=r*sqrt r*phase r*a r
def advancedMomentum (R z : ℝ) (phase a normal : ℝ→ℝ) (r : ℝ):=
  phase r*sqrt r*(f R r*normal r+z*a r+(3/2)*f R r/r*a r)

theorem horizon_f_zero {R : ℝ} (rp : 0<R):Tendsto (f R) (𝓝[>]R) (𝓝 0):=by
  have c:ContinuousAt (f R) R:=by unfold f;fun_prop (disch:=exact rp.ne')
  have z:f R R=0:=by dsimp [f];field_simp [rp.ne'] <;> ring
  rw [←z];exact c.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_positive_horizon {R z : ℝ} (rp : 0<R) (zp : 0<z)
    {phase a n : ℝ→ℝ} {a₀ j₀ : ℝ} (ap : 0<a₀)
    (phase_pos : ∀ᶠ r in 𝓝[>]R,0<phase r)
    (A : Tendsto a (𝓝[>]R) (𝓝 a₀)) (J : Tendsto n (𝓝[>]R) (𝓝 j₀)) :
    ∀ᶠ r in 𝓝[>]R,0<advancedMaster phase a r ∧ 0<advancedMomentum R z phase a n r:=by
  have r:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have S:=horizon_f_zero rp
  have B:Tendsto (fun t : ℝ=>f R t*n t+z*a t+(3/2)*f R t/t*a t) (𝓝[>]R) (𝓝 (z*a₀)):=by
    have C:=((S.mul J).add (A.const_mul z)).add (((S.const_mul (3/2:ℝ)).div r rp.ne').mul A)
    simpa using C
  have posB:=B.eventually (Ioi_mem_nhds (mul_pos zp ap))
  have posA:=A.eventually (Ioi_mem_nhds ap)
  filter_upwards [phase_pos,posB,posA,self_mem_nhdsWithin (s:=Ioi R) (a:=R)] with t k q j er
  have h:=rp.trans er
  exact ⟨mul_pos (mul_pos (mul_pos h (sqrt_pos.mpr h)) k) j,mul_pos (mul_pos k (sqrt_pos.mpr h)) q⟩

theorem actual_growth_horizon_zero {R z : ℝ} (rp : 0<R) {phase a n : ℝ→ℝ} {a₀ j₀ : ℝ}
    (S : Tendsto phase (𝓝[>]R) (𝓝 0)) (A : Tendsto a (𝓝[>]R) (𝓝 a₀))
    (J : Tendsto n (𝓝[>]R) (𝓝 j₀)) :
    Tendsto (advancedMaster phase a) (𝓝[>]R) (𝓝 0) ∧ Tendsto (advancedMomentum R z phase a n) (𝓝[>]R) (𝓝 0):=by
  have r:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F:=horizon_f_zero rp
  have B:=((F.mul J).add (A.const_mul z)).add (((F.const_mul (3/2:ℝ)).div r rp.ne').mul A)
  constructor
  · unfold advancedMaster;simpa using ((r.mul r.sqrt).mul S).mul A
  · unfold advancedMomentum;simpa using (S.mul r.sqrt).mul B

theorem physical_log_limit {μ : ℝ} (mp : 0<μ) : LogLimit (fun r=>log (r/μ)):=by
  have l:Tendsto (fun r=>log (r/μ)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  exact ⟨l.eventually (eventually_ne_atTop 0),tendsto_inv_atTop_zero.comp l⟩

theorem speed_relative_limit (R : ℝ):
    Tendsto (fun r=>f R r/r^2) atTop (𝓝 1):=by
  have i:Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have h:=(tendsto_const_nhds (x:=(1:ℝ))).sub (i.pow 2) |>.sub ((i.pow 3).const_mul (R*(R^2-1)))
  apply (show Tendsto (fun r : ℝ=>1-(r⁻¹)^2-R*(R^2-1)*(r⁻¹)^3) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;dsimp [f];field_simp [n] <;> ring

theorem logarithmic_speed_tail {μ : ℝ} (mp : 0<μ) (R : ℝ):
    Tendsto (fun r=>log (r/μ)*(f R r/r^2-1)) atTop (𝓝 0):=by
  have j:Tendsto (fun r : ℝ=>log r/r) atTop (𝓝 0):=by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have d:=j.sub (tendsto_inv_atTop_zero.const_mul (log μ))
  have a:=(d.mul tendsto_inv_atTop_zero).neg
  have b:=((d.mul (tendsto_inv_atTop_zero.pow 2)).const_mul (R*(R^2-1)))
  apply (show Tendsto (fun r : ℝ=>-((log r/r-log μ*r⁻¹)*r⁻¹)-
      R*(R^2-1)*((log r/r-log μ*r⁻¹)*(r⁻¹)^2)) atTop (𝓝 0) by simpa using a.sub b).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  rw [log_div h.ne' mp.ne'];dsimp [f];field_simp [h.ne'] <;> ring

theorem strong_momentum_trace {R μ : ℝ} (mp : 0<μ) {Y N : ℝ→ℝ} {a b : ℝ}
    (H : StrongBF (fun r=>log (r/μ)) Y N a b) :
    StrongBF (fun r=>log (r/μ)) Y (fun r=>f R r/r^2*N r) a b:=by
  refine ⟨H.finite,?_⟩
  have e:=((speed_relative_limit R).mul H.normal).add ((logarithmic_speed_tail mp R).mul_const a)
  apply (show Tendsto (fun r : ℝ=>f R r/r^2*(log (r/μ)*(N r-a))+log (r/μ)*(f R r/r^2-1)*a) atTop (𝓝 0) by simpa using e).congr'
  filter_upwards with r;ring

#print axioms actual_positive_horizon
#print axioms actual_growth_horizon_zero
#print axioms strong_momentum_trace
end AdS4CFT3.Scalar.Thermal.BF.RealWeyl
