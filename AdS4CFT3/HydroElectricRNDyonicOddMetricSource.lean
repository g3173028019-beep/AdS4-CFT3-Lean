import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# Matching the two axial master amplitudes to a laboratory photon source

The independent transverse boundary metric source is zero. Hence its
gauge invariant X in Schwarzschild radial gauge starts at order z³,
z=r_h/r. In the A.7 master transform X'_r is multiplied by r³:
this separately verifies that its boundary contribution still vanishes
rather than assuming it away. Non-null frequency/momentum keeps the
transverse gauge-invariant transformation regular at the UV endpoint.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd

def normalMetric (h:ℂ→ℂ) (z:ℂ):ℂ:=z^3*h z
def slopeOverRadius (h hp:ℂ→ℂ) (z:ℂ):ℂ:=3*z*h z+z^2*hp z

theorem metric_falloff {h:ℂ→ℂ} {z d:ℂ} (hd:HasDerivAt h d z):
    HasDerivAt (normalMetric h) (z*(3*z*h z+z^2*d)) z:=by
  apply ((hasDerivAt_pow 3 z).fun_mul hd).congr_deriv;ring

theorem scaled_trace {h hp:ℂ→ℂ}
    (d:∀ᶠz in 𝓝 (0:ℂ),HasDerivAt h (hp z) z)
    (hc:ContinuousAt h 0) (pc:ContinuousAt hp 0):
    Tendsto (fun z=>deriv (normalMetric h) z/z) (𝓝[≠] (0:ℂ)) (𝓝 0):=by
  have e:∀ᶠz in 𝓝[≠] (0:ℂ),deriv (normalMetric h) z/z=slopeOverRadius h hp z:=by
    filter_upwards [d.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz nz
    change z≠0 at nz;rw [(metric_falloff hz).deriv];unfold slopeOverRadius
    exact mul_div_cancel_left₀ _ nz
  have c:ContinuousAt (slopeOverRadius h hp) 0:=
    (((continuousAt_const.mul continuousAt_id).mul hc).add ((continuousAt_id.pow 2).mul pc))
  have zero:slopeOverRadius h hp 0=0:=by simp [slopeOverRadius]
  have t:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ));rw [zero] at t
  exact t.congr' (e.mono (fun _ h=>h.symm))

/-- Near the exceptional charged RN point the EJL axial transformation
does not run into the distinct light-cone degeneracy ω²−k²=0. -/
theorem nonnull_exceptional:
    (-(6/5:ℂ)^2)-(-(12/5:ℂ))=24/25 ∧ (24/25:ℂ)≠0:=by norm_num

/-- Finite-temperature EJL (A.7) in inverse radius. X'_z/z is the
rescaled metric shear; the second term of common carries an explicit z. -/
def commonAt (a μ q w z f Xs Y:ℂ):ℂ:=
  μ*q*f/(w^2-f*q^2)*Xs-(4*a)*z*f*q^2/(w^2-f*q^2)*Y

theorem zero_metric_source {f h hp Y:ℂ→ℂ}
    (d:∀ᶠz in 𝓝 (0:ℂ),HasDerivAt h (hp z) z)
    (hc:ContinuousAt h 0) (pc:ContinuousAt hp 0)
    (fc:ContinuousAt f 0) (yc:ContinuousAt Y 0) (f0:f 0=1)
    {a μ q w c:ℂ} (nonnull:w^2-q^2≠0):
    Tendsto (fun z=>(commonAt a μ q w z (f z)
      (deriv (normalMetric h) z/z) (Y z))-c*Y z)
      (𝓝[≠] (0:ℂ)) (𝓝 (-c*Y 0)):=by
  have t:=scaled_trace d hc pc
  have ft:=fc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have yt:=yc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have zt:Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have df:w^2-f 0*q^2≠0:=by rwa [f0,one_mul]
  have denominator: Tendsto (fun z:ℂ=>w^2-f z*q^2) (𝓝[≠] (0:ℂ)) (𝓝 (w^2-f 0*q^2)):=tendsto_const_nhds.sub (ft.mul_const (q^2))
  have first:=((((tendsto_const_nhds (x:=μ*q)).mul ft).div denominator df).mul t)
  have second:=((((zt.const_mul (4*a)).mul ft).mul_const (q^2)).div denominator df).mul yt
  have result: Tendsto (fun z=>(commonAt a μ q w z (f z)
      (deriv (normalMetric h) z/z) (Y z))-c*Y z) (𝓝[≠] (0:ℂ))
      (𝓝 (μ*q*f 0/(w^2-f 0*q^2)*0-((4*a)*0*f 0*q^2/(w^2-f 0*q^2)*Y 0)-c*Y 0)):=
    (first.sub second).sub (yt.const_mul c)
  simpa using result

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd

