import AdS4CFT3.MixedPressure
import AdS4CFT3.STUTwoFilling
/-! # Independent nonlinear two-source ABJM/STU match
Take the rank and UV-cutoff limits independently (product filter).
No exchange with a complex-mass analytic continuation, entropy or phase
dominance for two real nonzero masses is asserted. -/
noncomputable section
namespace AdS4CFT3.STU.Two
open AdS4CFT3.MassGas Real Set Filter
open scoped Topology
def regulatedI (L G m w q:ℝ):=
  let a:=sqrt (1+m^2);let b:=sqrt (1-w^2)
  π*L^2/(2*G)*(regulated (pval a b) (data m (Complex.I*w) a b) q).re
theorem mixed_dictionary {k:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1)
    {R:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
    Tendsto (fun x:ℕ×ℝ=>(Mixed.F k x.1 m w-regulatedI (R x.1/2) (Gravity.reducedNewton ell (R x.1) k) m w x.2)/Tilt.size x.1)
      ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))) (𝓝 0) := by
  let a:=sqrt (1+m^2);let b:=sqrt (1-w^2)
  let c:=fun q=>regulated (pval a b) (data m (Complex.I*w) a b) q
  have hg:Tendsto (fun q=>(c q).re) (𝓝[>] 0) (𝓝 (a*b)) := by
    exact Complex.continuous_re.continuousAt.tendsto.comp (mixed_cutoff m hw)
  have hC:Tendsto (fun q=>Tilt.rate k*(c q).re) (𝓝[>] 0) (𝓝 (Tilt.rate k*(a*b))):=hg.const_mul _
  have hF:Tendsto (fun n=>Mixed.F k n m w/Tilt.size n) atTop (𝓝 (Tilt.rate k*(a*b))):=by
    simpa only [Tilt.rate,Tilt.size,a,b,mul_assoc] using Mixed.fredholm_large_N hk m hw
  have H:=(hF.comp (tendsto_fst (g:=(𝓝[>] (0:ℝ))))).sub (hC.comp (tendsto_snd (f:=(atTop:Filter ℕ))))
  rw [sub_self] at H;apply H.congr'
  have hpos:∀ᶠ x:ℕ×ℝ in ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))),0<x.1:=tendsto_fst.eventually (eventually_gt_atTop 0)
  filter_upwards [hpos] with x hx
  have hn:0<(x.1:ℝ):=by exact_mod_cast hx
  have hs:0<Tilt.size x.1:=by unfold Tilt.size;positivity
  change Mixed.F k x.1 m w/Tilt.size x.1-Tilt.rate k*(c x.2).re=_
  rw [regulatedI,action_coeff hk hx (hR _ hx) he (hf _ hx),sub_div]
  change _=_-Tilt.rate k*Tilt.size x.1*(c x.2).re/Tilt.size x.1
  field_simp
end AdS4CFT3.STU.Two
