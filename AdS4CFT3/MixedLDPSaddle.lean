import AdS4CFT3.MixedLDPTail
/-! # A microcanonical holographic comparison
The inverse-tilt source is fixed by the microscopic charge. The regulated
on-shell quantity is independently taken to the conformal boundary.
This compares an auxiliary localized eigenvalue observable, not an
operational probability law of a local quantum field. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Real Set Filter
open scoped Topology
def bulk (k:ℕ) (R:ℕ→ℝ) (ell m w:ℝ) (p:ℕ×ℝ):=
  STU.Two.regulatedI (R p.1/2) (Gravity.reducedNewton ell (R p.1) k) m w p.2/Tilt.size p.1
def boundaryWork (k:ℕ) (R:ℕ→ℝ) (ell m x:ℝ) (p:ℕ×ℝ):=
  let w:=η (amp k m) x
  w*x+bulk k R ell m w p-bulk k R ell m 0 p
lemma bulk_limit {k:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1)
    {R:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n):
    Tendsto (bulk k R ell m w) ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))) (𝓝 (-B (amp k m) w)):=by
  have hF: Tendsto (fun n=>Mixed.F k n m w/Tilt.size n) atTop (𝓝 (-B (amp k m) w)):=by
    simpa only [Tilt.size,B,amp,neg_mul,neg_neg] using Mixed.fredholm_large_N hk m hw
  have D:=STU.Two.mixed_dictionary hk m hw he hR hf
  have H:=(hF.comp (tendsto_fst (g:=(𝓝[>] (0:ℝ))))).sub D
  rw [sub_zero] at H
  apply H.congr
  intro p
  change Mixed.F k p.1 m w/Tilt.size p.1-(Mixed.F k p.1 m w-STU.Two.regulatedI (R p.1/2) (Gravity.reducedNewton ell (R p.1) k) m w p.2)/Tilt.size p.1=bulk k R ell m w p
  unfold bulk;rw [sub_div];ring
theorem microcanonical_STU {k:ℕ} (hk:0<k) (m x:ℝ)
    {R:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n):
    Tendsto (boundaryWork k R ell m x) ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))) (𝓝 (I (amp k m) x)):=by
  let r:=amp k m;let w:=η r x
  have H:=((tendsto_const_nhds (x:=w*x)).add (bulk_limit hk m (strip_eta (amp_pos hk m) x) he hR hf)).sub
    (bulk_limit hk m (by norm_num:|(0:ℝ)|<1) he hR hf)
  have heq:w*x+ -B r w- -B r 0=I r x:=by linarith only [(exposed (amp_pos hk m) x).2]
  change Tendsto _ _ (𝓝 (w*x+ -B r w- -B r 0)) at H
  rw [heq] at H;exact H
theorem rare_event_dictionary {k:ℕ} (hk:0<k) (m:ℝ) {x:ℝ} (hx:0≤x)
    {R:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n):
    Tendsto (fun p:ℕ×ℝ=>-log (P k p.1 m 0 (Ici x))/Tilt.size p.1-boundaryWork k R ell m x p)
      ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))) (𝓝 0):=by
  have H:=((tail_limit hk m hx).comp (tendsto_fst (g:=(𝓝[>] (0:ℝ))))).sub (microcanonical_STU hk m x he hR hf)
  rwa [sub_self] at H
end AdS4CFT3.MassGas.LDP
