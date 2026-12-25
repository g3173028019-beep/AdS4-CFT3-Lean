import AdS4CFT3.ThermalHairBaldBFExactStaticSpectrum

/-!
# Physical scalar spectral equivalence under the BF logarithmic scale

A change of BF subtraction scale must shift the mixed coupling.
The entire original physical mode predicate is invariant when
β and κ shift together by the exact log-scale contribution;
both strong physical traces survive. Thus the exact static and
growing classification is genuinely scheme-covariant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem physical_BF_scale_change {μ ν : ℝ} (mp : 0<μ) (np : 0<ν)
    {Y N : ℝ→ℝ} {a b : ℝ}
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y N a b):
    RealWeyl.StrongBF (fun r=>log (r/ν)) Y N a (b+a*log (ν/μ)):=by
  have E : ∀ᶠ r in atTop,log (r/ν)=log (r/μ)-log (ν/μ):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    rw [log_div h.ne' np.ne',log_div h.ne' mp.ne',log_div np.ne' mp.ne'];ring
  refine ⟨?_,?_⟩
  · apply (B.finite.add_const (a*log (ν/μ))).congr'
    filter_upwards [E] with r h
    rw [h];ring
  · have m:=B.momentum_limit (RealWeyl.physical_log_limit mp)
    have d:Tendsto (fun r=>N r-a) atTop (𝓝 0):=by simpa using m.sub_const a
    have L:=B.normal.sub (d.const_mul (log (ν/μ)))
    apply (show Tendsto (fun r=>log (r/μ)*(N r-a)-log (ν/μ)*(N r-a)) atTop (𝓝 0) by simpa using L).congr'
    filter_upwards [E] with r h
    rw [h];ring

def RegularPhysicalMode.changeScale {lam z μ ν κ : ℝ} (mp : 0<μ) (np : 0<ν)
    (M : RegularPhysicalMode lam z μ κ):
    RegularPhysicalMode lam z ν (κ+log (ν/μ)) where
  phi:=M.phi
  pi:=M.pi
  advanced:=M.advanced
  normal:=M.normal
  tipValue:=M.tipValue
  tipNormal:=M.tipNormal
  α₀:=M.α₀
  β₀:=M.β₀+M.α₀*log (ν/μ)
  KG:=M.KG
  regularField:=M.regularField
  regularNormal:=M.regularNormal
  horizonField:=M.horizonField
  horizonNormal:=M.horizonNormal
  BF:=physical_BF_scale_change mp np M.BF
  nontrivial:=M.nontrivial
  robin:=by rw [add_mul,M.robin];ring

theorem full_physical_scale_equivalence {lam z μ ν κ : ℝ} (mp : 0<μ) (np : 0<ν):
    Nonempty (RegularPhysicalMode lam z μ κ) ↔
      Nonempty (RegularPhysicalMode lam z ν (κ+log (ν/μ))):=by
  constructor
  · rintro ⟨M⟩;exact ⟨M.changeScale mp np⟩
  · rintro ⟨M⟩
    have h:κ+log (ν/μ)+log (μ/ν)=κ:=by
      rw [log_div np.ne' mp.ne',log_div mp.ne' np.ne'];ring
    have R:=M.changeScale np mp
    rw [h] at R
    exact ⟨R⟩

theorem full_Robin_ratio_scheme_shift (lam z : ℝ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν):
    couplingRatio lam ν z-couplingRatio lam μ z=log (ν/μ):=by
  unfold couplingRatio;rw [log_div np.ne' mp.ne'];ring

#print axioms physical_BF_scale_change
#print axioms full_physical_scale_equivalence
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
