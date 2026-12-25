import AdS4CFT3.HydroElectricRNDyonicMagneticCrossing
/-! ## Brown–York raising/lowering, source normalization and contact terms

On the metric-only slice at fixed laboratory electromagnetic source, an
analytic contact δ adds δD to a meromorphic numerator N. A nonzero
analytic θ rescales the normalizable Einstein coefficient π^t_t. The
physical zero curve may move, but the joint energy/source crossing and
its transversality are unchanged. Thus identifying a contact-subtracted
energy with the bare π^t_t is unnecessary.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.MagneticCrossing

def normalize (F:Plane→Plane) (θ δ:Plane→ℂ) (p:Plane):Plane:=
  (θ p*(F p).1+δ p*(F p).2,(F p).2)
def changeBasis (θ δ:ℂ):Plane→L[ℂ]Plane:=
  (θ • ContinuousLinearMap.fst ℂ ℂ ℂ+δ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem changeBasis_invertible {θ δ:ℂ} (nz:θ≠0):(changeBasis θ δ).IsInvertible:=by
  let back:=fun v:Plane=>((v.1-δ*v.2)/θ,v.2)
  have l:Function.LeftInverse back (changeBasis θ δ):=by
    intro v;apply Prod.ext
    · change (θ*v.1+δ*v.2-δ*v.2)/θ=v.1;field_simp [nz] <;> ring
    · rfl
  have r:Function.RightInverse back (changeBasis θ δ):=by
    intro v;apply Prod.ext
    · change θ*((v.1-δ*v.2)/θ)+δ*v.2=v.1;field_simp [nz] <;> ring
    · rfl
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr l.injective)
    (LinearMap.range_eq_top.mpr r.surjective),rfl⟩

theorem contact_normal {F:Plane→Plane} {θ δ:Plane→ℂ} {p:Plane} {L:Plane≃L[ℂ]Plane}
    (j:HasStrictFDerivAt F (L:Plane→L[ℂ]Plane) p) (a:AnalyticAt ℂ F p)
    (z:F p=0) (t:AnalyticAt ℂ θ p) (d:AnalyticAt ℂ δ p) (nz:θ p≠0):
    Nonempty (Normal (normalize F θ δ) p):=by
  obtain ⟨M,e⟩:=changeBasis_invertible (δ:=δ p) nz
  have f:=hasStrictFDerivAt_fst.comp p j
  have g:=hasStrictFDerivAt_snd.comp p j
  have h:=((t.hasStrictFDerivAt.fun_mul f).fun_add (d.hasStrictFDerivAt.fun_mul g)).prodMk g
  apply normal_of_equiv (d:=L.trans M)
  · exact ((t.fun_mul (analyticAt_fst.comp a)).fun_add (d.fun_mul (analyticAt_snd.comp a))).prod
      (analyticAt_snd.comp a)
  · simp [normalize,z]
  · apply h.congr_fderiv
    apply ContinuousLinearMap.ext;intro y;apply Prod.ext
    · change _=((M:Plane→L[ℂ]Plane) (L y)).1
      rw [e];change _=θ p*(L y).1+δ p*(L y).2
      change θ p*(L y).1+(F p).1*_+(δ p*(L y).2+(F p).2*_)=_
      rw [z];simp
    · change (L y).2=((M:Plane→L[ℂ]Plane) (L y)).2;rw [e];rfl

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.MagneticCrossing
