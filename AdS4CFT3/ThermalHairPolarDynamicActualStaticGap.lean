import AdS4CFT3.ThermalHairPolarDynamicActualStaticSpectrumBound
import AdS4CFT3.ThermalHairPolarDynamicCompactStaticSpectrum

/-!
# A genuine local static source extension gives a positive growth-frequency gap

Even if the analytically extended characteristic happens
to vanish at zero, its punctured neighborhood is
zero-free, since nonzero off-axis frequencies approach
zero through the physical growing domain. Thus a physical
static zero is not itself a sequence of arbitrarily
small positive growth frequencies. Compact harmonic
finiteness makes the gap uniform across all actual
positive angular labels for a fixed background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem AnalyticIncomingSource.actual_static_growth_gap {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) (κ:ℝ)
    {e:ℂ→ℂ} (E:AnalyticAt ℂ e 0)
    (agree:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.robinDet κ z=e z):
    ∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→¬RealRobinMode P κ z:=by
  have I:=patch_static_isolated E
    (fun z zr zi=>C.robin_nonzero_offaxis B zr zi κ) agree
  have V:∀ᶠ z:ℂ in 𝓝 0,z≠0→patchStatic (C.robinDet κ) e z≠0:=
    eventually_nhdsWithin_iff.mp I
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp V
  refine ⟨ε,ep,?_⟩
  intro z zr zε W
  have zn:z≠0:=by intro h;rw [h,Complex.zero_re] at zr;exact lt_irrefl _ zr
  have hb:z∈Metric.ball (0:ℂ) ε:=by simpa only [Metric.mem_ball,dist_zero_right] using zε
  have nonzero:=sub hb zn
  rw [patchStatic,if_pos zr] at nonzero
  exact nonzero ((C.robin_mode_iff B zr κ).mp W)

theorem finite_positive_real_labels_gap {ι:Type*} {G:ι→ℂ→Prop}
    (real:∀i z,0<z.re→G i z→z.im=0)
    (F:{x : ι × ℂ | 0 < x.2.re ∧ G x.1 x.2}.Finite):
    ∃ε:ℝ,0<ε∧∀i z,0<z.re→‖z‖<ε→¬G i z:=by
  classical
  let S:Set ℝ:=(fun x : ι × ℂ => x.2.re) '' {x : ι × ℂ | 0 < x.2.re ∧ G x.1 x.2}
  have finite:S.Finite:=F.image _
  have positive:∀r∈S,0<r:=by rintro _ ⟨⟨i,z⟩,h,rfl⟩;exact h.1
  by_cases e:S.Nonempty
  · let n:=finite.toFinset.min' (finite.toFinset_nonempty.mpr e)
    have nmem:n∈S:=finite.mem_toFinset.mp (Finset.min'_mem _ _)
    have np:=positive n nmem
    refine ⟨n,np,?_⟩
    intro i z zr h W
    have zi:=real i z zr W
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    have zn:‖z‖=z.re:=by
      calc
        ‖z‖=‖(z.re:ℂ)‖:=congrArg norm eq.symm
        _=z.re:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos zr]
    have zmem:z.re∈S:=⟨(i,z),⟨zr,W⟩,rfl⟩
    have le:n≤z.re:=Finset.min'_le _ _ (finite.mem_toFinset.mpr zmem)
    rw [zn] at h
    exact (not_lt_of_ge le) h
  · refine ⟨1,zero_lt_one,?_⟩
    intro i z zr _ W
    exact e ⟨z.re,(i,z),⟨zr,W⟩,rfl⟩

#print axioms AnalyticIncomingSource.actual_static_growth_gap
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
