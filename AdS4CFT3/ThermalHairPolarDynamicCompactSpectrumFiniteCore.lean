import AdS4CFT3.ThermalHairPolarDynamicActualCompactPhysicalFiniteSpectrum
import AdS4CFT3.ThermalHairPolarDynamicHighAngularDirichletPacket

/-!
# Finite compact harmonic spectra from actual per-harmonic finite spectra

Use the high angular exclusion and off-axis real-growth flux,
then take the finite product union. A finite growing spectrum
also has a uniform positive norm gap from the static point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

theorem finite_compact_dirichlet_from_single_harmonic_spectra {ι:Type*}
    (K:CompactHarmonicSpectrum ι) {P:PhysicalWeylProblem} (B:WeylBackground P)
    (C:∀i,WeylBackground (P.withHarmonic (K.eigenvalue i)))
    (each:∀i,{z:ℂ|0<z.re∧¬DirichletFree (P.withHarmonic (K.eigenvalue i)) z}.Finite)
    (dp:∀r>P.R,0<P.d r) {h:ℝ}
    (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)) (𝓝[>]P.R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {q : ι × ℂ | 0<q.2.re∧¬DirichletFree (P.withHarmonic (K.eigenvalue q.1)) q.2}.Finite:=by
  obtain ⟨L,Lp,H⟩:=high_angular_actual_dirichlet_free B dp tip bgQ
  apply compact_growth_positive_real_spectrum_finite K (L:=L)
    (G:=fun i z=>¬DirichletFree (P.withHarmonic (K.eigenvalue i)) z)
  · intro i hi z zp
    exact not_not.mpr (H (K.eigenvalue i) hi (C i) z zp)
  · intro i z zp W
    by_contra zi
    exact W ((C i).dirichlet_free_offaxis zp zi)
  · intro i
    have inj:Function.Injective Complex.ofReal:=Complex.ofReal_injective
    have F:((fun r:ℝ=>(r:ℂ)) ⁻¹' {z:ℂ|0<z.re∧¬DirichletFree (P.withHarmonic (K.eigenvalue i)) z}).Finite:=
      (each i).preimage inj.injOn
    exact F

theorem compact_finite_spectra_positive_gap {ι:Type*} {G H:ι→ℂ→Prop}
    (D:{q : ι × ℂ | 0<q.2.re∧G q.1 q.2}.Finite)
    (R:{q : ι × ℂ | 0<q.2.re∧H q.1 q.2}.Finite):
    ∃ε:ℝ,0<ε∧∀i z,0<z.re→‖z‖<ε→¬G i z∧¬H i z:=by
  let S: Set ℂ:=Prod.snd '' ({q : ι × ℂ | 0<q.2.re∧G q.1 q.2}∪
    {q : ι × ℂ | 0<q.2.re∧H q.1 q.2})
  have fin:S.Finite:=(D.union R).image Prod.snd
  have zero:0∉S:=by
    rintro ⟨⟨i,z⟩,hz,eq⟩
    change z=0 at eq
    have zp:0<z.re:=hz.elim And.left And.left
    rw [eq,Complex.zero_re] at zp
    exact lt_irrefl _ zp
  obtain ⟨ε,ep,Hε⟩:=Metric.mem_nhds_iff.mp (fin.isClosed.isOpen_compl.mem_nhds zero)
  refine ⟨ε,ep,?_⟩
  intro i z zp small
  have no:z∉S:=Hε (by simpa only [Metric.mem_ball,dist_zero_right] using small)
  exact ⟨fun g=>no ⟨(i,z),Or.inl ⟨zp,g⟩,rfl⟩,fun h=>no ⟨(i,z),Or.inr ⟨zp,h⟩,rfl⟩⟩

#print axioms finite_compact_dirichlet_from_single_harmonic_spectra
#print axioms compact_finite_spectra_positive_gap
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
