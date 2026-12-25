import Mathlib

/-!
# Finite low-angle growth counting on the compact horizon

The compact Laplace harmonic labels have finite sublevel
sets (standard compact-resolvent spectral input). When
the true high-angle polar modes are stable, any growing
mode therefore lies in finitely many angular eigenspaces.
Per-angle analytic real-spectrum discreteness and bounded
growth then give finite pairs of angular label and growth
frequency away from the static end. Multiplicity is not
counted by the root positions alone.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex

structure CompactHarmonicSpectrum (ι:Type*) where
  eigenvalue : ι→ℝ
  positive : ∀i,0<eigenvalue i
  finiteSublevel : ∀L:ℝ,{i|eigenvalue i≤L}.Finite

theorem compact_low_angle_support {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {G:ι→ℂ→Prop} {L:ℝ}
    (high:∀i, L<K.eigenvalue i→∀z:ℂ,0<z.re→¬G i z):
    {i:ι|∃z:ℂ,0<z.re∧G i z}.Finite:=by
  apply (K.finiteSublevel L).subset
  rintro i ⟨z,h,g⟩
  exact le_of_not_gt (fun a=>high i a z h g)

theorem compact_low_angle_real_spectrum_finite {ι:Type*}
    (K:CompactHarmonicSpectrum ι) {G:ι→ℝ→Prop} {L ε:ℝ}
    (ep:0<ε) (high:∀i,L<K.eigenvalue i→∀r:ℝ,0<r→¬G i r)
    (each:∀i,{r:ℝ|ε≤r∧G i r}.Finite):
    {p:ι×ℝ|ε≤p.2∧G p.1 p.2}.Finite:=by
  classical
  let S:Set ι:={i|K.eigenvalue i≤L}
  have fs:S.Finite:=K.finiteSublevel L
  have fin:(⋃ i∈S, (fun r:ℝ=>(i,r)) '' {r:ℝ|ε≤r∧G i r}).Finite:=
    fs.biUnion fun i _=>(each i).image _
  apply fin.subset
  rintro ⟨i,r⟩ H
  have h:i∈S:=le_of_not_gt (fun h=>high i h r (ep.trans_le H.1) H.2)
  exact mem_iUnion₂.mpr ⟨i,h,r,H,rfl⟩

theorem compact_growth_full_halfplane_finite {ι:Type*}
    (K:CompactHarmonicSpectrum ι) {G:ι→ℂ→Prop} {L ε:ℝ}
    (ep:0<ε)
    (high:∀i,L<K.eigenvalue i→∀z:ℂ,0<z.re→¬G i z)
    (real:∀i z,0<z.re→G i z→z.im=0)
    (each:∀i,{r:ℝ|ε≤r∧G i (r:ℂ)}.Finite):
    {p : ι × ℂ | ε ≤ p.2.re ∧ G p.1 p.2}.Finite:=by
  have S:=compact_low_angle_real_spectrum_finite K (G:=fun i r=>G i (r:ℂ))
    ep (fun i hi r hr=>high i hi (r:ℂ) hr) each
  apply (S.image (fun p:ι×ℝ=>(p.1,(p.2:ℂ)))).subset
  rintro ⟨i,z⟩ h
  have zi:=real i z (ep.trans_le h.1) h.2
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  refine ⟨(i,z.re),⟨h.1,?_⟩,?_⟩
  · simpa only [eq] using h.2
  · simp only [eq]

theorem compact_growth_uniform_cutoff {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {G:ι→ℝ→Prop} {L:ℝ}
    (high:∀i,L<K.eigenvalue i→∀r:ℝ,0<r→¬G i r)
    (each:∀i,∃C:ℝ,0≤C∧∀r:ℝ,0<r→C<r^2→¬G i r):
    ∃C:ℝ,0≤C∧∀i r,0<r→C<r^2→¬G i r:=by
  classical
  choose C Cp bound using each
  let S:Finset ι:=(K.finiteSublevel L).toFinset
  let Q:ℝ:=∑i∈S,C i
  have Q0:0≤Q:=Finset.sum_nonneg (fun i _=>Cp i)
  refine ⟨Q,Q0,?_⟩
  intro i r rp rq
  by_cases w:L<K.eigenvalue i
  · exact high i w r rp
  · have mem:i∈S:=by simpa [S] using le_of_not_gt w
    have le:C i≤Q:=Finset.single_le_sum (fun i _=>Cp i) mem
    exact bound i r rp (le.trans_lt rq)

#print axioms compact_growth_full_halfplane_finite
#print axioms compact_growth_uniform_cutoff
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
