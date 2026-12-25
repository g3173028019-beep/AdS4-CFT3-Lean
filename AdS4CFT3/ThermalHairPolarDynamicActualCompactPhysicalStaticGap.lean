import AdS4CFT3.ThermalHairPolarDynamicPhysicalStaticSpectrumGap
import AdS4CFT3.ThermalHairPolarDynamicActualCompactStaticGap

/-!
# Actual uniform static growth gap over compact positive scalar harmonics

For a fixed true finite-hair background and real Robin
coupling, large genuine compact angular labels have
no growing mode. The finite collection of remaining
labels has strictly positive local physical static gaps
from the actual normalized canonical horizon-to-UV
source germs. Their minimum is positive. Neither a
globally analytic incoming family nor an independent
static determinant extension is needed for this uniform
gap of positive-real-part growth frequencies.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem compact_uniform_growth_gap_from_local {ι:Type*}
    (K:CompactHarmonicSpectrum ι) {G:ι→ℂ→Prop} {L:ℝ}
    (high:∀i,L<K.eigenvalue i→∀z:ℂ,0<z.re→¬G i z)
    (each:∀i,∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→¬G i z):
    ∃ε:ℝ,0<ε∧∀i z,0<z.re→‖z‖<ε→¬G i z:=by
  classical
  choose ε εp excl using each
  let S:Finset ι:=(K.finiteSublevel L).toFinset
  let A:=S.image ε
  by_cases ne:A.Nonempty
  · let a:=A.min' ne
    obtain ⟨i,hi,e⟩:=Finset.mem_image.mp (Finset.min'_mem A ne)
    have ap:0<a:=by change 0<A.min' ne;rw [←e];exact εp i
    refine ⟨a,ap,?_⟩
    intro i z zp small
    by_cases h:L<K.eigenvalue i
    · exact high i h z zp
    · have im:i∈S:=(K.finiteSublevel L).mem_toFinset.mpr (le_of_not_gt h)
      have le:a≤ε i:=Finset.min'_le A _ (Finset.mem_image.mpr ⟨i,im,rfl⟩)
      exact excl i z zp (small.trans_le le)
  · refine ⟨1,zero_lt_one,?_⟩
    intro i z zp small
    by_cases h:L<K.eigenvalue i
    · exact high i h z zp
    · have im:i∈S:=(K.finiteSublevel L).mem_toFinset.mpr (le_of_not_gt h)
      exact (ne ⟨ε i,Finset.mem_image.mpr ⟨i,im,rfl⟩⟩).elim

namespace StaticFrequency
open Window Frequency UVScale

theorem actual_compact_physical_uniform_static_gap
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (C:∀i,WeylBackground
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    (κ:ℝ) {h:ℝ}
    (tip:Tendsto (fun r=>Angular.Tip.forceRatio
      (Angular.physicalBackground d s Z p (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ r))
        (𝓝[>]R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    ∃ε:ℝ,0<ε∧∀(i:ι)(z:ℂ),0<z.re→‖z‖<ε→¬RealRobinMode
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ z:=by
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=R) (κ:=κ) B.mupos
  obtain ⟨L,Lp,H⟩:=actual_high_angular_real_Robin_entire_halfplane B ra cut T.lapse tip bgQ
  refine compact_uniform_growth_gap_from_local K (L:=L)
    (G:=fun i z=>RealRobinMode
      ⟨R,γ,K.eigenvalue i,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ z) ?_ ?_
  · intro i hi z zp
    exact H (K.eigenvalue i) hi (C i) z zp
  · intro i
    obtain ⟨eps,ep,Gap⟩:=actual_physical_static_spectral_gap T (C i) clock field F κ
    exact ⟨eps,ep,fun z zp h=>(Gap z zp h).2⟩

end StaticFrequency
#print axioms StaticFrequency.actual_compact_physical_uniform_static_gap
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
