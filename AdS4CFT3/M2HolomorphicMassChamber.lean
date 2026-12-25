import AdS4CFT3.M2JointHolomorphicABJMWard
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
/-! # Unique continuation of the physical Weyl chambers in both source variables
The real two-source matrix integral is not a complex-open uniqueness set.
We continue one coordinate with the other held real, then the second
with the first anywhere in the physical strip. Thus the symmetries and
the explicit one-M2 denominator hold on a genuine open subset of ℂ².
No ambiguity of extending an expression known only along the diagonal. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real Set Filter
def physicalOpenStrip:Set ℂ:={z:ℂ| |z.im|<1}
def physicalMassDomain:Set (Prod ℂ ℂ):=physicalOpenStrip×ˢphysicalOpenStrip

theorem open_physical_strip:IsOpen physicalOpenStrip:=isOpen_lt Complex.continuous_im.abs continuous_const
theorem connected_physical_strip:IsPreconnected physicalOpenStrip:=by
  have E:physicalOpenStrip=Complex.imCLM ⁻¹' Ioo (-1) 1:=by ext z;change |z.im|<1 ↔ -1<z.im ∧ z.im<1;exact abs_lt
  rw [E];exact ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

theorem unit_real_in_strip (r:ℝ):(r:ℂ)∈physicalOpenStrip:=by simp [physicalOpenStrip]

private theorem unique_strip_real {F G:ℂ→ℂ}
    (D:DifferentiableOn ℂ F physicalOpenStrip)(E:DifferentiableOn ℂ G physicalOpenStrip)
    (same:∀r:ℝ,F (r:ℂ)=G r):EqOn F G physicalOpenStrip:=by
  apply (D.analyticOnNhd open_physical_strip).eqOn_of_preconnected_of_frequently_eq
    (E.analyticOnNhd open_physical_strip) connected_physical_strip (z₀:=(0:ℂ)) (by simp [physicalOpenStrip])
  have go:Tendsto ((↑):ℝ→ℂ) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ) (a:=(0:ℝ))] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  exact go.frequently (Filter.Eventually.of_forall same).frequently

theorem true_two_real_source_uniqueness {F G:Prod ℂ ℂ→ℂ}
    (D:DifferentiableOn ℂ F physicalMassDomain)(E:DifferentiableOn ℂ G physicalMassDomain)
    (same:∀a b:ℝ,F (a,b)=G (a,b)):EqOn F G physicalMassDomain:=by
  have hd(b:ℂ)(hb:b∈physicalOpenStrip):DifferentiableOn ℂ (fun a:ℂ=>(a,b)) physicalOpenStrip:=
    differentiableOn_id.prodMk (differentiableOn_const b)
  have he(a:ℂ)(ha:a∈physicalOpenStrip):DifferentiableOn ℂ (fun b:ℂ=>(a,b)) physicalOpenStrip:=
    (differentiableOn_const a).prodMk differentiableOn_id
  have first(b:ℝ)(a:ℂ)(ha:a∈physicalOpenStrip):F (a,(b:ℂ))=G (a,(b:ℂ)):=by
    let m:=unit_real_in_strip b
    exact unique_strip_real (D.comp (hd b m) (fun _ h=>⟨h,m⟩)) (E.comp (hd b m) (fun _ h=>⟨h,m⟩))
      (fun r=>same r b) ha
  intro z hz
  exact unique_strip_real (D.comp (he z.1 hz.1) (fun _ h=>⟨hz.1,h⟩))
    (E.comp (he z.1 hz.1) (fun _ h=>⟨hz.1,h⟩)) (fun b=>first b z.1 hz.1) hz.2

def rankOneHolomorphicDen (k:ℕ)(p:Prod ℂ ℂ):ℂ:=
  4*(k:ℂ)*Complex.cosh ((π:ℂ)*p.1/2)*Complex.cosh ((π:ℂ)*p.2/2)

theorem actual_one_M2_no_zeros {k:ℕ}(hk:0<k)(z:Prod ℂ ℂ)(hz:z∈physicalMassDomain):
    rankOneHolomorphicDen k z*massTubeMoment k 1 0 0 z.1 z.2=1:=by
  apply true_two_real_source_uniqueness (F:=fun z=>rankOneHolomorphicDen k z*massTubeMoment k 1 0 0 z.1 z.2)
    (G:=fun _=>1) _ (differentiableOn_const 1) _ hz
  · exact (show Differentiable ℂ (rankOneHolomorphicDen k) by unfold rankOneHolomorphicDen;fun_prop).differentiableOn.mul
      (all_finite_rank_two_mass_holomorphic k 1 0 0)
  · intro a b
    rw [real_tube_is_measured_moment,empty_double_insertion_original,exact_one_M2_two_mass hk]
    have den:(4*(k:ℝ)*cosh (π*a/2)*cosh (π*b/2))≠0:=by
      have h:0<(k:ℝ):=by exact_mod_cast hk
      exact (mul_pos (mul_pos (mul_pos (by norm_num) h) (cosh_pos _)) (cosh_pos _)).ne'
    have cden:((4*(k:ℝ)*cosh (π*a/2)*cosh (π*b/2):ℝ):ℂ)≠0:=by exact_mod_cast den
    rw [←mul_inv_cancel₀ cden];unfold rankOneHolomorphicDen;push_cast;rfl

theorem exact_one_M2_open_tube {k:ℕ}(hk:0<k)(z:Prod ℂ ℂ)(hz:z∈physicalMassDomain):
    massTubeMoment k 1 0 0 z.1 z.2=(rankOneHolomorphicDen k z)⁻¹:=by
  have H:=actual_one_M2_no_zeros hk z hz
  have nz:rankOneHolomorphicDen k z≠0:=by intro h;rw [h,zero_mul] at H;exact zero_ne_one H
  apply (mul_right_inj' nz).mp;rw [mul_inv_cancel₀ nz];exact H

theorem physical_two_source_exchange (k n:ℕ)(z:Prod ℂ ℂ)(hz:z∈physicalMassDomain):
    massTubeMoment k n 0 0 z.2 z.1=massTubeMoment k n 0 0 z.1 z.2:=by
  let F(p:Prod ℂ ℂ):ℂ:=massTubeMoment k n 0 0 p.1 p.2
  have H:DifferentiableOn ℂ F physicalMassDomain:=all_finite_rank_two_mass_holomorphic k n 0 0
  have sw:Differentiable ℂ (fun p:Prod ℂ ℂ=>(p.2,p.1)):=differentiable_snd.prodMk differentiable_fst
  apply true_two_real_source_uniqueness (F:=fun p=>F (p.2,p.1)) (G:=F)
    (H.comp sw.differentiableOn (fun _ h=>⟨h.2,h.1⟩)) H _ hz
  intro a b;simp only [F,real_tube_is_measured_moment,empty_double_insertion_original]
  exact exact_level_mass_transposition k n b a

#print axioms true_two_real_source_uniqueness
#print axioms actual_one_M2_no_zeros
end AdS4CFT3.MassGas.TwoSource
