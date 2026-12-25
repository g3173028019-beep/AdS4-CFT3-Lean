import AdS4CFT3.QuarticGround
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # From an AdS contact Hamiltonian to a CFT₃ double-trace OPE logarithm
A projected spectral-branch equation and the state/operator dictionary are
explicit inputs. No existence proof for an interacting QFT/eigenbranch is
asserted. The slope is derived (not supplied) from the equation and the
calculated contact matrix element. -/
namespace AdS4CFT3.QuarticDoubleTrace
open QuarticGround Filter Set
open scoped Topology
noncomputable section

/-- Algebraic information available from projecting
(H₀+s V) ψ(s) = E(s) ψ(s) onto the normalized unperturbed lowest
two-particle state. overlap and insertion are real parts. Neither
differentiability of E nor its first-order shift is assumed. -/
structure Branch (Δ g : ℝ) where
  energy : ℝ→ℝ
  overlap : ℝ→ℝ
  insertion : ℝ→ℝ
  initial : overlap 0=1
  overlap_cont : ContinuousAt overlap 0
  insertion_cont : ContinuousAt insertion 0
  diagonal : insertion 0=matrix Δ g
  projected : ∀ᶠ s in 𝓝 (0:ℝ), energy s*overlap s=2*Δ*overlap s+s*insertion s

theorem unperturbed {Δ g : ℝ} (b : Branch Δ g) : b.energy 0=2*Δ := by
  have h:=b.projected.self_of_nhds
  simpa [b.initial] using h

/-- A projected Hellmann–Feynman calculation; mere continuity of the
overlaps at zero suffices. -/
theorem perturbation {Δ g : ℝ} (b : Branch Δ g) : HasDerivAt b.energy (matrix Δ g) 0 := by
  have hn : b.overlap 0≠0 := by rw [b.initial];exact one_ne_zero
  have ht : Tendsto (fun s:ℝ=>b.insertion s/b.overlap s) (𝓝[≠] 0) (𝓝 (matrix Δ g)) := by
    have h:=(b.insertion_cont.div b.overlap_cont hn).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ) (a:=0))
    change Tendsto (fun s:ℝ=>b.insertion s/b.overlap s) (𝓝[≠] 0) (𝓝 (b.insertion 0/b.overlap 0)) at h
    rw [b.initial,b.diagonal,div_one] at h;exact h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, b.projected.filter_mono nhdsWithin_le_nhds,
    (b.overlap_cont.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with s hs hp hc
  have hne : s≠0:=hs
  rw [zero_add,unperturbed b,smul_eq_mul]
  field_simp [hc,hne]
  linear_combination -hp

/-- Leading normalized scalar-block contribution a(s) u^(E(s)/2).
a(0)=2 is the generalized-free identical-real-scalar coefficient; its first
derivative is kept arbitrary, since it cannot alter the logarithmic term. -/
theorem ope_jet {Δ g u : ℝ} (b : Branch Δ g) (hu : 0<u) {a : ℝ→ℝ} {a₁ : ℝ}
    (hA : a 0=2) (hd : HasDerivAt a a₁ 0) :
    HasDerivAt (fun s:ℝ=>a s*u^(b.energy s/2))
      (a₁*u^Δ+u^Δ*Real.log u*matrix Δ g) 0 := by
  have he := (perturbation b).div_const 2
  have hh:=hd.mul (he.const_rpow hu)
  apply hh.congr_deriv
  rw [hA,unperturbed b];simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)];ring

/-- Two inequivalent CFT quantizations of the *same* m²=−2 AdS field. -/
theorem both_quantizations (g : ℝ) (b₂ : Branch 2 g) (b₁ : Branch 1 g) :
    HasDerivAt b₂.energy (g/(16*Real.pi^2)) 0 ∧ HasDerivAt b₁.energy (g/(8*Real.pi^2)) 0 :=
  ⟨(quantizations g).1 ▸ perturbation b₂,(quantizations g).2 ▸ perturbation b₁⟩

#print axioms ope_jet
#print axioms both_quantizations
end
end AdS4CFT3.QuarticDoubleTrace
