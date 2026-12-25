import AdS4CFT3.TwistedABJMContinuumMagneticCoefficientMatch
/-! # Exact all-pair intradoublet chord response
The two magnetic split directions have equal chirality within
each doublet, so the Ramond numerator's real exponential
cancels even for arbitrary complex radial separations. This is
an exact finite-N identity, not just a diagonal approximation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex
def complexChordLog (w:ℂ):ℝ:=Real.log ‖1-Complex.exp (Complex.I*w)‖
def physicalChordLog (A:Fin 4→ℝ)(v:ℂ)(a:Fin 4):ℝ:=
    complexChordLog ((chirality a:ℂ)*v+(A a:ℂ))
theorem ramondWeight_log {w:ℂ}(H:1-Complex.exp (Complex.I*w)≠0):
    Real.log ‖ramondWeight w‖=(Complex.I*w/2).re-complexChordLog w:=by
  unfold ramondWeight complexChordLog
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr H),
      Complex.norm_exp,Real.log_exp]

theorem pair_split_response_exact (A:Fin 4→ℝ)(v:ℂ)
    (H:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*v+(A a:ℂ)))≠0):
    Real.log ‖fluxResponse (physicalWeight (fun a=>(A a:ℂ)) v) firstSplit‖=
      physicalChordLog A v 0-physicalChordLog A v 1 ∧
    Real.log ‖fluxResponse (physicalWeight (fun a=>(A a:ℂ)) v) secondSplit‖=
      physicalChordLog A v 2-physicalChordLog A v 3:=by
  let W:=physicalWeight (fun a=>(A a:ℂ)) v
  have nW:=microscopic_weights_ne_zero (fun a=>(A a:ℂ)) v H
  change Real.log ‖fluxResponse W firstSplit‖=_ ∧ Real.log ‖fluxResponse W secondSplit‖=_
  rw [exact_log_fluxResponse W nW,exact_log_fluxResponse W nW]
  simp only [Fin.sum_univ_four]
  have E(a:Fin 4):Real.log ‖W a‖=(Complex.I*((chirality a:ℂ)*v+(A a:ℂ))/2).re-physicalChordLog A v a:=
    ramondWeight_log (H a)
  simp only [E,firstSplit,secondSplit]
  norm_num [chirality,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>constructor <;>ring_nf <;>simp

theorem all_pair_split_response_exact {N:ℕ}(A:Fin 4→ℝ)(v:Fin N→Fin N→ℂ)
    (H:∀i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*v i j+(A a:ℂ)))≠0):
    Real.log ‖fluxResponse (productWeights (fun i j=>physicalWeight (fun a=>(A a:ℂ)) (v i j))) firstSplit‖=
      ∑i:Fin N,∑j:Fin N,(physicalChordLog A (v i j) 0-physicalChordLog A (v i j) 1) ∧
    Real.log ‖fluxResponse (productWeights (fun i j=>physicalWeight (fun a=>(A a:ℂ)) (v i j))) secondSplit‖=
      ∑i:Fin N,∑j:Fin N,(physicalChordLog A (v i j) 2-physicalChordLog A (v i j) 3):=by
  let W i j:=physicalWeight (fun a=>(A a:ℂ)) (v i j)
  have nz i j:=microscopic_weights_ne_zero (fun a=>(A a:ℂ)) (v i j) (H i j)
  have L(δ:FluxVector):Real.log ‖fluxResponse (productWeights W) δ‖=
      ∑i:Fin N,∑j:Fin N,Real.log ‖fluxResponse (W i j) δ‖:=by
    rw [←aggregate_actual_background_character W δ]
    simp_rw [Complex.norm_prod]
    rw [Real.log_prod (fun i _=>prod_ne_zero_iff.mpr (fun j _=>
      norm_ne_zero_iff.mpr (fluxResponse_ne_zero _ (nz i j) δ)))]
    apply sum_congr rfl;intro i _
    rw [Real.log_prod (fun j _=>norm_ne_zero_iff.mpr (fluxResponse_ne_zero _ (nz i j) δ))]
  rw [L firstSplit,L secondSplit]
  constructor <;> apply sum_congr rfl <;> intro i _ <;>apply sum_congr rfl <;>intro j _
  · exact (pair_split_response_exact A (v i j) (H i j)).1
  · exact (pair_split_response_exact A (v i j) (H i j)).2

#print axioms all_pair_split_response_exact
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

