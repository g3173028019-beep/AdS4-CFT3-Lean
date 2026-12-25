import AdS4CFT3.MABJMSevenSpectrum
/-! Hypermultiplet phase is the eaten Goldstone, not an eighth
independent scalar oscillator. Derive the phase kinetic term
directly from D z = ∂z−ig (q·A) z on the actual real radial slice.
The radial scalar and Stückelberg phase are orthogonal in the
physical disk metric. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Complex Matrix
open scoped BigOperators

def phaseField (y θ:ℝ):ℂ:=(y:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
def radialPhaseDerivative (y θ dy dθ:ℝ):ℂ:=
  ((dy:ℂ)+Complex.I*(y:ℂ)*(dθ:ℂ))*Complex.exp ((θ:ℂ)*Complex.I)

def phaseGauge (A:Fin 4→ℝ):ℝ:=∑ i,massiveCharge i*A i

def covPhaseDerivative (y θ dy dθ g:ℝ)(A:Fin 4→ℝ):ℂ:=
  radialPhaseDerivative y θ dy dθ-Complex.I*(g:ℂ)*(phaseGauge A:ℂ)*phaseField y θ

theorem covariant_phase_factor (y θ dy dθ g:ℝ)(A:Fin 4→ℝ):
    covPhaseDerivative y θ dy dθ g A=
      ((dy:ℂ)+Complex.I*(y:ℂ)*((dθ-g*phaseGauge A:ℝ):ℂ))*Complex.exp ((θ:ℂ)*Complex.I):=by
  unfold covPhaseDerivative radialPhaseDerivative phaseField
  push_cast
  ring

theorem covariant_phase_norm (y θ dy dθ g:ℝ)(A:Fin 4→ℝ):
    Complex.normSq (covPhaseDerivative y θ dy dθ g A)=dy^2+y^2*(dθ-g*phaseGauge A)^2:=by
  rw [covariant_phase_factor,Complex.normSq_mul]
  have e:Complex.normSq (Complex.exp ((θ:ℂ)*Complex.I))=1:=by
    rw [←Complex.sq_norm,Complex.norm_exp]
    simp
  rw [e,mul_one,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem actual_phase_gauge_invariance (y θ dy dθ g:ℝ)(A δ:Fin 4→ℝ):
    Complex.normSq (covPhaseDerivative y θ dy (dθ+g*phaseGauge δ) g (A+δ))=
      Complex.normSq (covPhaseDerivative y θ dy dθ g A):=by
  have e:phaseGauge (A+δ)=phaseGauge A+phaseGauge δ:=by
    unfold phaseGauge
    simp [mul_add,Finset.sum_add_distrib]
  rw [covariant_phase_norm,covariant_phase_norm,e]
  ring

theorem unitary_gauge (y θ dy dθ g:ℝ)(A:Fin 4→ℝ)(hg:g≠0):
    ∃ δ:Fin 4→ℝ, dθ+g*phaseGauge δ=0 ∧
      Complex.normSq (covPhaseDerivative y θ dy 0 g (A+δ))=
      Complex.normSq (covPhaseDerivative y θ dy dθ g A):=by
  let δ:Fin 4→ℝ:=fun i=>if i=0 then -dθ/g else 0
  have e:phaseGauge δ= -dθ/g:=by simp [phaseGauge,δ,massiveCharge,Fin.sum_univ_four]
  have q:dθ+g*phaseGauge δ=0:=by rw [e];field_simp [hg];ring
  refine ⟨δ,q,?_⟩
  rw [←q]
  exact actual_phase_gauge_invariance y θ dy dθ g A δ

theorem exact_higgs_quadratic (y g:ℝ)(A:Fin 4→ℝ):
    Complex.normSq (covPhaseDerivative y 0 0 0 g A)/(1-y^2)^2=
      (g^2*y^2/(1-y^2)^2)*(phaseGauge A)^2:=by
  rw [covariant_phase_norm]
  ring

#print axioms covariant_phase_norm
#print axioms unitary_gauge
#print axioms exact_higgs_quadratic
end AdS4CFT3.MABJM
