import AdS4CFT3.LensEtaClosed
/-! A physical application of the analytic invariant: the parity-odd
phase of one **complex seven-dimensional Dirac fermion** in the
Pauli--Villars convention exp(-i π eta/2); reversing the regulator or
orientation conjugates the phase. This is neither a Majorana Pfaffian
nor the complete eleven-dimensional or three-dimensional anomaly.
Overall local counterterms are not fixed by this calculation. -/
noncomputable section
namespace AdS4CFT3.LensParityPhase
open LensEtaClosed LensEtaImages LensDiracBasis LensDiracSpectrum LensDiracResolvent
open scoped ComplexConjugate

theorem gap (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) (i:Index k t):(frequency R i.1:ℂ)≠0:=by
  apply Complex.ofReal_ne_zero.mpr;intro e
  have a:=abs_frequency h i.1;rw [e,abs_zero] at a
  have hx:0<((i.1.1:ℝ)+7/2)/R:=by positivity
  linarith
theorem kernel_free (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):eigenSpace k t R 0=⊥:=
  no_other_eigenvalues k t R 0 (gap k t h)
theorem invertible (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):HilbertResolvent.Regular (op k t R) 0:=by
  by_contra hn;exact (not_allowed k t R 0).mpr (gap k t h) ((full_spectrum k t h 0).mp hn)

def value (k:ℕ) (t:ℤ):ℝ:=
  let r:ℝ:=rep k t
  let q:=r*((k:ℝ)-r);
  -((k:ℝ)^4+10*(k:ℝ)^2-11)/(360*(k:ℝ))+q*(q+2)/(12*(k:ℝ))
theorem real_eta (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):eta k t R 0=(value k t:ℂ):=by
  rw [closed];simp [value,LensEtaQuartic.quart]

def pv (v:ℝ):ℂ:=Complex.exp (((-Real.pi*v/2:ℝ):ℂ)*Complex.I)
def phase (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):ℂ:=Complex.exp (-Complex.I*(Real.pi:ℂ)*eta k t R 0/2)
theorem physical (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):phase k t R=pv (value k t):=by
  rw [phase,real_eta];unfold pv;push_cast;ring_nf
theorem unit_norm (v:ℝ):‖pv v‖=1:=by simp [pv,Complex.norm_exp,Complex.mul_re]
theorem orientation (v:ℝ):pv (-v)=conj (pv v):=by
  unfold pv;rw [←Complex.exp_conj];congr 1;rw [map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
theorem additive (a b:ℝ):pv (a+b)=pv a*pv b:=by
  unfold pv;rw [←Complex.exp_add];congr 1;push_cast;ring

/-- Spectral asymmetry changes by an explicit odd determinant phase
between the two possible spin lifts, with no zero-mode correction. -/
theorem relative (m:ℕ) [NeZero m] (R:ℝ):phase (2*m) (m:ℤ) R/phase (2*m) 0 R=
  Complex.exp (-(Real.pi:ℂ)*Complex.I*(m:ℂ)*((m:ℂ)^2+2)/48):=by
  unfold phase;rw [←Complex.exp_sub];congr 1
  linear_combination (-Complex.I*(Real.pi:ℂ)/2)*difference m R

theorem projective_seven (R:ℝ):phase 2 0 R=Complex.exp ((Real.pi:ℂ)*Complex.I/32) ∧
    phase 2 1 R=Complex.exp (-(Real.pi:ℂ)*Complex.I/32):=by
  constructor
  · rw [phase,canonical];congr 1;norm_num;ring
  · have h:=alternate 1 R;norm_num at h
    rw [phase,h];congr 1;ring

end AdS4CFT3.LensParityPhase
#print axioms AdS4CFT3.LensParityPhase.kernel_free
#print axioms AdS4CFT3.LensParityPhase.relative
