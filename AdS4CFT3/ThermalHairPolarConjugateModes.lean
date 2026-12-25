import AdS4CFT3.ThermalHairPolarPhysicalAxis
import AdS4CFT3.ThermalHairPolarSourceWork

/-!
# Reality symmetry of the actual complex-frequency coupled Einstein–KG mode problem

Write z for the exponent in exp(zt).  Complex conjugation takes z to
conj z, not to −z except on the oscillatory real-frequency axis.
Both the one-sided regular advanced condition and the strong logarithmic
BF subtraction must transform with this convention. For real Robin
coupling it consequently pairs physical source-free poles at reflected
frequencies, without any positivity, small-hair, meromorphicity, or
existence assumption on the spectrum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

theorem OnShell.conjugate_at_frequency {R γ lam : ℝ} {d s Z p b M : ℝ→ℝ} {z : ℂ} {w : ℝ→Cell}
    (E : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField b) (reField M) γ lam z w) :
    OnShell R (reField d) (reField s) (reField Z) (reField p) (reField b) (reField M) γ lam (conj z) (conjugateWave w) :=by
  constructor
  · intro r er i
    exact (E.wave r er i).star.congr_deriv (congrFun (conjugate_velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) i)
  · intro r er
    have j:=conjugate_hamilton r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)
    rw [show diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0 from E.hamiltonian r er,map_zero] at j
    exact j.symm

theorem Ingoing.conjugate_at_frequency {R γ lam : ℝ} {d s Z p τ : ℝ→ℝ} {z : ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (I : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z w (fun r=>exp (z*(τ r:ℂ))) a t) :
    Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam (conj z) (conjugateWave w)
      (fun r=>exp (conj z*(τ r:ℂ))) (fun r=>advCC (a r)) (advCC t) :=by
  have c (r : ℝ):conj (exp (z*(τ r:ℂ)))=exp (conj z*(τ r:ℂ)):=by
    rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal]
  refine ⟨advCC_regular I.regular,Eventually.of_forall (fun _=>exp_ne_zero _),?_,?_⟩
  · filter_upwards [I.state] with r e
    dsimp only [conjugateWave];rw [e]
    simpa only [reField,c] using conjugate_stationary r (s r) z (exp (z*(τ r:ℂ))) (a r)
  · filter_upwards [I.slope] with r e
    simpa only [reField,c,conjugate_off,conjugate_size,conjugateWave] using congrArg (fun q : ℂ=>conj q) e

theorem MetricTrace.conjugate_at_frequency {z m h j : ℂ} {w : ℝ→Cell} (T : MetricTrace z w m h j) :
    MetricTrace (conj z) (conjugateWave w) (conj m) (conj h) (conj j) :=by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  constructor
  · exact Complex.continuous_conj.continuousAt.tendsto.comp T.angular
  · simpa [Function.comp_def,conjugateWave,cc,two] using Complex.continuous_conj.continuousAt.tendsto.comp T.lapse
  · simpa [Function.comp_def,conjugateWave,cc,two] using Complex.continuous_conj.continuousAt.tendsto.comp T.shift
  · simpa [Function.comp_def,conjugateWave,cc,two] using Complex.continuous_conj.continuousAt.tendsto.comp T.size
  · simpa [Function.comp_def,conjugateWave,cc,two] using Complex.continuous_conj.continuousAt.tendsto.comp T.current

theorem TracedMode.full_conjugate {R γ lam : ℝ} {d s Z p b M log weight τ : ℝ→ℝ} {z m h j α β : ℂ}
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (W : TracedMode R γ lam d s Z p b M log weight (fun r=>exp (z*(τ r:ℂ))) z m h j α β w a t) :
    TracedMode R γ lam d s Z p b M log weight (fun r=>exp (conj z*(τ r:ℂ))) (conj z)
      (conj m) (conj h) (conj j) (conj α) (conj β) (conjugateWave w) (fun r=>advCC (a r)) (advCC t) :=by
  refine ⟨W.physical.conjugate_at_frequency,W.horizon.conjugate_at_frequency,W.geometry.conjugate_at_frequency,W.scalar.reflected,?_⟩
  simpa [Function.comp_def,conjugateWave,cc] using Complex.continuous_conj.continuousAt.tendsto.comp W.decay

inductive ScalarBoundary where
  | standard
  | robin (κ : ℝ)

def ScalarBoundary.drive : ScalarBoundary→ℂ→ℂ→ℂ
  | .standard,α,_=>α
  | .robin κ,α,β=>robinDrive κ α β

theorem ScalarBoundary.real_drive (T : ScalarBoundary) (α β : ℂ) :
    T.drive (conj α) (conj β)=conj (T.drive α β) :=by
  cases T <;> simp [drive,robinDrive]

/-- Characteristic frequencies of actual nontrivial ingoing solutions.
No meromorphic extension or arbitrary-frequency BVP solvability is part
of this definition. -/
def HasPhysicalMode (R γ lam : ℝ) (d s Z p b M log weight τ : ℝ→ℝ) (T : ScalarBoundary) (z : ℂ) :=
  ∃h j α β : ℂ,∃w : ℝ→Cell,∃a : ℝ→Advanced,∃t : Advanced,
    TracedMode R γ lam d s Z p b M log weight (fun r=>exp (z*(τ r:ℂ))) z 0 h j α β w a t ∧
    T.drive α β=0 ∧ ∃r : ℝ,R<r ∧ w r≠0

theorem conjugate_state_nonzero {w : ℝ→Cell} {r : ℝ} (n : w r≠0) : conjugateWave w r≠0 :=by
  intro h;apply n;funext i
  have j:=congrFun h i
  change conj (w r i)=0 at j
  simpa using congrArg (fun z : ℂ=>conj z) j

theorem source_free_mirror {R γ lam : ℝ} {d s Z p b M log weight τ : ℝ→ℝ} {T : ScalarBoundary} (z : ℂ) :
    HasPhysicalMode R γ lam d s Z p b M log weight τ T z ↔
      HasPhysicalMode R γ lam d s Z p b M log weight τ T (conj z) :=by
  have forward (v : ℂ) (X : HasPhysicalMode R γ lam d s Z p b M log weight τ T v) :
      HasPhysicalMode R γ lam d s Z p b M log weight τ T (conj v):=by
    obtain ⟨h,j,α,β,w,a,t,W,source,r,er,n⟩:=X
    exact ⟨_,_,_,_,_,_,_,by simpa only [map_zero] using W.full_conjugate,
      by rw [T.real_drive,source,map_zero],r,er,conjugate_state_nonzero n⟩
  exact ⟨forward z,fun e=>by simpa only [Complex.conj_conj] using forward (conj z) e⟩

theorem physical_frequency_pair {R γ lam : ℝ} {d s Z p b M log weight τ : ℝ→ℝ} {T : ScalarBoundary} (ω : ℂ) :
    HasPhysicalMode R γ lam d s Z p b M log weight τ T (-I*ω) ↔
      HasPhysicalMode R γ lam d s Z p b M log weight τ T (-I*(-conj ω)) :=by
  convert source_free_mirror (R:=R) (γ:=γ) (lam:=lam) (d:=d) (s:=s) (Z:=Z) (p:=p) (b:=b) (M:=M)
    (log:=log) (weight:=weight) (τ:=τ) (T:=T) (-I*ω) using 2 <;> simp

#print axioms TracedMode.full_conjugate
#print axioms source_free_mirror
end AdS4CFT3.Scalar.Thermal.Polar.Flux
