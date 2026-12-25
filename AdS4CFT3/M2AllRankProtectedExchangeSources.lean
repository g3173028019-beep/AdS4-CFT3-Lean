import AdS4CFT3.M2AllRankProtectedExchangeGraph
import AdS4CFT3.M2AllRankProtectedTraceLocalizedGram
/-!
# Actual localized matrix-source order exchange and its quantum jump

A finite set of arbitrary matrix sources can be kept as spectators.
The whole original Gaussian generating functional changes by one
explicit exponential, independent of Cartan eigenvalues. This
projection of the genuine ordered localized model exhibits a
noncommutative contact even before taking any large-N limit.
-/
noncomputable section
open scoped Classical
open Finset Matrix
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N r:ℕ}

theorem actual_matrix_source_contact (x:Fin N→ℝ) (y:Fin r→Spinor)
    (A B s t:Fin r) (adj:B.val=A.val+1) (C D:ColorMatrix N):
    matrixPair x y s t C D=
      matrixPair x (exchangeSpinors A B y) (Equiv.swap A B s) (Equiv.swap A B t) C D+
        (D*C).trace*crossContact y A B s t:=by
  unfold matrixPair
  simp_rw [actual_adjacent_kernel_contact x y A B _ _ adj,mul_add,sum_add_distrib]
  rw [Matrix.trace,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  change (∑b:Fin N,C b a*D a b*crossContact y A B s t)=(D*C) a a*crossContact y A B s t
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  ring

variable {I:Type*} [Fintype I]

def gaussianContactExponent (y:Fin r→Spinor) (A B:Fin r)
    (site:I→Fin r) (C:I→ColorMatrix N) (z:I→ℂ):ℂ:=
  (∑i:I,∑j:I,z i*z j*((C j*C i).trace*crossContact y A B (site i) (site j)))/2

theorem actual_gaussian_adjacent_exchange (x:Fin N→ℝ) (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1) (site:I→Fin r)
    (C:I→ColorMatrix N) (z:I→ℂ):
    gaussianExponent x y site C z=
      gaussianExponent x (exchangeSpinors A B y) (Equiv.swap A B ∘ site) C z+
        gaussianContactExponent y A B site C z:=by
  unfold gaussianExponent gaussianContactExponent
  simp only [Function.comp_apply]
  simp_rw [actual_matrix_source_contact x y A B _ _ adj,mul_add,sum_add_distrib]
  ring

theorem actual_localized_gaussian_exchange (ζ:ℝ) (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1) (site:I→Fin r)
    (C:I→ColorMatrix N) (z:I→ℂ):
    normalized ζ (fun x=>Complex.exp (gaussianExponent x y site C z))=
      Complex.exp (gaussianContactExponent y A B site C z)*
        normalized ζ (fun x=>Complex.exp
          (gaussianExponent x (exchangeSpinors A B y) (Equiv.swap A B ∘ site) C z)):=by
  have H:(fun x=>Complex.exp (gaussianExponent x y site C z))=
      (fun x=>Complex.exp (gaussianContactExponent y A B site C z)*
        Complex.exp (gaussianExponent x (exchangeSpinors A B y)
          (Equiv.swap A B ∘ site) C z)):=by
    funext x
    rw [actual_gaussian_adjacent_exchange x y A B adj,Complex.exp_add,mul_comm]
  rw [H,factored_readout]

theorem actual_gaussian_exchange_integrable (ζ:ℝ) (y:Fin r→Spinor)
    (A B:Fin r) (site:I→Fin r) (C:I→ColorMatrix N) (z:I→ℂ):
    MeasureTheory.Integrable (fun x=>gasWeight ζ x*
      Complex.exp (gaussianExponent x y site C z)) ∧
    MeasureTheory.Integrable (fun x=>gasWeight ζ x*
      Complex.exp (gaussianExponent x (exchangeSpinors A B y)
        (Equiv.swap A B ∘ site) C z)):=by
  exact ⟨absolute_convergence ζ (exponent_tame _ _ _ _).exponential,
    absolute_convergence ζ (exponent_tame _ _ _ _).exponential⟩

lemma normalized_vacuum_one : normalized (N:=N) 0 (fun _=>1)=1:=by
  have E:=M2AllRankTraceGram.normalized_zero_real (N:=N) (fun _=>1)
  simp only [Complex.ofReal_one,mul_one] at E
  rw [E]
  change ((M2AllRankTraceGram.vacuumMinorMass N/
    M2AllRankTraceGram.vacuumMinorMass N:ℝ):ℂ)=1
  rw [div_self (M2AllRankTraceGram.vacuum_minor_mass_pos N).ne',Complex.ofReal_one]

theorem actual_constant_probe (z:ℂ):normalized (N:=N) 0 (fun _=>z)=z:=by
  have E:=factored_readout (N:=N) 0 z (fun _=>1)
  simpa only [mul_one,normalized_vacuum_one] using E

/-- The original finite-N matrix-source coupling has a nonzero order
jump at zero FI. This includes the physical center source (C=D=1),
and not merely a classical symmetric polynomial product. -/
theorem actual_localized_matrix_contact (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1) (C D:ColorMatrix N):
    normalized 0 (fun x=>matrixPair x y A B C D)-
      normalized 0 (fun x=>matrixPair x (exchangeSpinors A B y) B A C D)=
        (D*C).trace*flavor (y A) (y B):=by
  have H:(fun x=>matrixPair x y A B C D)=
      (fun x=>matrixPair x (exchangeSpinors A B y) B A C D+
        (D*C).trace*flavor (y A) (y B)):=by
    funext x
    simpa [crossContact,Equiv.swap_apply_left,Equiv.swap_apply_right] using
      actual_matrix_source_contact x y A B A B adj C D
  rw [H,actual_normalized_contact_add 0 _ _
    (trace_source_tame _ _ _ _ _) (tame_const _),actual_constant_probe]
  ring

theorem actual_localized_center_noncommutes (y:Fin r→Spinor)
    (A B:Fin r) (adj:B.val=A.val+1):
    normalized (N:=N) 0 (fun x=>matrixPair x y A B 1 1)-
      normalized (N:=N) 0 (fun x=>matrixPair x (exchangeSpinors A B y) B A 1 1)=
        (N:ℂ)*flavor (y A) (y B):=by
  simpa using actual_localized_matrix_contact (N:=N) y A B adj 1 1

end AdS4CFT3.M2AllRankOrdered
