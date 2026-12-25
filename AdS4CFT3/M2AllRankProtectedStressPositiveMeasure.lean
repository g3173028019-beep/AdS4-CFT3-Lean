import AdS4CFT3.M2AllRankProtectedTraceLocalizedGram
import AdS4CFT3.M2AllRankProtectedStressPointwiseBounds
/-!
# Positive averaging in the actual zero-FI finite-rank Fermi minor

All expectations below use the original k=1 determinant minor,
not a substitute measure. The previously proved strict positive
vacuum mass cancels the actual Weyl normalization. In particular
a pointwise stress moment inequality transports to its original
integrated localized observable without factorizing averages.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset MeasureTheory Oscillatory
open M2AllRankOrdered M2AllRankTraceGram QuantumGas MassGas
noncomputable section
variable {N:ℕ}

def average (f:Vec N→ℝ):ℝ:=(∫x,minor 1 x*f x)/vacuumMinorMass N

theorem average_actual (f:Vec N→ℝ):
    (normalized 0 (fun x=>(f x:ℂ))).re=average f:=by
  rw [normalized_zero_real,Complex.ofReal_re]
  rfl

theorem real_minor_integrable {f:Vec N→ℝ}
    (h:Tame (fun x=>(f x:ℂ))):
    Integrable (fun x=>minor 1 x*f x):=by
  obtain ⟨C,B,B0,M⟩:=h
  have F:Continuous f:=by
    have hC:=Complex.continuous_re.comp C
    change Continuous (fun x:Vec N=>(f x:ℂ).re) at hC
    simpa only [Complex.ofReal_re] using hC
  have H:AEStronglyMeasurable (fun x=>minor 1 x*f x) volume:=
    ((continuous_minor (k:=1) (by decide)).mul F).aestronglyMeasurable
  apply ((minor_integrable (k:=1) (by decide)).mul_const B).mono' H
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1]
  have P:|f x|≤B:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using M x
  exact mul_le_mul_of_nonneg_left P (minor_bounds (k:=1) (by decide) x).1

theorem average_const (N:ℕ) (c:ℝ):average (fun _:Vec N=>c)=c:=by
  unfold average
  rw [integral_mul_const,←vacuumMinorMass]
  exact mul_div_cancel_left₀ c (vacuum_minor_mass_pos N).ne'

theorem average_mono {f g:Vec N→ℝ}
    (F:Tame (fun x=>(f x:ℂ))) (G:Tame (fun x=>(g x:ℂ)))
    (H:∀x,f x≤g x):average f≤average g:=by
  unfold average
  exact div_le_div_of_nonneg_right
    (integral_mono (real_minor_integrable F) (real_minor_integrable G)
      (fun x=>mul_le_mul_of_nonneg_left (H x) (minor_bounds (k:=1) (by decide) x).1))
    (vacuum_minor_mass_pos N).le

theorem affine_tame {f:Vec N→ℝ} (F:Tame (fun x=>(f x:ℂ))) (a b:ℝ):
    Tame (fun x=>((a*f x+b:ℝ):ℂ)):=by
  simpa only [Complex.ofReal_add,Complex.ofReal_mul] using
    ((tame_const (N:=N) (a:ℂ)).mul F).add (tame_const (b:ℂ))

theorem average_affine {f:Vec N→ℝ} (F:Tame (fun x=>(f x:ℂ))) (a b:ℝ):
    average (fun x=>a*f x+b)=a*average f+b:=by
  unfold average
  have E:(fun x:Vec N=>minor 1 x*(a*f x+b))=
    (fun x=>a*(minor 1 x*f x)+minor 1 x*b):=by funext x;ring
  rw [E,integral_add ((real_minor_integrable F).const_mul a)
    ((minor_integrable (k:=1) (by decide)).mul_const b),integral_const_mul,
    integral_mul_const,←vacuumMinorMass]
  have D:vacuumMinorMass N≠0:=(vacuum_minor_mass_pos N).ne'
  field_simp [D]
  <;>ring

theorem actual_mean_square_lower {f:Vec N→ℝ} (F:Tame (fun x=>(f x:ℂ))):
    average f^2≤average (fun x=>f x^2):=by
  let a:=average f
  have F2:Tame (fun x=>((f x^2:ℝ):ℂ)):=by
    simpa only [Complex.ofReal_pow] using F.power 2
  have L:=average_mono (affine_tame F (2*a) (-a^2)) F2
    (fun x=>by nlinarith [sq_nonneg (f x-a)])
  rw [average_affine F] at L
  change average f^2≤_
  change 2*(average f)*average f+ -(average f)^2≤_ at L
  linarith [L]

end
end AdS4CFT3.M2AllRankProtectedStressBounds
