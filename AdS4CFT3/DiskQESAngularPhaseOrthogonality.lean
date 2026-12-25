import AdS4CFT3.DiskQESAngularAllModeOrthogonality

/-!
# Exact Fourier orthogonality for independent phases

A shifted nonzero integer Fourier mode has zero full-circle
mean. Products of real phase-resolved sine and cosine waves
vanish at unequal frequencies. Equal positive modes carry
the factor π cos(α−β), while two zero modes are constant
and retain their independent factors with volume 2π.
This is the physical angular weighting of the phase-resolved
weak Jacobi pairing.
-/
noncomputable section
open Real MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic

theorem phased_integer_cosine_mean (n : ℤ) (α : ℝ):
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ+α))=if n=0 then 2*π*cos α else 0 := by
  by_cases H:n=0
  · subst n;simp <;>ring
  · rw [if_neg H]
    have P:(n:ℝ)≠0:=by exact_mod_cast H
    have D (φ:ℝ):HasDerivAt (fun φ=>sin ((n:ℝ)*φ+α)/(n:ℝ)) (cos ((n:ℝ)*φ+α)) φ:=by
      apply ((((hasDerivAt_id' φ).const_mul (n:ℝ)).add_const α).sin.div_const (n:ℝ)).congr_deriv
      field_simp [P]
    have C:Continuous (fun φ:ℝ=>cos ((n:ℝ)*φ+α)):=by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _=>D φ) (C.intervalIntegrable _ _)]
    rw [show (n:ℝ)*(2*π)+α=α+(n:ℝ)*(2*π) by ring,sin_add_int_mul_two_pi]
    simp

def phasedCosineFactor (n m : ℕ) (α β : ℝ) :=
  if n=m then if n=0 then 2*π*cos α*cos β else π*cos (α-β) else 0

def phasedSineFactor (n m : ℕ) (α β : ℝ) :=
  if n=m then if n=0 then 2*π*sin α*sin β else π*cos (α-β) else 0

theorem phased_cosine_product (n m : ℕ) (α β : ℝ):
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ+α)*cos ((m:ℝ)*φ+β))=phasedCosineFactor n m α β := by
  have F:(fun φ:ℝ=>cos ((n:ℝ)*φ+α)*cos ((m:ℝ)*φ+β))=
      fun φ=>(cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ+(α+β))+cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ+(α-β)))/2:=by
    funext φ;push_cast
    rw [show ((n:ℝ)+m)*φ+(α+β)=((n:ℝ)*φ+α)+((m:ℝ)*φ+β) by ring,
      show ((n:ℝ)-m)*φ+(α-β)=((n:ℝ)*φ+α)-((m:ℝ)*φ+β) by ring]
    generalize (n:ℝ)*φ+α=A
    generalize (m:ℝ)*φ+β=B
    simp only [cos_add,cos_sub];ring
  have C:Continuous (fun φ:ℝ=>cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ+(α+β))):=by fun_prop
  have D:Continuous (fun φ:ℝ=>cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ+(α-β))):=by fun_prop
  have H1:=phased_integer_cosine_mean ((n:ℤ)+m) (α+β)
  have H2:=phased_integer_cosine_mean ((n:ℤ)-m) (α-β)
  push_cast at H1 H2
  rw [F,intervalIntegral.integral_div,intervalIntegral.integral_add (C.intervalIntegrable _ _) (D.intervalIntegrable _ _)]
  push_cast
  rw [H1,H2]
  unfold phasedCosineFactor
  by_cases E:n=m
  · subst m
    by_cases Z:n=0
    · subst n;simp [cos_add,cos_sub];ring
    · have P:(n:ℤ)+(n:ℤ)≠0:=by omega
      simp [Z,P];ring
  · have P:(n:ℤ)+(m:ℤ)≠0:=by omega
    have Q:(n:ℤ)-(m:ℤ)≠0:=by omega
    simp [E,P,Q]

theorem phased_sine_product (n m : ℕ) (α β : ℝ):
    (∫φ in (0:ℝ)..2*π,sin ((n:ℝ)*φ+α)*sin ((m:ℝ)*φ+β))=phasedSineFactor n m α β := by
  have F:(fun φ:ℝ=>sin ((n:ℝ)*φ+α)*sin ((m:ℝ)*φ+β))=
      fun φ=>(cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ+(α-β))-cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ+(α+β)))/2:=by
    funext φ;push_cast
    rw [show ((n:ℝ)-m)*φ+(α-β)=((n:ℝ)*φ+α)-((m:ℝ)*φ+β) by ring,
      show ((n:ℝ)+m)*φ+(α+β)=((n:ℝ)*φ+α)+((m:ℝ)*φ+β) by ring]
    generalize (n:ℝ)*φ+α=A
    generalize (m:ℝ)*φ+β=B
    simp only [cos_sub,cos_add];ring
  have C:Continuous (fun φ:ℝ=>cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ+(α-β))):=by fun_prop
  have D:Continuous (fun φ:ℝ=>cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ+(α+β))):=by fun_prop
  have H1:=phased_integer_cosine_mean ((n:ℤ)+m) (α+β)
  have H2:=phased_integer_cosine_mean ((n:ℤ)-m) (α-β)
  push_cast at H1 H2
  rw [F,intervalIntegral.integral_div,intervalIntegral.integral_sub (C.intervalIntegrable _ _) (D.intervalIntegrable _ _)]
  push_cast
  rw [H2,H1]
  unfold phasedSineFactor
  by_cases E:n=m
  · subst m
    by_cases Z:n=0
    · subst n;simp [cos_add,cos_sub];ring
    · have P:(n:ℤ)+(n:ℤ)≠0:=by omega
      simp [Z,P];ring
  · have P:(n:ℤ)+(m:ℤ)≠0:=by omega
    have Q:(n:ℤ)-(m:ℤ)≠0:=by omega
    simp [E,P,Q]

#print axioms phased_cosine_product
#print axioms phased_sine_product
end AdS4CFT3.DiskQES.Harmonic
