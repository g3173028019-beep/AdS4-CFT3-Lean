import AdS4CFT3.DiskQESCovariantConeHarmonicMeasure

/-!
# Full normalized Poisson spectrum on the HRT disk

Multiplication by 1−a cosθ gives the ordinary measure a two-step
moment recurrence. Its zeroth channel is fixed by the actual kernel
mass and its first channel by the constant right-hand side. The
recurrence thus determines every natural angular momentum, without
imposing a convergence condition on a formal boundary expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum

theorem mean_sum {f g : ℝ→ℝ} (F : Continuous f) (G : Continuous g) :
    meanRim (fun x=>f x+g x)=meanRim f+meanRim g := by simpa only [one_mul] using mean_linear F G 1 1

theorem simple_normalizes_point {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (θ : ℝ) :
    simple t θ*(1-lat t*cos θ)=t := div_mul_cancel₀ _ (denom_pos T θ).ne'

theorem simple_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : lat t*moment (simple t) 1=1-t := by
  have Q (θ : ℝ) : lat t*(simple t θ*probe 1 θ)=simple t θ-t := by
    simp only [probe,Nat.cast_one,one_mul]
    linear_combination (norm:=ring_nf) -(simple_normalizes_point T θ)
  have V:=congrArg meanRim (funext Q)
  have C : meanRim (fun θ=>simple t θ-t)=1-t := by
    have H:=mean_linear (simple_cont T) (continuous_const (y:=(1:ℝ))) 1 (-t)
    simpa only [one_mul,mul_one,mean_const,simple_probability T,sub_eq_add_neg] using H
  rw [mean_scale,C] at V; exact V

theorem simple_recurrence {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) :
    2*moment (simple t) (n+1)=lat t*(moment (simple t) n+moment (simple t) (n+2)) := by
  let v:=fun (k:ℕ) y=>simple t y*probe k y
  have M (k:ℕ) : Continuous (v k) := (simple_cont T).mul (probe_cont k)
  have H (y:ℝ) : 2*v (n+1) y+(-lat t)*(v n y+v (n+2) y)=(2*t)*probe (n+1) y := by
    have W:=simple_normalizes_point T y; have C:=(neighbors n y).1
    unfold v
    rw [←mul_add,add_comm (probe n y) (probe (n+2) y),C]
    linear_combination (norm:=ring_nf) (2*probe (n+1) y)*W
  have E:=congrArg meanRim (funext H)
  rw [mean_linear (f:=v (n+1)) (g:=fun y=>v n y+v (n+2) y) (M (n+1)) ((M n).add (M (n+2))),mean_sum (M n) (M (n+2)),mean_scale,harmonic_mean (Nat.zero_lt_succ n),mul_zero] at E
  change 2*meanRim (v (n+1))=lat t*(meanRim (v n)+meanRim (v (n+2)))
  linarith only [E]

theorem attenuation_laws {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    0<attenuation t ∧ lat t*attenuation t=1-t ∧ lat t*(1+attenuation t^2)=2*attenuation t ∧
    lat t*(1-attenuation t^2)=2*attenuation t*t := by
  have a:=lat_data T; have z : 0<1+t:=by linarith only [T.1]
  refine ⟨div_pos a.1 z,?_,?_,?_⟩
  · unfold attenuation; field_simp [z.ne']; nlinarith only [a.2.2]
  · unfold attenuation; field_simp [z.ne']; linear_combination (norm:=ring_nf) lat t*a.2.2
  · unfold attenuation; field_simp [z.ne']; linear_combination (norm:=ring_nf) -lat t*a.2.2

theorem simple_multipliers {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n : ℕ) :
    moment (simple t) n=attenuation t^n := by
  have A:=attenuation_laws T; have a:=(lat_data T).1.ne'
  induction n using Nat.twoStepInduction with
  | zero => simpa only [moment,probe,Nat.cast_zero,zero_mul,cos_zero,mul_one,pow_zero] using simple_probability T
  | one =>
    rw [pow_one]; exact mul_left_cancel₀ a ((simple_one T).trans A.2.1.symm)
  | more n h1 h2 =>
    have C:=simple_recurrence T n; rw [h1,h2,pow_succ] at C
    apply mul_left_cancel₀ a
    rw [pow_add (attenuation t) n 2]
    linear_combination (norm:=ring_nf) -C + (attenuation t)^n*A.2.2.1.symm

#print axioms simple_multipliers
end AdS4CFT3.DiskQES.ConeKernel.Spectrum
