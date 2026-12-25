import AdS4CFT3.DiskQESCovariantNullNesting

/-!
# Intersecting boundary cuts do not give pasted bulk extremal graphs

Although their regulated conditional mutual information tends to zero,
a genuine crossing on the boundary strictly separates in the interior:
the extremal union is not the larger of the two old graphs pointwise.
The amount is exactly the triangle-inequality defect of the positive
Dirichlet average, at finite depth and arbitrary boundary amplitude.
This distinguishes null-cone area valuation from an incorrect geometric
cut-and-paste identification of the extremizers themselves.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

theorem extension_additive {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension (fun y=>b y+c y) t φ=extension b t φ+extension c t φ := by
  unfold extension average; simp_rw [mul_add]
  rw [intervalIntegral.integral_add ((integrand_continuous kernel_regular.1 T B φ).intervalIntegrable ..)
    ((integrand_continuous kernel_regular.1 T C φ).intervalIntegrable ..),add_div]

theorem extension_scaled (f : ℝ→ℝ) (t φ k : ℝ) :
    extension (fun y=>k*f y) t φ=k*extension f t φ := by
  unfold extension average
  simp_rw [mul_left_comm (bulk t _) k]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem double_minimum (r s : ℝ) : 2*min r s=r+s-|r-s| := by
  rcases le_total r s with H|H
  · rw [min_eq_left H,abs_of_nonpos (sub_nonpos.mpr H)]; ring
  · rw [min_eq_right H,abs_of_nonneg (sub_nonneg.mpr H)]; ring

theorem extension_valuation {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension (fun y=>min (b y) (c y)) t φ+extension (fun y=>max (b y) (c y)) t φ=
      extension b t φ+extension c t φ := by
  rw [←extension_additive (B.min C) (B.max C) T φ,←extension_additive B C T φ]
  congr 1; funext y; exact min_add_max _ _

theorem paste_defect {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    2*(min (extension b t φ) (extension c t φ)-extension (fun y=>min (b y) (c y)) t φ)=
      extension (fun y=>|b y-c y|) t φ-|extension b t φ-extension c t φ| := by
  have M : (fun y=>2*min (b y) (c y))=(fun y=>b y+c y-|b y-c y|) := funext fun y=>double_minimum _ _
  have E:=congrArg (fun f:ℝ→ℝ=>extension f t φ) M
  change extension (fun y=>2*min (b y) (c y)) t φ=extension (fun y=>b y+c y-|b y-c y|) t φ at E
  rw [extension_scaled,←extension_difference (b:=fun y=>|b y-c y|) (c:=fun y=>b y+c y) (B.sub C).abs (B.add C) T φ,extension_additive B C T φ] at E
  rw [mul_sub,double_minimum]; linarith only [E]

theorem crossed_interior {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    (rightArc : ∃y∈Icc (-π) π,b y<c y) (leftArc : ∃y∈Icc (-π) π,c y<b y)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension (fun y=>min (b y) (c y)) t φ<min (extension b t φ) (extension c t φ) ∧
    max (extension b t φ) (extension c t φ)<extension (fun y=>max (b y) (c y)) t φ := by
  obtain ⟨x,X,A⟩:=rightArc; obtain ⟨y,Y,D⟩:=leftArc
  have V:=strict_interior_nesting (B.min C) B (fun z=>min_le_left _ _)
    ⟨y,Y,by change min (b y) (c y)<b y; rwa [min_eq_right D.le]⟩ T φ
  have W:=strict_interior_nesting (B.min C) C (fun z=>min_le_right _ _)
    ⟨x,X,by change min (b x) (c x)<c x; rwa [min_eq_left A.le]⟩ T φ
  have P:=strict_interior_nesting B (B.max C) (fun z=>le_max_left _ _)
    ⟨x,X,by change b x<max (b x) (c x); rwa [max_eq_right A.le]⟩ T φ
  have Q:=strict_interior_nesting C (B.max C) (fun z=>le_max_right _ _)
    ⟨y,Y,by change c y<max (b y) (c y); rwa [max_eq_left D.le]⟩ T φ
  exact ⟨lt_min V W,max_lt P Q⟩

#print axioms paste_defect
#print axioms crossed_interior
end AdS4CFT3.DiskQES.ConeKernel
