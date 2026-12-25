import AdS4CFT3.DistantDiskFLMScalarChordCore

/-! Actual composition of the invariant chord jets in the massive KG operator. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen
def laplace (f : ℝ→ℝ→ℝ) (r z : ℝ) :=
  z^2*(deriv (fun x=>deriv (fun y=>f y z) x) r+
    2/r*deriv (fun x=>f x z) r+deriv (fun x=>deriv (f r) x) z)-2*z*deriv (f r) z

def chordKernel (a : ℝ) (F : ℝ→ℝ) (r z : ℝ) := F (chord a r z)

structure ChordJets (F F1 F2 : ℝ→ℝ) : Prop where
  value : ∀s>1,HasDerivAt F (F1 s) s
  slope : ∀s>1,HasDerivAt F1 (F2 s) s

theorem radial_kernel_jet {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    HasDerivAt (fun r=>chordKernel a F r z) (F1 (chord a r z)*chordR a r z) r :=
  (H.value _ (chord_gt_one A R Z)).comp r (chord_r_d a r z A.ne' Z.ne')

theorem normal_kernel_jet {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    HasDerivAt (chordKernel a F r) (F1 (chord a r z)*chordZ a r z) z :=
  (H.value _ (chord_gt_one A R Z)).comp z (chord_z_d a r z A.ne' Z.ne')

theorem radial_kernel_second {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    HasDerivAt (fun x=>deriv (fun y=>chordKernel a F y z) x)
      (F2 (chord a r z)*(chordR a r z)^2+F1 (chord a r z)*chordRR a z) r := by
  have D:=(H.slope _ (chord_gt_one A R Z)).comp r (chord_r_d a r z A.ne' Z.ne')
  have E:=D.fun_mul (chord_rr_d a r z)
  have V : HasDerivAt (fun x=>F1 (chord a x z)*chordR a x z)
      (F2 (chord a r z)*(chordR a r z)^2+F1 (chord a r z)*chordRR a z) r :=
    E.congr_deriv (by simp only [Function.comp_apply]; ring)
  apply V.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds R] with x X using (radial_kernel_jet H A X Z).deriv

theorem normal_kernel_second {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    HasDerivAt (fun x=>deriv (chordKernel a F r) x)
      (F2 (chord a r z)*(chordZ a r z)^2+F1 (chord a r z)*chordZZ a r z) z := by
  have D:=(H.slope _ (chord_gt_one A R Z)).comp z (chord_z_d a r z A.ne' Z.ne')
  have E:=D.fun_mul (chord_zz_d a r z A.ne' Z.ne')
  have V : HasDerivAt (fun x=>F1 (chord a r x)*chordZ a r x)
      (F2 (chord a r z)*(chordZ a r z)^2+F1 (chord a r z)*chordZZ a r z) z :=
    E.congr_deriv (by simp only [Function.comp_apply]; ring)
  apply V.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds Z] with x X using (normal_kernel_jet H A R X).deriv

theorem actual_invariant_laplacian {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    laplace (chordKernel a F) r z=(chord a r z^2-1)*F2 (chord a r z)+4*chord a r z*F1 (chord a r z) := by
  unfold laplace
  rw [(radial_kernel_second H A R Z).deriv,(normal_kernel_second H A R Z).deriv,
    (radial_kernel_jet H A R Z).deriv,(normal_kernel_jet H A R Z).deriv]
  linear_combination F2 (chord a r z)*chord_gradient_square a r z A.ne' Z.ne' +
    F1 (chord a r z)*chord_laplacian a r z A.ne' R.ne' Z.ne'

theorem actual_massive_KG {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2) (m2 : ℝ)
    (E : ∀s>1,(s^2-1)*F2 s+4*s*F1 s-m2*F s=0)
    {a r z : ℝ} (A : 0<a) (R : 0<r) (Z : 0<z) :
    laplace (chordKernel a F) r z-m2*chordKernel a F r z=0 := by
  rw [actual_invariant_laplacian H A R Z]
  exact E (chord a r z) (chord_gt_one A R Z)

#print axioms actual_invariant_laplacian
#print axioms actual_massive_KG
end AdS4CFT3.DistantDiskFLM.ScalarGreen
