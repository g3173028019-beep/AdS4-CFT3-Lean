import AdS4CFT3.DiskQESAngularRegularInverseMomentumLocality

/-! # Smooth rescaled physical momenta across the conformal rim

The physical nonlinear current has explicit t⁻² weights. Rescale
both components by t² and use the exact normalized Gram expression
Γ²=1+(1−t²)R²+A²/(1−t²). It is nonsingular near t=0. A genuine
smooth rim collar cutoff extends the rescaled momentum pair globally
without imposing a boundary condition on the physical current.
The first rescaled radial rim derivative will control the possible
linear term in R, and hence the actual normalizable height trace.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def regularRimGramRoot (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  sqrt (1+ang x.1*(R x)^2+(A x)^2/ang x.1)

def regularRimCollar : ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩

def regularRimRescaledRadial (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  regularRimCollar x.1* (ang x.1*R x/regularRimGramRoot R A x)

def regularRimRescaledAngular (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  regularRimCollar x.1* (A x/ang x.1/regularRimGramRoot R A x)

theorem regular_rim_gram_root_positive {R A : ℝ×ℝ→ℝ} {x : ℝ×ℝ} (T : |x.1|<1):
    0<regularRimGramRoot R A x := by
  have W:0<ang x.1:=by
    unfold ang
    have V:=abs_lt.mp T
    nlinarith only [mul_pos (show 0<1-x.1 by linarith only [V.2]) (show 0<1+x.1 by linarith only [V.1])]
  unfold regularRimGramRoot
  exact sqrt_pos.mpr (by positivity)

theorem regular_rim_gram_root_contDiffAt {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A)
    {x : ℝ×ℝ} (T : |x.1|<1): ContDiffAt ℝ 2 (regularRimGramRoot R A) x := by
  have W:0<ang x.1:=by
    unfold ang;have V:=abs_lt.mp T
    nlinarith only [mul_pos (show 0<1-x.1 by linarith only [V.2]) (show 0<1+x.1 by linarith only [V.1])]
  have D:ContDiffAt ℝ 2 (fun y:ℝ×ℝ=>ang y.1) x:=by unfold ang;fun_prop
  have E:ContDiffAt ℝ 2 (fun y:ℝ×ℝ=>1+ang y.1*(R y)^2+(A y)^2/ang y.1) x:=
    (contDiffAt_const.add (D.mul (CR.contDiffAt.pow 2))).add ((CA.contDiffAt.pow 2).div D W.ne')
  unfold regularRimGramRoot
  exact E.sqrt (by positivity : 0<1+ang x.1*(R x)^2+(A x)^2/ang x.1).ne'

theorem regular_rim_collar_one {t : ℝ} (T : |t|≤1/4):
    regularRimCollar t=1 := by
  apply regularRimCollar.one_of_mem_closedBall
  change dist t 0≤1/4
  simpa only [Real.dist_eq,sub_zero] using T

theorem regular_rim_collar_zero {t : ℝ} (T : 1/2≤|t|):
    regularRimCollar t=0 := by
  apply regularRimCollar.zero_of_le_dist
  change 1/2≤dist t 0
  simpa only [Real.dist_eq,sub_zero] using T

theorem regular_rim_rescaled_momenta_contDiff {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A):
    ContDiff ℝ 2 (regularRimRescaledRadial R A) ∧ ContDiff ℝ 2 (regularRimRescaledAngular R A) := by
  rw [contDiff_iff_contDiffAt,contDiff_iff_contDiffAt]
  have B:ContDiff ℝ 2 (fun y:ℝ×ℝ=>regularRimCollar y.1):=regularRimCollar.contDiff.comp contDiff_fst
  have D:ContDiff ℝ 2 (fun y:ℝ×ℝ=>ang y.1):=by unfold ang;fun_prop
  constructor
  · intro x
    by_cases T:|x.1|<1
    · exact B.contDiffAt.mul (((D.contDiffAt.mul CR.contDiffAt).div (regular_rim_gram_root_contDiffAt CR CA T)
        (regular_rim_gram_root_positive (R:=R) (A:=A) T).ne'))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have X:1/2 < |x.1|:=lt_of_lt_of_le (by norm_num) (not_lt.mp T)
      have O:IsOpen {y:ℝ×ℝ | (1/2:ℝ) < |y.1|}:=isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [O.mem_nhds (show x∈{y:ℝ×ℝ | (1/2:ℝ) < |y.1|} from X)] with y Y
      change (1/2:ℝ) < |y.1| at Y
      unfold regularRimRescaledRadial
      rw [regular_rim_collar_zero (le_of_lt Y),zero_mul]
  · intro x
    by_cases T:|x.1|<1
    · have W:0<ang x.1:=by
        unfold ang;have V:=abs_lt.mp T
        nlinarith only [mul_pos (show 0<1-x.1 by linarith only [V.2]) (show 0<1+x.1 by linarith only [V.1])]
      exact B.contDiffAt.mul ((CA.contDiffAt.div D.contDiffAt W.ne').div
        (regular_rim_gram_root_contDiffAt CR CA T) (regular_rim_gram_root_positive (R:=R) (A:=A) T).ne')
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have X:1/2 < |x.1|:=lt_of_lt_of_le (by norm_num) (not_lt.mp T)
      have O:IsOpen {y:ℝ×ℝ | (1/2:ℝ) < |y.1|}:=isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [O.mem_nhds (show x∈{y:ℝ×ℝ | (1/2:ℝ) < |y.1|} from X)] with y Y
      change (1/2:ℝ) < |y.1| at Y
      unfold regularRimRescaledAngular
      rw [regular_rim_collar_zero (le_of_lt Y),zero_mul]

theorem regular_rim_gram_root_physical {R A : ℝ×ℝ→ℝ} {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    regularRimGramRoot R A x=gramRoot x.1 (R x) (A x) := by
  rw [actual_nonradial_gram_root_weight_pair T]
  unfold regularRimGramRoot radialWeight angularWeight
  congr 1
  field_simp [T.1.ne',(ang_pos T).ne']
  ring

theorem regular_rim_rescaled_momenta_physical {R A : ℝ×ℝ→ℝ} {x : ℝ×ℝ}
    (T : x.1∈Ioo (0:ℝ) (1/4)):
    regularRimRescaledRadial R A x=x.1^2*regularInverseRadialMomentum R A x ∧
      regularRimRescaledAngular R A x=x.1^2*regularInverseAngularMomentum R A x := by
  have U:x.1∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
  have G:0<gramRoot x.1 (R x) (A x):=by
    rw [←regular_rim_gram_root_physical U]
    exact regular_rim_gram_root_positive (by rw [abs_of_pos T.1];exact U.2)
  have B:=regular_rim_collar_one (by rw [abs_of_pos T.1];exact T.2.le)
  constructor
  · unfold regularRimRescaledRadial regularInverseRadialMomentum radialMomentum radialWeight
    rw [B,one_mul,regular_rim_gram_root_physical U]
    field_simp [T.1.ne',G.ne']
  · unfold regularRimRescaledAngular regularInverseAngularMomentum angularMomentum angularWeight
    rw [B,one_mul,regular_rim_gram_root_physical U]
    field_simp [T.1.ne',(ang_pos U).ne',G.ne']

#print axioms regular_rim_rescaled_momenta_contDiff
end AdS4CFT3.DiskQES.Angular
