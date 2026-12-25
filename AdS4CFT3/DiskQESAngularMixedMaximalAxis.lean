import AdS4CFT3.DiskQESAngularGeneratedAxisWeights

/-!
# True regular-axis cancellation of arbitrary mixed maximal cubic harmonics

For a finite superposition of angular modes, each ordered triple
of regular branches contributes the cubic coefficient at their sum
frequency m=n₁+n₂+n₃. The pairwise physical gradient contraction
in its sum channel has an exact factor of the axis gap, not just
an asymptotic cancellation. Its mixed maximal radial and angular
currents cancel the remaining apparent inverse gap after taking
the Euler divergence. The resulting mixed source equals B_m times
a regular rational coefficient, so the full singular m Green
weight is finite at the physical axis. This generalizes the
single-mode 3n cancellation rather than assuming independent
single-harmonic nonlinear evolution.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT Harmonic

def mixedPairSum (n m : ℝ) (u v a b : ℝ→ℝ) (t : ℝ) :=
  ang t*v t*b t-n*m*u t*a t/ang t

def mixedMaxRadial (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  -radialWeight t*f t*mixedPairSum n m u v a b t/8

def mixedMaxAngular (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  k*angularWeight t*e t*mixedPairSum n m u v a b t/8

def mixedMaxSource (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  deriv (mixedMaxRadial n m k u v a b e f) t+(n+m+k)*mixedMaxAngular n m k u v a b e f t

def mixedAxisPoly (n m t : ℝ) := 1+(n+m)*t+t^2
def mixedAxisF (n m k t : ℝ) := (k+t)/t*mixedAxisPoly n m t
def mixedAxisJet (n m k t : ℝ) := -k/t^2*mixedAxisPoly n m t+
  (k+t)/t*(n+m+2*t)

theorem regular_B_add (n m : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    B (n+m) t=B n t*B m t := by
  unfold B
  rw [show (n+m)/2=n/2+m/2 by ring,rpow_add (pos T.1.le T.2)]

theorem mixed_pair_sum_exact (n m c d : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedPairSum n m (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) t=
      -c*d*n*m*B (n+m) t*mixedAxisPoly n m t := by
  unfold mixedPairSum ang U vel mixedAxisPoly
  rw [regular_B_add n m T]
  field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem mixed_regular_max_radial (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedMaxRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x)
      (fun x=>e*U k x) (fun x=>e*vel k x) t=
      -(c*d*e*n*m*k/8)*mixedAxisF n m k t*B (n+m+k) t := by
  unfold mixedMaxRadial
  rw [mixed_pair_sum_exact n m c d T,regular_B_add (n+m) k T]
  unfold radialWeight ang vel mixedAxisF
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem mixed_regular_max_angular (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedMaxAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x)
      (fun x=>e*U k x) (fun x=>e*vel k x) t=
      -(c*d*e*n*m*k/8)*(1+k*t)*mixedAxisPoly n m t/(t^2*(1-t^2))*B (n+m+k) t := by
  unfold mixedMaxAngular
  rw [mixed_pair_sum_exact n m c d T,regular_B_add (n+m) k T]
  unfold angularWeight ang U;ring

theorem mixed_axis_F_d (n m k : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (mixedAxisF n m k) (mixedAxisJet n m k t) t := by
  have D:=hasDerivAt_id' t
  have A:HasDerivAt (mixedAxisPoly n m) (n+m+2*t) t:=by
    unfold mixedAxisPoly
    convert (((D.const_mul (n+m)).const_add 1).fun_add (D.fun_pow 2)) using 1 <;>ring
  unfold mixedAxisF mixedAxisJet
  apply (((D.const_add k).fun_div D T.1.ne').fun_mul A).congr_deriv
  field_simp [T.1.ne'] <;>ring

theorem mixed_max_source_exact (n m k c d e : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    mixedMaxSource n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x)
      (fun x=>e*U k x) (fun x=>e*vel k x) t=
      -(c*d*e*n*m*k/8)*(mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*B (n+m+k) t := by
  have D:=(((mixed_axis_F_d n m k T).fun_mul (BD (n+m+k) T.1.le T.2)).const_mul (-(c*d*e*n*m*k/8)))
  have H:deriv (mixedMaxRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
      (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t=
      deriv (fun x=> -(c*d*e*n*m*k/8)*(mixedAxisF n m k x*B (n+m+k) x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [mixed_regular_max_radial n m k c d e X];ring
  unfold mixedMaxSource
  rw [H,D.deriv,mixed_regular_max_angular n m k c d e T]
  unfold mixedAxisF
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem mixed_max_axis_weights (n m k c d e : ℝ) (N : 1<n+m+k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorMode (n+m+k) t*(-(c*d*e*n*m*k/8)*
      (mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*B (n+m+k) t)=
      -(c*d*e*n*m*k/8)*(mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*
        ((1+(n+m+k)*t)*(B (n+m+k) t)^2-(1-(n+m+k)*t))/wr (n+m+k) ∧
    U (n+m+k) t*(-(c*d*e*n*m*k/8)*
      (mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*B (n+m+k) t)=
      -(c*d*e*n*m*k/8)*(mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*
        (1+(n+m+k)*t)*(B (n+m+k) t)^2 := by
  have V:0<B (n+m+k) t:=rpow_pos_of_pos (pos T.1.le T.2) _
  unfold anchorMode U
  rw [reciprocal_power (n+m+k) T]
  constructor <;>field_simp [V.ne',(wr_pos N).ne'] <;>ring

#print axioms mixed_max_source_exact
#print axioms mixed_max_axis_weights
end AdS4CFT3.DiskQES.Angular
