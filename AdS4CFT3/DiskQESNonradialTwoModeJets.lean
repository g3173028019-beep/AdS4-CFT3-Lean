import AdS4CFT3.DiskQESNonradialCorrectedGraphResidual
import AdS4CFT3.DiskQESNonradialCubicCorrection

/-!
# Genuine C² interior jets of the n and 3n harmonic Green correction

The correction for a single mode is a sum of two actual radial
Green functions with cosines. The radial current equation implies
differentiability of each radial slope because the Jacobi weight
is strictly positive on the interior. We prove the complete
graph-jet hypothesis needed for the exact nonlinear current.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic AnnularRT

def radialC2 (u : ℝ→ℝ) : Prop :=
  ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t

def twoMode (n m : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :=
  u t*cos (n*φ)+v t*cos (m*φ)

theorem two_mode_radial {n m : ℝ} {u v : ℝ→ℝ} (U : radialC2 u) (V : radialC2 v)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (twoMode n m u v) t φ=deriv u t*cos (n*φ)+deriv v t*cos (m*φ) :=
  (((U t T).1.hasDerivAt.mul_const (cos (n*φ))).fun_add
    ((V t T).1.hasDerivAt.mul_const (cos (m*φ)))).deriv

theorem two_mode_angular (n m : ℝ) (u v : ℝ→ℝ) (t φ : ℝ) :
    HasDerivAt (twoMode n m u v t)
      (-n*u t*sin (n*φ)-m*v t*sin (m*φ)) φ := by
  have A:=((hasDerivAt_id' φ).const_mul n).cos.const_mul (u t)
  have B:=((hasDerivAt_id' φ).const_mul m).cos.const_mul (v t)
  unfold twoMode
  apply (A.fun_add B).congr_deriv;ring

theorem two_mode_jets {n m : ℝ} {u v : ℝ→ℝ} (U : radialC2 u) (V : radialC2 v):
    InteriorGraphJets (twoMode n m u v) := by
  constructor
  · intro t T φ
    exact (((U t T).1.hasDerivAt.mul_const (cos (n*φ))).fun_add
      ((V t T).1.hasDerivAt.mul_const (cos (m*φ)))).differentiableAt
  · intro t T φ
    exact (two_mode_angular n m u v t φ).differentiableAt
  · intro t T φ
    have D : DifferentiableAt ℝ (fun t=>deriv u t*cos (n*φ)+deriv v t*cos (m*φ)) t:=
      ((U t T).2.mul_const _).add ((V t T).2.mul_const _)
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using two_mode_radial U V X φ
  · intro t T φ
    have D : DifferentiableAt ℝ (fun t=> -n*u t*sin (n*φ)-m*v t*sin (m*φ)) t:=by
      have A:=(U t T).1;have B:=(V t T).1;fun_prop
    apply D.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>(two_mode_angular n m u v x φ).deriv
  · intro t T φ
    have E : graphRadial (twoMode n m u v) t=
        (fun φ=>deriv u t*cos (n*φ)+deriv v t*cos (m*φ)):=funext (two_mode_radial U V T)
    rw [E];fun_prop
  · intro t T φ
    have E : graphAngular (twoMode n m u v) t=
        (fun φ=> -n*u t*sin (n*φ)-m*v t*sin (m*φ)):=funext fun x=>(two_mode_angular n m u v t x).deriv
    rw [E];fun_prop

theorem radial_C2_neg {u : ℝ→ℝ} (U : radialC2 u) : radialC2 (fun x=> -u x) := by
  intro t T
  refine ⟨(U t T).1.neg,?_⟩
  rw [show deriv (fun x=> -u x)=fun x=> -deriv u x from funext fun x=>deriv.neg]
  exact (U t T).2.neg

theorem response_radial_C2 {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    radialC2 (response n j) := by
  intro t T
  refine ⟨(response_deriv n J T).differentiableAt,?_⟩
  have C : DifferentiableAt ℝ p t:=by unfold p;fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have P : p t≠0:=by rw [←(weights_agree t).1]; unfold radialWeight;exact (div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne'
  have D:=((response_equation N J T).differentiableAt.div C P)
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have Y : p x≠0:=by rw [←(weights_agree x).1]; unfold radialWeight;exact (div_pos (ang_pos X) (sq_pos_of_pos X.1)).ne'
  change deriv (response n j) x=(p x*deriv (response n j) x)/p x
  field_simp [Y]

theorem cubic_correction_jets {n : ℝ} (N : 1<n) {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k):
    InteriorGraphJets (cubicCorrection n j k) := by
  have N3:1<3*n:=by linarith
  have E:cubicCorrection n j k=
      twoMode n (3*n) (fun x=> -response n j x) (fun x=> -response (3*n) k x):=by
    funext t φ;unfold cubicCorrection singleMode twoMode;ring
  rw [E]
  exact two_mode_jets (radial_C2_neg (response_radial_C2 N J)) (radial_C2_neg (response_radial_C2 N3 K))

#print axioms cubic_correction_jets
end AdS4CFT3.DiskQES.Angular
