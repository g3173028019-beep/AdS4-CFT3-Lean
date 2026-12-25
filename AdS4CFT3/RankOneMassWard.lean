import AdS4CFT3.RankOneMass
import AdS4CFT3.StressDictionary
import AdS4CFT3.OneLoopLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Rank-one mass susceptibility and the stress conventions

We prove the complete two-parameter Hessian of −log Z from the explicitly
evaluated mass-deformed matrix integral. The supersymmetric Ward relation
between mass susceptibility and the microscopic stress multiplet is an
explicit hypothesis. Its c_T counts a free real scalar as one; we prove its
conversion to the position C_T convention used by the gravity calculation. -/
noncomputable section
namespace AdS4CFT3.RankOneMass
open Real Filter MeasureTheory
open scoped Topology SchwartzMap

/-- The physical rank-one matter factor comes from the two mass-shifted
one-loop determinants, not a new choice of normalization. -/
theorem shifted_oneLoop (mp mm : ℝ) (z : ℝ×ℝ) :
    Tendsto (fun M : ℕ => ((OneLoop.chiralEigen (π*mp+(z.1-z.2)) M:ℂ)*
      (OneLoop.chiralEigen (-π*mm+(z.1-z.2)) M:ℂ))) atTop (𝓝 (matter (π*mp) (-π*mm) z)) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp (OneLoop.chiral_eigen_limit _)).mul
     (Complex.continuous_ofReal.continuousAt.tendsto.comp (OneLoop.chiral_eigen_limit _))

def freeEnergy (k : ℕ) (x y : ℝ) := -log (Z k x y)
def b : ℝ := π/2
def one (x : ℝ) := log (cosh (b*x))
def one' (x : ℝ) := b*sinh (b*x)/cosh (b*x)
def one'' (x : ℝ) := b^2/(cosh (b*x))^2

theorem freeEnergy_split {k : ℕ} (hk : 0<k) (x y : ℝ) :
    freeEnergy k x y=log (4*(k:ℝ))+one x+one y := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  simp only [freeEnergy,Z,log_inv,neg_neg]
  rw [log_mul (by positivity) (cosh_pos _).ne',log_mul (by positivity) (cosh_pos _).ne']
  unfold one b
  rw [show π/2*x=π*x/2 by ring,show π/2*y=π*y/2 by ring]

lemma one_has (x : ℝ) : HasDerivAt one (one' x) x := by
  have h := (Real.hasDerivAt_cosh (b*x)).comp x ((hasDerivAt_id x).const_mul b)
  apply (h.log (cosh_pos _).ne').congr_deriv
  simp only [Function.comp_apply,one']; ring

lemma one'_has (x : ℝ) : HasDerivAt one' (one'' x) x := by
  have h := (hasDerivAt_id x).const_mul b
  have H := (((Real.hasDerivAt_sinh (b*x)).comp x h).const_mul b).fun_div
    ((Real.hasDerivAt_cosh (b*x)).comp x h) (cosh_pos _).ne'
  apply H.congr_deriv
  unfold one''
  simp only [Function.comp_apply]
  field_simp [(cosh_pos _).ne']
  linear_combination b^2*(cosh_sq_sub_sinh_sq (b*x))

lemma affine_has (x a t : ℝ) : HasDerivAt (fun t : ℝ => x+t*a) a t := by
  simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).mul_const a)

lemma free_line_has {k : ℕ} (hk : 0<k) (x y a d t : ℝ) :
    HasDerivAt (fun s => freeEnergy k (x+s*a) (y+s*d)) (one' (x+t*a)*a+one' (y+t*d)*d) t := by
  simp_rw [freeEnergy_split hk]
  simpa only [Function.comp_apply] using (((one_has (x+t*a)).comp t (affine_has x a t)).const_add (log (4*(k:ℝ)))).fun_add
    ((one_has (y+t*d)).comp t (affine_has y d t))

/-- Hessian checked on any pair of vectors, at any real masses, including the mixed entry. -/
def mixed (k : ℕ) (x y a d c e : ℝ) :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => freeEnergy k (x+s*a+t*c) (y+s*d+t*e)) 0) 0

lemma slope_term (x a c t : ℝ) :
    HasDerivAt (fun s : ℝ => one' (x+s*a)*c) (one'' (x+t*a)*a*c) t := by
  have H : HasDerivAt (fun s : ℝ => one' (x+s*a)) (one'' (x+t*a)*a) t :=
    (one'_has _).comp t (affine_has x a t)
  exact H.mul_const c

theorem full_hessian {k : ℕ} (hk : 0<k) (x y a d c e : ℝ) :
    mixed k x y a d c e=one'' x*a*c+one'' y*d*e := by
  have h (s : ℝ) : deriv (fun t : ℝ => freeEnergy k (x+s*a+t*c) (y+s*d+t*e)) 0 =
      one' (x+s*a)*c+one' (y+s*d)*e := by
    simpa using (free_line_has hk (x+s*a) (y+s*d) c e 0).deriv
  unfold mixed
  simp_rw [h]
  simpa only [zero_mul,add_zero] using ((slope_term x a c 0).fun_add (slope_term y d e 0)).deriv

theorem hessian_origin {k : ℕ} (hk : 0<k) (a d c e : ℝ) :
    mixed k 0 0 a d c e=π^2/4*(a*c+d*e) := by
  rw [full_hessian hk]
  simp [one'',b]; ring

/-- The conventional supersymmetric, integrated mass Ward identity, made
an argument instead of a Lean axiom. c counts one per free real scalar. -/
def MassWard (k : ℕ) (c : ℝ) : Prop := c=64/π^2*mixed k 0 0 1 0 1 0

theorem bootstrap_charge {k : ℕ} (hk : 0<k) {c : ℝ} (hw : MassWard k c) : c=16 := by
  rw [MassWard,hessian_origin hk] at hw
  rw [hw]; field_simp [Real.pi_pos.ne']; ring

open AdS4CFT3.CFT AdS4CFT3.CFT.Stress AdS4CFT3.CFT.Current AdS4CFT3.CFT.Riesz
open TemperedDistribution Laplacian LineDeriv

lemma D_smul (i j : Fin 3) (a : ℂ) (t : 𝓢'(E3,ℂ)) : D i j (a • t)=a • D i j t := by
  unfold D
  simp only [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ),lineDerivOp_smul,←Finset.smul_sum]
  module

/-- Four-derivative structure in the conventional c_T definition:
c_T/(64·16π²)(DᵢₖDⱼₗ+DᵢₗDⱼₖ−DᵢⱼDₖₗ)|x|⁻². -/
def bootTensor (c : ℝ) (i j k l : Fin 3) : 𝓢'(E3,ℂ) :=
  ((c:ℂ)/(64*16*(π:ℂ)^2)) • (D i k (D j l base)+D i l (D j k base)-D i j (D k l base))

theorem boot_to_position (c : ℝ) (i j k l : Fin 3) :
    bootTensor c i j k l = (3*(c:ℂ)/(32*(π:ℂ)^2)) • stress i j k l := by
  have h (a d : Fin 3) : current a d=(1/4:ℂ) • D a d base := rfl
  simp only [bootTensor,stress,term,h,D_smul]
  module

/-- Finite rank-one result under precisely the stated Ward bridge, for
all k>0. Neither a classical N=1 saddle nor equality with it is claimed. -/
theorem rank_one_stress {k : ℕ} (hk : 0<k) {c : ℝ} (hw : MassWard k c) (i j l m : Fin 3) :
    c=16 ∧ bootTensor c i j l m = (3/(2*(π:ℂ)^2)) • stress i j l m := by
  have hc := bootstrap_charge hk hw
  refine ⟨hc,?_⟩
  rw [hc,boot_to_position]
  norm_num; module

end AdS4CFT3.RankOneMass
