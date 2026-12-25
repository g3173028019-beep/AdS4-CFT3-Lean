import AdS4CFT3.HydroSpectralGlobalRNBoundary
import AdS4CFT3.HydroDensityKuboMean

/-!
# Positive full real-frequency spectrum of the global RN source matrix

The mixed dissipative form is a sum of independent strictly positive
horizon intensities, with the normalized roots of the charged spectral
cover as mixing fractions. This applies at every nonzero real q and ω.
A pair of ordinary KMS densities can be constructed algebraically from
this response. This is a consistency construction, not a construction
of the interacting boundary Hilbert space or its equilibrium state.
-/
noncomputable section
set_option maxHeartbeats 570000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed
open Optical (vertex fraction)

def strength {a : ℝ} (ha : a<3) (k m n ν ω : ℝ) :=
  fraction m n/ν^2*(k*(ω^2+(Optical.B k m)^2)/Complex.normSq (robin ha k m (realAxis ω)))

def gram {a : ℝ} (ha : a<3) (k m n ν ω : ℝ) (u v : Source) :=
  strength ha k m n ν ω*vertex m ν u*vertex m ν v+
  strength ha k n m ν ω*vertex n ν u*vertex n ν v

theorem global_matrix_optical {a k m n ν ω : ℝ} (ha : a<3) (mn : m≠0)
    (nn : n≠0) (vn : ν≠0) (dif : m-n≠0) (u v : Source) :
    (row ha k m n ν (realAxis ω) u v).im=ω*gram ha k m n ν ω u v := by
  simp only [row,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,zero_mul,Complex.ofReal_re,add_zero,
    global_optical ha k m ω mn,global_optical ha k n ω nn]
  unfold gram strength fraction
  rw [show n-m= -(m-n) by ring,neg_div_neg_eq]
  field_simp [dif,vn]; ring

theorem strength_pos {a k m n ν ω : ℝ} (ha : a<3) (kp : 0<k) (opp : m*n<0)
    (vn : ν≠0) (wn : ω≠0) : 0<strength ha k m n ν ω := by
  have d := (global_polar_regular ha kp (left_ne_zero_of_mul opp.ne) wn).1
  exact mul_pos (div_pos (Optical.mixing_fractions opp).1 (sq_pos_of_ne_zero vn))
    (div_pos (mul_pos kp (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero wn) (sq_nonneg _)))
      (Complex.normSq_pos.mpr d))

theorem gram_strict {a k m n ν ω : ℝ} (ha : a<3) (kp : 0<k) (opp : m*n<0)
    (vn : ν≠0) (wn : ω≠0) (v : Source) (nz : v≠0) : 0<gram ha k m n ν ω v v := by
  have P := strength_pos ha kp opp vn wn
  have Q := strength_pos ha kp (show n*m<0 by rwa [mul_comm]) vn wn
  have dif : m-n≠0 := by
    intro e; have ex := sub_eq_zero.mp e; rw [ex] at opp; exact (not_lt_of_ge (mul_self_nonneg n)) opp
  unfold gram; simp only [mul_assoc,←sq]
  by_cases x : vertex m ν v=0
  · have y : vertex n ν v≠0 := fun z=>nz (Optical.vertices_separate dif vn x z)
    rw [x,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    exact mul_pos Q (sq_pos_of_ne_zero y)
  · exact add_pos_of_pos_of_nonneg (mul_pos P (sq_pos_of_ne_zero x)) (mul_nonneg Q.le (sq_nonneg _))

def slopes {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :=
  gram ha (q^2) (rightRoot a (q^2)) (leftRoot a (q^2)) ν ω u v

theorem roots_opposite {a k : ℝ} (ap : 0<a) (kp : 0<k) :
    rightRoot a k*leftRoot a k<0 := by
  rw [(root_pair ap kp.le).2.1]
  exact neg_lt_zero.mpr (by positivity)

theorem boundary_optical {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) (ω : ℝ) :
    (boundary ha ν u v q ω).im=ω*slopes ha ν u v q ω := by
  have opp := roots_opposite ap (sq_pos_of_ne_zero qn)
  exact global_matrix_optical ha (left_ne_zero_of_mul opp.ne) (right_ne_zero_of_mul opp.ne)
    vn (root_pair ap (sq_nonneg q)).2.2.ne' u v

theorem every_frequency_passive {a ν q ω : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (qn : q≠0) (wn : ω≠0) (v : Source) (nz : v≠0) :
    0<(boundary ha ν v v q ω).im/ω := by
  rw [boundary_optical ap ha vn qn,mul_div_cancel_left₀ _ wn]
  exact gram_strict ha (sq_pos_of_ne_zero qn) (roots_opposite ap (sq_pos_of_ne_zero qn)) vn wn v nz

theorem output_reciprocity {a : ℝ} (ha : a<3) (ν q ω : ℝ) (u v : Source) :
    boundary ha ν u v q ω=boundary ha ν v u q ω := by
  unfold boundary row; ring

/-- Real-frequency response noise obtained by imposing detailed balance
on the dissipative spectral form. At ω=0 the expression fixes the
regular representative, not an additional thermodynamic atom. -/
def noise {a : ℝ} (ha : a<3) (ν β : ℝ) (u v : Source) (q ω : ℝ) :=
  (2/β)*slopes ha ν u v q ω/Kubo.kernel β ω

def reverseNoise {a : ℝ} (ha : a<3) (ν β : ℝ) (u v : Source) (q ω : ℝ) :=
  Real.exp (-β*ω)*noise ha ν β u v q ω

theorem full_frequency_pair {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (hb : 0<β) (qn : q≠0) (u v : Source) (ω : ℝ) :
    Gibbs.PairAt β ω (noise ha ν β u v q ω) (reverseNoise ha ν β u v q ω)
      (boundary ha ν u v q ω).im := by
  refine ⟨rfl,?_⟩
  rw [boundary_optical ap ha vn qn]; unfold reverseNoise noise
  by_cases wn : ω=0
  · simp [wn]
  · rw [Kubo.kernel,ite_eq_right wn]
    have ex := Gibbs.thermal_ne hb.ne' wn
    have eq : (1-Real.exp (-β*ω))*((2/β)*slopes ha ν u v q ω/
        ((1-Real.exp (-β*ω))/(β*ω)))=2*(ω*slopes ha ν u v q ω) := by
      rw [div_div_eq_mul_div,←mul_div_assoc]
      apply (div_eq_iff ex).mpr
      field_simp [hb.ne']
    linarith only [eq]

theorem noise_strict {a ν β q ω : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (hb : 0<β) (qn : q≠0) (wn : ω≠0) (v : Source) (nz : v≠0) :
    0<noise ha ν β v v q ω ∧ 0<reverseNoise ha ν β v v q ω := by
  have s := gram_strict ha (sq_pos_of_ne_zero qn) (roots_opposite ap (sq_pos_of_ne_zero qn)) vn wn v nz
  have p : 0<noise ha ν β v v q ω :=
    div_pos (mul_pos (div_pos (by norm_num) hb) s) (Kubo.kernel_positive hb ω)
  exact ⟨p,mul_pos (Real.exp_pos _) p⟩

/-- There is only one possible ordinary KMS density at every nonzero
frequency for the computed retarded spectrum. Extra zero-frequency atoms
are outside this conclusion. -/
theorem noise_unique {a ν β q ω x y : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (hb : 0<β) (qn : q≠0) (wn : ω≠0) (u v : Source)
    (P : Gibbs.PairAt β ω x y (boundary ha ν u v q ω).im) :
    x=noise ha ν β u v q ω ∧ y=reverseNoise ha ν β u v q ω := by
  have C := full_frequency_pair ap ha vn hb qn u v ω
  have eq : x=noise ha ν β u v q ω :=
    (P.unsymmetrized hb.ne' wn).trans (C.unsymmetrized hb.ne' wn).symm
  exact ⟨eq,by rw [P.kms,eq]; rfl⟩

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
