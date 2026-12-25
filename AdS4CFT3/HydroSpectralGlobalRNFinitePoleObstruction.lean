import AdS4CFT3.HydroSpectralGlobalRNLoewner
import AdS4CFT3.HydroSpectralGlobalRNStieltjesMoments

/-!
# No finite collection of simple Euclidean atoms is the exact RN spectrum

The full divided-difference matrix, including coincident arguments, is
fixed directly by the Euclidean boundary response. Every finite atomic
model factors this observable through its list of masses, independently
of the signs of the residues. Strict positivity of the continuum Gram
form at one more frequency gives the contradiction. This statement
concerns exact agreement as a function, not numerical approximation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def dividedProbe (F : ℝ → ℝ) (t w : ℝ) :=
  if t=w then -(deriv F t) else (F t-F w)/(w-t)

theorem coincident_kernel {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (u v : Source) :
    -(deriv (fun t:ℝ=>euclidean ha ν u v q (Real.sqrt t)) (x^2))=gramKernel ha ν u v q x x := by
  have d:=all_derivatives ap ha qn vn (sq_pos_of_pos xp) u v 1
  rw [iteratedDeriv_one] at d
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one,neg_one_mul] at d
  rw [d,neg_neg]
  unfold stieltjesMoment gramKernel
  congr 1; apply integral_congr_ae; apply ae_of_all; intro ω
  unfold momentWeight lorentzVertex; dsimp only; rw [add_comm (x^2) (ω^2)]; ring

theorem euclidean_divided_probe {a ν q x y : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (yp : 0<y) (u v : Source) :
    dividedProbe (fun t:ℝ=>euclidean ha ν u v q (Real.sqrt t)) (x^2) (y^2)=gramKernel ha ν u v q x y := by
  by_cases h:x=y
  · subst y; rw [dividedProbe,ite_eq_left rfl,coincident_kernel ap ha qn vn xp]
  · have n : x^2≠y^2 := fun e=>h ((sq_eq_sq₀ xp.le yp.le).mp e)
    rw [dividedProbe,ite_eq_right n,Real.sqrt_sq xp.le,Real.sqrt_sq yp.le,divided_difference ap ha qn vn xp yp]
    field_simp [sub_ne_zero.mpr n.symm]

def atomicResponse {ι : Type*} [Fintype ι] (c : ℝ) (w p : ι → ℝ) (t : ℝ) :=
  c+∑i,w i/(t+p i)

theorem atomic_derivative {ι : Type*} [Fintype ι] (c : ℝ) (w p : ι → ℝ)
    (pp : ∀i,0≤p i) {t : ℝ} (tp : 0<t) :
    HasDerivAt (atomicResponse c w p) (∑i,-w i/(t+p i)^2) t := by
  classical
  have d (i:ι) : HasDerivAt (fun y:ℝ=>w i/(y+p i)) (-w i/(t+p i)^2) t := by
    apply ((((hasDerivAt_id' t).add_const (p i)).inv (add_pos_of_pos_of_nonneg tp (pp i)).ne').const_mul (w i)).congr_deriv
    ring
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>d i)).const_add c

theorem atomic_probe {ι : Type*} [Fintype ι] (c : ℝ) (w p : ι → ℝ) (pp : ∀i,0≤p i)
    {t s : ℝ} (tp : 0<t) (sp : 0<s) :
    dividedProbe (atomicResponse c w p) t s=∑i,w i/((t+p i)*(s+p i)) := by
  classical
  by_cases e:t=s
  · subst s; rw [dividedProbe,ite_eq_left rfl,(atomic_derivative c w p pp tp).deriv,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  · rw [dividedProbe,ite_eq_right e]; unfold atomicResponse
    rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    have n:=sub_ne_zero.mpr (Ne.symm e)
    have N:=(add_pos_of_pos_of_nonneg tp (pp i)).ne'
    have M:=(add_pos_of_pos_of_nonneg sp (pp i)).ne'
    field_simp [n,N,M]; ring

theorem probe_eq_of_positive {F G : ℝ → ℝ} (agree : ∀t,0<t→F t=G t) {t w : ℝ}
    (tp : 0<t) (wp : 0<w) : dividedProbe F t w=dividedProbe G t w := by
  by_cases e:t=w
  · rw [dividedProbe,dividedProbe,ite_eq_left e,ite_eq_left e]
    have ev : F =ᶠ[𝓝 t] G := (eventually_gt_nhds tp).mono agree
    exact congrArg Neg.neg ev.deriv_eq
  · rw [dividedProbe,dividedProbe,ite_eq_right e,ite_eq_right e,agree t tp,agree w wp]

/-- Even allowing negative residues and an arbitrary constant contact
term, no finite positive-mass Stieltjes model agrees with this specific
nonzero physical source at all positive Euclidean frequencies. -/
theorem not_finitely_atomic {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (v : Source) (nz : v≠0) (N : ℕ) (c : ℝ) (w p : Fin N → ℝ) (pp : ∀i,0≤p i) :
    ¬∀t:ℝ,0<t → euclidean ha ν v v q (Real.sqrt t)=atomicResponse c w p t := by
  classical
  intro agree
  let x:=fun i:Fin (N+1)=>(i.val:ℝ)+1
  have xp:∀i,0<x i := by intro i; unfold x; positivity
  have xi : Function.Injective x := by
    intro i j h; apply Fin.ext; change ((i.val:ℕ):ℝ)+1=(j.val:ℝ)+1 at h
    exact_mod_cast add_right_cancel h
  let A:Matrix (Fin (N+1)) (Fin N) ℝ:=fun i h=>w h/(x i^2+p h)
  let B:Matrix (Fin N) (Fin (N+1)) ℝ:=fun h j=>1/(x j^2+p h)
  apply no_lower_rank ap ha qn vn xp xi v nz (by simp) A B
  ext i j
  change gramKernel ha ν v v q (x i) (x j)=∑h,w h/(x i^2+p h)*(1/(x j^2+p h))
  rw [←euclidean_divided_probe ap ha qn vn (xp i) (xp j)]
  rw [probe_eq_of_positive agree (sq_pos_of_pos (xp i)) (sq_pos_of_pos (xp j)),
    atomic_probe c w p pp (sq_pos_of_pos (xp i)) (sq_pos_of_pos (xp j))]
  apply Finset.sum_congr rfl; intro h _; rw [div_mul_div_comm,mul_one]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
