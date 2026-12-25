import AdS4CFT3.HydroDensityRNOpticalTheorem

/-!
# Strict mixed stress/charge passivity from both RN horizon channels

At finite nonzero real ω and wave number, the symmetric absorptive form
divided by ω is a sum of two strictly positive squares. This is an
identity of the actual metric/electric boundary problem, not positivity
read off a hydrodynamic pole approximation or assumed from CFT unitarity.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical
open Sound Mixed

def vertex (m ν : ℝ) (v : Source) := m*v.1/8-ν*v.2

theorem cast_vertex (m ν : ℝ) (v : Source) :
    lin (m:ℂ) (ν:ℂ) (embed v)=((vertex m ν v:ℝ):ℂ) := by
  unfold lin embed vertex; dsimp only; push_cast; rfl

/-- Mixing fractions; the formula works with *either* order of roots.
Each is positive and their sum is one. -/
def fraction (m n : ℝ) := -n/(m-n)

theorem mixing_fractions {m n : ℝ} (opp : m*n<0) :
    0<fraction m n ∧ 0<fraction n m ∧ fraction m n+fraction n m=1 := by
  have f (x y : ℝ) (neg : x*y<0) : 0<fraction x y := by
    by_cases xp : 0<x
    · have yn : y<0 := lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg xp.le h)) neg)
      exact div_pos (neg_pos.mpr yn) (sub_pos.mpr (yn.trans xp))
    · have xn : x<0 := lt_of_le_of_ne (le_of_not_gt xp) (fun h => by rw [h,zero_mul] at neg; exact (lt_irrefl _ neg))
      have yp : 0<y := lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos xn.le h)) neg)
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr yp) (sub_neg.mpr (xn.trans yp))
  have dif : m-n≠0 := by
    intro h; have e := sub_eq_zero.mp h; rw [e] at opp
    exact (not_lt_of_ge (mul_self_nonneg n)) opp
  refine ⟨f _ _ opp,f _ _ (by rwa [mul_comm]),?_⟩
  unfold fraction; rw [show n-m= -(m-n) by ring,neg_div_neg_eq]
  field_simp [dif]; ring

def weight {a : ℝ} (ha : a<3) (p : E) (k m n ν ω : ℝ) :=
  fraction m n/ν^2*modalWeight ha p k m ω

def pairing {a : ℝ} (ha : a<3) (p : E) (ν : ℝ) (u v : Source) :=
  Mixed.response ha (ν:ℂ) p (embed u) (embed v)

theorem optical_matrix {a k m n ν ω : ℝ} (ap : 0<a) (ha : a<3) {p : E}
    (R : RealData a p k m ω) (C : RealData a (Double.other a p) k n ω)
    (unit : IsUnit (S ha p)) (other : IsUnit (S ha (Double.other a p)))
    (mn : m≠0) (nn : n≠0) (dif : m-n≠0) (vn : ν≠0) (u v : Source) :
    (pairing ha p ν u v).im = ω*(
      weight ha p k m n ν ω*vertex m ν u*vertex m ν v+
      weight ha (Double.other a p) k n m ν ω*vertex n ν u*vertex n ν v) := by
  have g : gap a p=((m-n:ℝ):ℂ) := by
    change mix a p.1-mix a (Double.other a p).1=_
    rw [R.mixing,C.mixing]; push_cast; rfl
  have gn : gap a p≠0 := g ▸ Complex.ofReal_ne_zero.mpr dif
  have cp : cplus a p=(m:ℂ) := R.mixing
  have cm : cminus a p=(n:ℂ) := C.mixing
  have exp : pairing ha p ν u v=
      ((n*vertex m ν u*vertex m ν v/(ν^2*(m-n)):ℝ):ℂ)*mode ha p -
      ((m*vertex n ν u*vertex n ν v/(ν^2*(m-n)):ℝ):ℂ)*mode ha (Double.other a p) := by
    rw [pairing,Mixed.exact_pair ap ha (Complex.ofReal_ne_zero.mpr vn) _ _ _ gn]
    unfold Mixed.spectralPair
    rw [cp,cm,g,cast_vertex,cast_vertex,cast_vertex,cast_vertex]; push_cast; ring
  rw [exp]
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,zero_mul,Complex.ofReal_re,add_zero,
    modal_slope ha R unit mn,modal_slope ha C other nn]
  unfold weight fraction
  rw [show n-m= -(m-n) by ring,neg_div_neg_eq]
  field_simp [dif,vn]; ring

theorem vertices_separate {m n ν : ℝ} (dif : m-n≠0) (vn : ν≠0) {v : Source}
    (x : vertex m ν v=0) (y : vertex n ν v=0) : v=0 := by
  unfold vertex at x y
  have a : (m-n)*v.1=0 := by linear_combination (norm:=ring) 8*x-8*y
  have vx := (mul_eq_zero.mp a).resolve_left dif
  rw [vx,mul_zero,zero_div,zero_sub,neg_eq_zero] at x
  exact Prod.ext vx ((mul_eq_zero.mp x).resolve_left vn)

/-- Full-rank positive form, including mixed sources tuned to cancel one
master. Such a source always retains the other one when k and ω are
nonzero. This statement is strictly stronger than passivity of the
electric channel alone. -/
theorem strict_passivity {a k m ν ω : ℝ} (ap : 0<a) (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p))
    (other : IsUnit (S ha (Double.other a p))) (kp : 0<k) (wn : ω≠0) (vn : ν≠0)
    (v : Source) (v0 : v≠0) : 0<(pairing ha p ν v v).im/ω := by
  let n := 3*(1+a)-m
  have all := @Optical.companion a k m ω ap p R
  have C : RealData a (Double.other a p) k n ω := all.1
  have prod := all.2
  change m*n= -(4*a*k) at prod
  have opp : m*n<0 := by rw [prod]; exact neg_lt_zero.mpr (by positivity)
  have mult := ne_of_lt opp
  have mn : m≠0 := left_ne_zero_of_mul mult
  have nn : n≠0 := right_ne_zero_of_mul mult
  have dif : m-n≠0 := fun x => by
    have e := sub_eq_zero.mp x
    rw [e] at opp
    exact (not_lt_of_ge (mul_self_nonneg n)) opp
  have fw := mixing_fractions opp
  have wp : 0<weight ha p k m n ν ω :=
    mul_pos (div_pos fw.1 (sq_pos_of_ne_zero vn)) (positive_weight ha R unit mn kp wn)
  have wm : 0<weight ha (Double.other a p) k n m ν ω :=
    mul_pos (div_pos fw.2.1 (sq_pos_of_ne_zero vn)) (positive_weight ha C other nn kp wn)
  rw [optical_matrix ap ha R C unit other mn nn dif vn v v,mul_div_cancel_left₀ _ wn]
  simp only [mul_assoc,←sq]
  by_cases x : vertex m ν v=0
  · have nz : vertex n ν v≠0 := fun y => v0 (vertices_separate dif vn x y)
    rw [x,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    exact mul_pos wm (sq_pos_of_ne_zero nz)
  · exact add_pos_of_pos_of_nonneg (mul_pos wp (sq_pos_of_ne_zero x))
      (mul_nonneg wm.le (sq_nonneg _))

/-- The determinant of the measured imaginary-part form is explicitly
positive, not merely the determinant of the full complex response. -/
theorem absorptive_determinant {a k m n ν ω : ℝ} (ap : 0<a) (ha : a<3) {p : E}
    (R : RealData a p k m ω) (C : RealData a (Double.other a p) k n ω)
    (unit : IsUnit (S ha p)) (other : IsUnit (S ha (Double.other a p)))
    (mn : m≠0) (nn : n≠0) (dif : m-n≠0) (vn : ν≠0) :
    (pairing ha p ν (1,0) (1,0)).im*(pairing ha p ν (0,1) (0,1)).im-
      (pairing ha p ν (1,0) (0,1)).im^2=
      ω^2*weight ha p k m n ν ω*weight ha (Double.other a p) k n m ν ω*
      (ν*(m-n)/8)^2 := by
  simp only [optical_matrix ap ha R C unit other mn nn dif vn,vertex]
  ring

/-- A physical unscaled real momentum/frequency chart, not restricted
to the central or a propagating ray. The branch regularity comes from
the existing analytic Volterra resolvents. -/
def axis {a : ℝ} (ap : 0<a) (ha : a<3) (x : Source) : E :=
  Charge.Iso.pp ap ha ((x.1:ℂ)^2,lap x.2)

theorem physical_chart {a : ℝ} (ap : 0<a) (ha : a<3) :
    ∀ᶠ x : Source in 𝓝 0,
      IsUnit (S ha (axis ap ha x)) ∧ IsUnit (S ha (Double.other a (axis ap ha x))) ∧
      RealData a (axis ap ha x) (x.1^2) (mix a (axis ap ha x).1).re x.2 := by
  let f : Source → E := fun x => ((x.1:ℂ)^2,lap x.2)
  have cont : Continuous f := by unfold f lap; fun_prop
  have f0 : f 0=0 := by apply Prod.ext <;> simp [f,lap]
  have T : Tendsto f (𝓝 0) (𝓝 0) := f0 ▸ cont.tendsto 0
  have raw : Tendsto (Charge.Iso.pp ap ha) (𝓝 0) (𝓝 0) := by
    simpa only [Charge.Iso.p0] using (Charge.Iso.ppA ap ha).continuousAt.tendsto
  have both := (raw.comp T).eventually (Double.both ap ha)
  have realparams := T.eventually (Charge.Iso.realparams ap ha)
  filter_upwards [both,realparams] with x us params
  have k : K a (axis ap ha x).1=((x.1^2:ℝ):ℂ) := by
    rw [←Double.sameK a (axis ap ha x)]
    exact params.1.trans (Complex.ofReal_pow x.1 2).symm
  exact ⟨us.1,us.2,⟨k,real_mixing ap k (sq_nonneg x.1),rfl⟩⟩

end AdS4CFT3.Planar.Hydro.Spectral.Optical
