import AdS4CFT3.HydroDensityRNPassivity
import AdS4CFT3.HydroDensityKuboMean

/-!
# Zero-frequency detector noise at fixed nonzero spatial wave number

At q≠0 the apparently singular Bose factor has a continuous limit. Its
actual radial value is a positive bilinear Gram form in the two physical
source vertices. This is a fixed-q experiment, *not* the order of limits
used to define the equilibrium static susceptibility.
-/
noncomputable section
set_option maxHeartbeats 620000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical
open Sound Mixed

/-- Vary frequency with the radial momentum coordinate t held fixed. -/
def axisAt (t : ℂ) (ω : ℝ) : E := (t,lap ω)

theorem axisAt_continuous (t : ℂ) : Continuous (axisAt t) := by unfold axisAt lap; fun_prop

theorem ev_continuous_freq {a : ℝ} (ha : a<3) {t : ℂ} {ω : ℝ}
    (U : IsUnit (S ha (axisAt t ω))) :
    ContinuousAt (fun z => ev ha (axisAt t z)) ω := by
  have P := (axisAt_continuous t).continuousAt (x:=ω)
  have srcC := (Double.sourceA ha U).continuousAt.comp P
  have normalC := (Double.normalA ha U).continuousAt.comp P
  have rC : ContinuousAt (fun z : ℝ => (lap z)^2+K a t/2) ω := by unfold lap; fun_prop
  exact (rC.mul srcC).sub ((continuousAt_const (y:=K a t^2/(2*mix a t))).mul normalC)

theorem weight_continuous_freq {a k m n ν ω : ℝ} (ha : a<3) {t : ℂ}
    (U : IsUnit (S ha (axisAt t ω))) (en : ev ha (axisAt t ω)≠0) :
    ContinuousAt (fun z => weight ha (axisAt t z) k m n ν z) ω := by
  have J := ev_continuous_freq ha U
  have den := Complex.continuous_normSq.continuousAt.comp J
  have top : ContinuousAt (fun z : ℝ => k*(z^2+(B k m)^2)) ω := by fun_prop
  exact continuousAt_const.mul (top.div den (Complex.normSq_pos.mpr en).ne')

def dcForm {a : ℝ} (ha : a<3) (t : ℂ) (k m n ν : ℝ) (u v : Source) :=
  weight ha (axisAt t 0) k m n ν 0*vertex m ν u*vertex m ν v+
    weight ha (Double.other a (axisAt t 0)) k n m ν 0*vertex n ν u*vertex n ν v

/-- A nonzero momentum excludes B=0 on both physical sheets, so the DC
weight is strictly positive even though the absorption itself is zero.
Neither denominator can be replaced by its q=0 value. -/
theorem dc_weight {a k m n ν : ℝ} (ha : a<3) {p : E} (kp : 0<k) (opp : m*n<0)
    (vn : ν≠0) (en : ev ha p≠0) : 0<weight ha p k m n ν 0 := by
  have mn : m≠0 := left_ne_zero_of_mul opp.ne
  have b : B k m≠0 := div_ne_zero (pow_ne_zero 2 kp.ne') (mul_ne_zero (by norm_num) mn)
  have amp : 0<modalWeight ha p k m 0 := by
    unfold modalWeight; simp only [zero_pow (by decide : 2≠0),zero_add]
    exact div_pos (mul_pos kp (sq_pos_of_ne_zero b)) (Complex.normSq_pos.mpr en)
  exact mul_pos (div_pos (mixing_fractions opp).1 (sq_pos_of_ne_zero vn)) amp

theorem dc_strict {a k m n ν : ℝ} (ha : a<3) {t : ℂ} (kp : 0<k) (opp : m*n<0)
    (vn : ν≠0) (en : ev ha (axisAt t 0)≠0) (eo : ev ha (Double.other a (axisAt t 0))≠0)
    {v : Source} (v0 : v≠0) : 0<dcForm ha t k m n ν v v := by
  have opp' : n*m<0 := by rwa [mul_comm]
  have d : m-n≠0 := by
    intro z; have e := sub_eq_zero.mp z; rw [e] at opp; exact (not_lt_of_ge (mul_self_nonneg n)) opp
  have P := dc_weight ha kp opp vn en
  have Q := dc_weight ha kp opp' vn eo
  unfold dcForm; simp only [mul_assoc,←sq]
  by_cases x : vertex m ν v=0
  · have nz : vertex n ν v≠0 := fun y => v0 (vertices_separate d vn x y)
    simp only [x,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    exact mul_pos Q (sq_pos_of_ne_zero nz)
  · exact add_pos_of_pos_of_nonneg (mul_pos P (sq_pos_of_ne_zero x)) (mul_nonneg Q.le (sq_nonneg _))

/-- The measured (Im χ)/ω at fixed momentum has *this* finite value at
the missing frequency. All small complex neighbourhoods used below
concern inverse operators, never a numerical root check. -/
theorem dc_slope {a k m n ν : ℝ} (ap : 0<a) (ha : a<3) {t : ℂ}
    (R : RealData a (axisAt t 0) k m 0) (C : RealData a (Double.other a (axisAt t 0)) k n 0)
    (U : IsUnit (S ha (axisAt t 0))) (O : IsUnit (S ha (Double.other a (axisAt t 0))))
    (en : ev ha (axisAt t 0)≠0) (eo : ev ha (Double.other a (axisAt t 0))≠0)
    (opp : m*n<0) (vn : ν≠0) (u v : Source) :
    Tendsto (fun ω => (pairing ha (axisAt t ω) ν u v).im/ω) realPunct
      (𝓝 (dcForm ha t k m n ν u v)) := by
  let t' := -c0 a-t
  have other_eq (ω : ℝ) : Double.other a (axisAt t ω)=axisAt t' ω := rfl
  have uu := (axisAt_continuous t).continuousAt.tendsto.eventually (Double.local_unit ha U)
  have oo := (axisAt_continuous t').continuousAt.tendsto.eventually (Double.local_unit ha O)
  have F := ((weight_continuous_freq (k:=k) (m:=m) (n:=n) (ν:=ν) ha U en).mul_const
    (vertex m ν u)).mul_const (vertex m ν v)
  have G := ((weight_continuous_freq (k:=k) (m:=n) (n:=m) (ν:=ν) (t:=t') ha O eo).mul_const
    (vertex n ν u)).mul_const (vertex n ν v)
  have L := (F.add G).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
  have d : m-n≠0 := by
    intro z; have e := sub_eq_zero.mp z; rw [e] at opp; exact (not_lt_of_ge (mul_self_nonneg n)) opp
  apply L.congr'
  filter_upwards [uu.filter_mono nhdsWithin_le_nhds,oo.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with ω ua oa w
  have Rω : RealData a (axisAt t ω) k m ω := ⟨R.momentum,R.mixing,rfl⟩
  have Cω : RealData a (Double.other a (axisAt t ω)) k n ω := ⟨C.momentum,C.mixing,rfl⟩
  rw [optical_matrix ap ha Rω Cω ua oa (left_ne_zero_of_mul opp.ne) (right_ne_zero_of_mul opp.ne)
    d vn u v,mul_div_cancel_left₀ _ (show ω≠0 from w)]
  rfl

/-- Universal finite-temperature conversion at a removable zero of the
Bose kernel. This controls the *limit*, not the arbitrarily assigned
value of an ordinary density at a single point or a separate atom. -/
theorem thermal_dc {β L : ℝ} (hb : 0<β) {F G r : ℝ → ℝ}
    (P : ∀ᶠ ω in realPunct, Gibbs.PairAt β ω (F ω) (G ω) (r ω))
    (T : Tendsto (fun ω => r ω/ω) realPunct (𝓝 L)) :
    Tendsto F realPunct (𝓝 ((2/β)*L)) ∧ Tendsto G realPunct (𝓝 ((2/β)*L)) := by
  have ec := (Kubo.kernel_continuous hb).continuousAt (x:=0)|>.tendsto
  rw [Kubo.kernel_zero] at ec
  have u := (T.const_mul (2/β)).div (ec.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))) one_ne_zero
  rw [div_one] at u
  have f : Tendsto F realPunct (𝓝 ((2/β)*L)) := by
    apply u.congr'
    filter_upwards [P,self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with x p xn
    apply (div_eq_iff (Kubo.kernel_positive hb x).ne').mpr
    exact (Kubo.kernel_pair hb (show x≠0 from xn) p).symm.trans (mul_comm _ _)
  have expT : Tendsto (fun ω:ℝ => Real.exp (-β*ω)) realPunct (𝓝 1) := by
    have H : Continuous (fun ω:ℝ => Real.exp (-β*ω)) := by fun_prop
    simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
  refine ⟨f,?_⟩
  have t := expT.mul f
  rw [one_mul] at t
  exact t.congr' (P.mono fun _ p => p.kms.symm)

end AdS4CFT3.Planar.Hydro.Spectral.Optical
