import AdS4CFT3.HydroSpectralGlobalRNAsymptotic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Physical ultraviolet coefficient and divergent bare Wightman weight

For fixed spatial wave number, the two radial sheets have the same
leading response. Their separate normalization factors cancel in the
physical basis, leaving a diagonal stress/electric matrix: k for electric
sources and a k²/(16ν²) for metric sources. The result is a theorem about
the global RN response, not the oscillator comparison model.
-/
noncomputable section
set_option maxHeartbeats 550000
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed
open Optical (vertex)

def uvMatrix (a k ν : ℝ) (u v : Source) : ℝ :=
  k*(u.2*v.2+a*k/(16*ν^2)*u.1*v.1)

theorem vertices_uv {a k m n ν : ℝ} (vn : ν≠0) (dif : m-n≠0)
    (pr : m*n= -(4*a*k)) (u v : Source) :
    (n*vertex m ν u*vertex m ν v/(ν^2*(m-n)))*(-k)-
    (m*vertex n ν u*vertex n ν v/(ν^2*(m-n)))*(-k)=uvMatrix a k ν u v := by
  unfold vertex uvMatrix
  field_simp [vn,dif]
  linear_combination (norm:=ring) -(16*k*(m-n)*u.1*v.1)*pr

/-- The full complex high-frequency coefficient holds along *any* path in
the closed half-plane with |s|→∞, for arbitrary real source pairs. -/
theorem complex_uv {ι : Type*} {l : Filter ι} {a ν k : ℝ} (ap : 0<a) (ha : a<3)
    (kp : 0≤k) (vn : ν≠0) (u v : Source) {s : ι → ℂ} (hs : ∀ i, 0≤(s i).re)
    (large : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>s i*row ha k (rightRoot a k) (leftRoot a k) ν (hs i) u v)
      l (𝓝 ((uvMatrix a k ν u v:ℝ):ℂ)) := by
  let m:=rightRoot a k; let n:=leftRoot a k
  obtain ⟨_,pr,d⟩ := root_pair ap kp
  let x:=n*vertex m ν u*vertex m ν v/(ν^2*(m-n))
  let y:=m*vertex n ν u*vertex n ν v/(ν^2*(m-n))
  have t := ((large_master ha hs large k m).const_mul (x:ℂ)).sub
    ((large_master ha hs large k n).const_mul (y:ℂ))
  have eq : (x:ℂ)*(-(k:ℂ))-(y:ℂ)*(-(k:ℂ))=((uvMatrix a k ν u v:ℝ):ℂ) := by
    exact_mod_cast (vertices_uv vn d.ne' pr u v)
  rw [eq] at t
  apply t.congr
  intro i
  change (x:ℂ)*(s i*master ha k m (hs i))-(y:ℂ)*(s i*master ha k n (hs i))=
    s i*((x:ℂ)*master ha k m (hs i)-(y:ℂ)*master ha k n (hs i))
  ring

theorem real_uv {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {l : Filter ℝ} (large : Tendsto (fun ω:ℝ => |ω|) l atTop) :
    Tendsto (fun ω => ω*(boundary ha ν u v q ω).im) l (𝓝 (uvMatrix a (q^2) ν u v)) := by
  have abs : Tendsto (fun ω:ℝ=>‖lap ω‖) l atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using large
  have uv := complex_uv ap ha (sq_nonneg q) vn u v realAxis abs
  have t := Complex.continuous_re.continuousAt.tendsto.comp uv
  rw [Complex.ofReal_re] at t
  apply t.congr
  intro ω; change ((lap ω)*(boundary ha ν u v q ω)).re=_
  rw [Complex.mul_re,lap_re,lap_im]; ring

theorem uv_positive {a k ν : ℝ} (ap : 0<a) (kp : 0<k) (vn : ν≠0)
    (v : Source) (nz : v≠0) : 0<uvMatrix a k ν v v := by
  have e : 0<a*k/(16*ν^2) := div_pos (mul_pos ap kp) (mul_pos (by norm_num) (sq_pos_of_ne_zero vn))
  unfold uvMatrix; apply mul_pos kp
  rw [mul_assoc,←sq,←sq]
  by_cases q : v.2=0
  · have n : v.1≠0 := fun z=>nz (Prod.ext z q)
    simp only [q,zero_pow (by decide : 2≠0),zero_add]
    exact mul_pos e (sq_pos_of_ne_zero n)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero q) (mul_nonneg e.le (sq_nonneg _))

/-- The imaginary part divided by frequency falls as ω⁻² at both ends.
No assertion about integrability at finite frequencies or UV-boundary
dispersion contacts is hidden inside this statement. -/
theorem divided_uv {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {l : Filter ℝ} (large : Tendsto (fun ω:ℝ => |ω|) l atTop) :
    Tendsto (fun ω=>ω^2*((boundary ha ν u v q ω).im/ω)) l (𝓝 (uvMatrix a (q^2) ν u v)) := by
  apply (real_uv ap ha vn u v large).congr'
  filter_upwards [large.eventually_gt_atTop 0] with ω p
  field_simp [abs_pos.mp p]

/-- Exact leading Wightman tail for an actual global mixed channel.
At positive frequency the Bose asymmetry tends to one, not to βω. -/
theorem thermal_uv {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (qn : q≠0) (u v : Source) :
    Tendsto (fun ω => ω*noise ha ν β u v q ω) atTop (𝓝 (2*uvMatrix a (q^2) ν u v)) := by
  have uv := real_uv (q:=q) ap ha vn u v tendsto_abs_atTop_atTop
  have et := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have th := (tendsto_const_nhds (x:=(1:ℝ))).sub et
  rw [sub_zero] at th
  have T := (uv.const_mul 2).div th one_ne_zero
  rw [div_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ω h
  rw [(full_frequency_pair ap ha vn hb qn u v ω).unsymmetrized hb.ne' h.ne']
  change 2*(ω*(boundary ha ν u v q ω).im)/(1-Real.exp (-β*ω))=
    ω*(2*(boundary ha ν u v q ω).im/(1-Real.exp (-β*ω)))
  ring

/-- For every nonzero physical source the unweighted thermal density is
not Lebesgue integrable on *any* positive ultraviolet tail. This follows
from its computed asymptotic coefficient, including the pure metric
probe which has no central diffusive peak in the low-frequency limit. -/
theorem no_global_bare_sum {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (qn : q≠0) (v : Source) (nz : v≠0) (R : ℝ) :
    ¬IntegrableOn (noise ha ν β v v q) (Ioi R) := by
  let A:=uvMatrix a (q^2) ν v v
  have p : 0<A := uv_positive ap (sq_pos_of_ne_zero qn) vn v nz
  have T := thermal_uv ap ha vn hb qn v v
  have ev : ∀ᶠ ω : ℝ in atTop, A<ω*noise ha ν β v v q ω := T.eventually_const_lt (by change A<2*A; linarith)
  obtain ⟨r,hr⟩ := eventually_atTop.mp ev
  let b := max 1 (max r R)
  have one : 1≤b := le_max_left _ _
  have rle : r≤b := (le_max_left _ _).trans (le_max_right _ _)
  have rr : R≤b := (le_max_right _ _).trans (le_max_right _ _)
  intro integ
  have dom := (integ.mono_set (Ioi_subset_Ioi rr)).const_mul A⁻¹
  apply not_integrableOn_Ioi_inv (a:=b)
  apply dom.mono' measurable_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=b))] with x hx
  have xx : b<x := hx
  have X : 0<x := by linarith
  have ex := hr x (rle.trans xx.le)
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos X,←div_eq_inv_mul]
  apply (le_div_iff₀ p).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ X).mpr (by linarith only [ex])

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
