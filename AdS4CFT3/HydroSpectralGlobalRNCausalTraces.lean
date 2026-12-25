import AdS4CFT3.HydroSpectralGlobalRNAnalytic
import AdS4CFT3.HydroSpectralGlobalRNReflection
import AdS4CFT3.HydroSpectralGlobalRNUVResponse

/-!
# Joining the causal complex-frequency observable to its physical UV data

The raw and reduced ratios need not agree at the algebraically special
point using totalized field division. They do agree on the entire
real-frequency axis and uniformly outside a finite complex disk.
Consequently the physically relevant analytic continuation inherits the
full source normalization, reflection symmetry and ultraviolet bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem causal_axis {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (u v : Source) (ω : ℝ) :
    physical ha ν u v q (lap ω)=boundary ha ν u v q ω := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k
  have kp : 0<k := sq_pos_of_ne_zero qn
  have opp:=roots_opposite ap kp
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  have M (r:ℝ) (sh:Sheet a k r) (mn:r≠0) : dressed ha k r (lap ω)=master ha k r (realAxis ω) := by
    unfold dressed; rw [dite_eq_left (realAxis ω)]
    apply (reduced_agreement ha sh kp.ne' mn (realAxis ω) _).symm
    have b : Optical.B k r≠0 := div_ne_zero (pow_ne_zero 2 kp.ne') (mul_ne_zero (by norm_num) mn)
    intro z; have e:=congrArg Complex.re z; simp only [Complex.add_re,lap_re,zero_add,Complex.ofReal_re,Complex.zero_re] at e
    exact b e
  unfold physical causal boundary row
  rw [M m x (left_ne_zero_of_mul opp.ne),M n y (right_ne_zero_of_mul opp.ne)]

theorem causal_static_real {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (u v : Source) :
    physical ha ν u v q 0=((boundary ha ν u v q 0).re:ℂ) := by
  have t:=causal_axis (ν:=ν) ap ha qn u v 0
  have e:=(real_even_imag_odd ha ν u v q 0).2
  rw [neg_zero] at e; simp only [lap,Complex.ofReal_zero,mul_zero] at t
  rw [t]; apply Complex.ext
  · exact rfl
  · simp only [Complex.ofReal_im]; linarith

theorem causal_uv {ι : Type*} {l : Filter ι} {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) {s : ι → ℂ} (hs : ∀i,0≤(s i).re) (large : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>s i*physical ha ν u v q (s i)) l (𝓝 (uvMatrix a (q^2) ν u v:ℂ)) := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k
  have kp : 0<k := sq_pos_of_ne_zero qn
  have opp:=roots_opposite ap kp
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  have eq (r:ℝ) (sh:Sheet a k r) (rn:r≠0) : ∀ᶠ i in l, dressed ha k r (s i)=master ha k r (hs i) := by
    filter_upwards [large.eventually_gt_atTop ‖(Optical.B k r:ℂ)‖] with i h
    unfold dressed; rw [dite_eq_left (hs i)]
    apply (reduced_agreement ha sh kp.ne' rn (hs i) _).symm
    intro z
    have e:=add_eq_zero_iff_eq_neg.mp z
    rw [e,norm_neg] at h; exact lt_irrefl _ h
  apply (complex_uv ap ha kp.le vn u v hs large).congr'
  filter_upwards [eq m x (left_ne_zero_of_mul opp.ne),eq n y (right_ne_zero_of_mul opp.ne)] with i A B
  unfold physical causal row; rw [A,B]

theorem causal_decay {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (u v : Source) :
    ∃ C≥0, ∃ R:ℝ, ∀s∈half, R≤‖s‖ → ‖physical ha ν u v q s‖≤C/‖s‖ := by
  let L:=comap (fun z:half=>‖(z:ℂ)‖) atTop
  have V:=causal_uv (l:=L) ap ha qn vn u v (s:=fun z:half=>(z:ℂ)) (fun z=>z.property) tendsto_comap
  let C:=‖(uvMatrix a (q^2) ν u v:ℂ)‖+1
  have p : 0≤C := by unfold C; positivity
  have ev : ∀ᶠ z:half in L, ‖(z:ℂ)*physical ha ν u v q z‖≤C :=
    (V.norm.eventually_lt_const (by unfold C; linarith)).mono fun _ h=>h.le
  obtain ⟨R,U⟩:=eventually_atTop.mp (eventually_comap.mp ev)
  refine ⟨C,p,max 1 R,?_⟩
  intro s h b
  have out:=U ‖s‖ ((le_max_right 1 R).trans b) ⟨s,h⟩ rfl
  rw [norm_mul] at out
  have one:1≤‖s‖ := (le_max_left 1 R).trans b
  apply (le_div_iff₀ (by linarith : 0<‖s‖)).mpr
  exact (mul_comm _ _).trans_le out

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
