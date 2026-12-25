import AdS4CFT3.HydroSpectralGlobalRNEuclidean

/-!
# Strict Euclidean passivity, ordering, and continuum slopes

The all-frequency horizon absorption has positive density off zero.
Consequently the whole Euclidean matrix is positive definite and
strictly decreasing in Loewner order as its frequency increases.
Mixed differences admit a positive Gram kernel instead of an uncalibrated
fit of Euclidean data to the lowest hydrodynamic poles.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def euclidean {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q x : ℝ) :=
  (physical ha ν u v q (x:ℂ)).re

theorem response_integral {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (u v : Source) :
    (∫ω:ℝ,screen x ω*staticSpectrum ha ν u v q ω)=Real.pi*euclidean ha ν u v q x := by
  have H:=congrArg Complex.re (positive_frequency_formula ap ha qn vn xp u v).2
  rw [Complex.ofReal_re] at H
  unfold euclidean; rw [H]; field_simp

theorem positive_integral {f : ℝ → ℝ} (i : Integrable f) (h : ∀ᵐ x:ℝ,0<f x) : 0<∫x,f x := by
  have n:0≤ᵐ[volume]f := h.mono fun _ z=>z.le
  apply (integral_nonneg_of_ae n).lt_of_ne
  intro z
  obtain ⟨x,p,e⟩:=(h.and ((integral_eq_zero_iff_of_nonneg_ae n i).mp z.symm)).exists
  exact p.ne' e

theorem spectral_strict_ae {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (v : Source) (nz : v≠0) : ∀ᵐ ω:ℝ, 0<staticSpectrum ha ν v v q ω :=
  (volume.ae_ne (0:ℝ)).mono fun _ n=>every_frequency_passive ap ha vn qn n v nz

theorem euclidean_strict {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (v : Source) (nz : v≠0) : 0<euclidean ha ν v v q x := by
  have H:=(positive_frequency_formula ap ha qn vn xp v v).1
  have e:=positive_integral H (by
    filter_upwards [spectral_strict_ae ap ha qn vn v nz,volume.ae_ne (0:ℝ)] with ω w n
    exact mul_pos (div_pos (sq_pos_of_ne_zero n) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero n) (sq_nonneg x))) w)
  rw [response_integral ap ha qn vn xp] at e; exact (mul_pos_iff_of_pos_left Real.pi_pos).mp e

def lorentzVertex (x ω : ℝ) := ω/(ω^2+x^2)

theorem vertex_bound {x : ℝ} (xp : 0<x) (ω : ℝ) : ‖lorentzVertex x ω‖≤1/(2*x) := by
  have D:=add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos xp)
  rw [lorentzVertex,Real.norm_eq_abs,abs_div,abs_of_pos D]
  apply (div_le_div_iff₀ D (mul_pos (by norm_num) xp)).mpr
  nlinarith only [sq_nonneg (|ω|-x),sq_abs ω]

theorem separated_screens (x y ω : ℝ) (xpos : 0<x) (ypos : 0<y) :
    screen x ω-screen y ω=(y^2-x^2)*(lorentzVertex x ω*lorentzVertex y ω) := by
  unfold screen lorentzVertex
  have xd:ω^2+x^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos xpos)).ne'
  have yd:ω^2+y^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ypos)).ne'
  field_simp [xd,yd]; ring

def gramKernel {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q x y : ℝ) :=
  (1/Real.pi)*∫ω:ℝ,(lorentzVertex x ω*lorentzVertex y ω)*staticSpectrum ha ν u v q ω

theorem vertex_continuous {x : ℝ} (xp : 0<x) : Continuous (lorentzVertex x) := by
  exact continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun y=>(add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_pos xp)).ne')

theorem vertex_times_integrable {a ν q x y : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (yp : 0<y) (u v : Source) :
    Integrable (fun ω:ℝ=>(lorentzVertex x ω*lorentzVertex y ω)*staticSpectrum ha ν u v q ω) := by
  apply (physical_dispersion ap ha qn vn u v).1.bdd_mul (f:=fun ω:ℝ=>lorentzVertex x ω*lorentzVertex y ω)
    ((vertex_continuous xp).mul (vertex_continuous yp)).aestronglyMeasurable (c:=1/(2*x)*(1/(2*y)))
  apply ae_of_all; intro ω
  rw [norm_mul]; exact mul_le_mul (vertex_bound xp ω) (vertex_bound yp ω) (norm_nonneg _) (by positivity)

theorem divided_difference {a ν q x y : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (yp : 0<y) (u v : Source) :
    euclidean ha ν u v q x-euclidean ha ν u v q y=(y^2-x^2)*gramKernel ha ν u v q x y := by
  let S:=staticSpectrum ha ν u v q
  have X:=(positive_frequency_formula ap ha qn vn xp u v).1
  have Y:=(positive_frequency_formula ap ha qn vn yp u v).1
  have E:=integral_sub X Y
  have old (ω:ℝ) : screen x ω*S ω-screen y ω*S ω=
      (y^2-x^2)*((lorentzVertex x ω*lorentzVertex y ω)*S ω) := by
    rw [←sub_mul,separated_screens x y ω xp yp]; ring
  change (∫ω:ℝ,screen x ω*S ω-screen y ω*S ω)=_ at E
  simp_rw [old] at E
  rw [integral_const_mul,response_integral ap ha qn vn xp,response_integral ap ha qn vn yp] at E
  unfold gramKernel
  field_simp [Real.pi_ne_zero]
  linear_combination (norm:=ring) -E

theorem gram_strict_entry {a ν q x y : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (yp : 0<y) (v : Source) (nz : v≠0) : 0<gramKernel ha ν v v q x y := by
  unfold gramKernel; apply mul_pos (one_div_pos.mpr Real.pi_pos)
  apply positive_integral (vertex_times_integrable ap ha qn vn xp yp v v)
  filter_upwards [spectral_strict_ae ap ha qn vn v nz,volume.ae_ne (0:ℝ)] with ω w non
  apply mul_pos _ w
  unfold lorentzVertex; rw [div_mul_div_comm,←sq]
  exact div_pos (sq_pos_of_ne_zero non) (mul_pos
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero non) (sq_nonneg _))
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero non) (sq_nonneg _)))

theorem strict_frequency_order {a ν q x y : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (xy : x<y) (v : Source) (nz : v≠0) :
    euclidean ha ν v v q y<euclidean ha ν v v q x := by
  rw [←sub_pos,divided_difference ap ha qn vn xp (xp.trans xy)]
  exact mul_pos (sub_pos.mpr ((sq_lt_sq₀ xp.le (xp.trans xy).le).mpr xy))
    (gram_strict_entry ap ha qn vn xp (xp.trans xy) v nz)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
