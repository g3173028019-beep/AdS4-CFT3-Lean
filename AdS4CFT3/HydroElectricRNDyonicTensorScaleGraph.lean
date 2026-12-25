import AdS4CFT3.HydroElectricRNDyonicShearDilation
/-!
# Dilation of both endpoints of the tensor response

Regularity is transported with the actual one-sided EF derivative,
and the UV flux with a dimension-three counterterm. Reconstructed
retarded stresses therefore scale with weight three; this fixes which
terms may be compared across backgrounds of different temperature.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.Scale

def ctr (a:ℝ) (C:ℝ→ℂ) (r:ℝ):ℂ:=(a:ℂ)^3*C (r/a)

theorem horizon_map {a:ℝ} (ap:0<a) (h:ℝ):
    Tendsto (fun r:ℝ=>r/a) (𝓝[>] (a*h)) (𝓝[>] h):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H:ContinuousAt (fun r:ℝ=>r/a) (a*h):=continuousAt_id.div_const _
    simpa [ap.ne'] using H.continuousWithinAt.tendsto (s:=Ioi (a*h))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (lt_div_iff₀ ap).mpr (by simpa [mul_comm] using hr)

theorem regular_scale {a h n b:ℝ} {w:ℂ} {Y:ℝ→ℂ}
    (ap:0<a) (S:shell h n b w Y) (I:ingoing h Y):
    ingoing (a*h) (pull a Y):=by
  obtain ⟨_,D,der,lim⟩:=I
  have norm:(a*h)/a=h:=by field_simp
  have map:MapsTo (fun r:ℝ=>r/a) (Ici (a*h)) (Ici h):=by
    intro r hr;exact (le_div_iff₀ ap).mpr (by simpa [mul_comm] using hr)
  have d:HasDerivWithinAt (pull a Y) (D/(a:ℂ)) (Ici (a*h)) (a*h):=by
    have inner:=((hasDerivAt_id' (a*h)).div_const a).hasDerivWithinAt (s:=Ici (a*h))
    apply (der.scomp_of_eq (a*h) inner map norm.symm).congr_deriv
    simp [Complex.real_smul,div_eq_inv_mul,mul_comm]
  refine ⟨d.continuousWithinAt,D/(a:ℂ),d,?_⟩
  apply ((lim.comp (horizon_map ap h)).div_const (a:ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have inside:h<r/a:=(lt_div_iff₀ ap).mpr (by simpa [mul_comm] using hr)
  exact (first (a:=a) (S _ inside).1).deriv.symm

theorem measured_scale {a h n b:ℝ} {z src G:ℂ} {C:ℝ→ℂ}
    (ap:0<a) (hp:0<h) (H:trace h n b z src C G):
    trace (a*h) (a^2*n) (a^2*b) ((a:ℂ)*z) src (ctr a C) ((a:ℂ)^3*G):=by
  obtain ⟨Y,I,S,U,J⟩:=H
  have top:Tendsto (fun r:ℝ=>r/a) atTop atTop:=tendsto_id.atTop_div_const ap
  refine ⟨pull a Y,regular_scale ap S I,shell_scale ap hp S,U.comp top,?_⟩
  apply ((J.comp top).const_mul ((a:ℂ)^3)).congr'
  filter_upwards [eventually_gt_atTop (a*h)] with r hr
  have inside:h<r/a:=(lt_div_iff₀ ap).mpr (by simpa [mul_comm] using hr)
  have P:=momentum_scale ap hp inside S
  have R:a*(r/a)=r:=by field_simp
  rw [R] at P;rw [P];change (a:ℂ)^3*(_-_)=_-_;unfold ctr;ring

/-- For arbitrary horizon h, the dimensionless reference magnetic and
electric data are the charge densities divided by h². The boundary
strain has weight zero. -/
theorem from_unit_horizon {h:ℝ} (hp:0<h) (n b:ℝ) (w src G:ℂ) (C:ℝ→ℂ)
    (U:trace 1 (n/h^2) (b/h^2) (w/(h:ℂ)) src C G):
    trace h n b w src (ctr h C) ((h:ℂ)^3*G):=by
  have R:=measured_scale hp one_pos U
  have E:h^2*(n/h^2)=n:=by field_simp
  have M:h^2*(b/h^2)=b:=by field_simp
  have W:(h:ℂ)*(w/(h:ℂ))=w:=by field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
  simpa only [mul_one,E,M,W] using R

theorem normal_scale {a h n b:ℝ} {w:ℂ} (ap:0<a) (hp:0<h)
    (H:normal h n b w):normal (a*h) (a^2*n) (a^2*b) ((a:ℂ)*w):=by
  obtain ⟨Y,I,S,U,r,hr,nz⟩:=H
  refine ⟨pull a Y,regular_scale ap S I,shell_scale ap hp S,
    U.comp (tendsto_id.atTop_div_const ap),a*r,mul_lt_mul_of_pos_left hr ap,?_⟩
  simpa [pull,ap.ne'] using nz

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.Scale
