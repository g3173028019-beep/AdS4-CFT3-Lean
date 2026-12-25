import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialGlobal
/-!
# Duality-invariant dissipative work and all-angle passivity

The boundary Hodge rotation mixes electric sources and
responses, so positivity of a single rotated tensor component
does not by itself express physical dissipation. The real
quadratic electromagnetic work is exactly invariant under
the actual source rotation. With the metric source set zero,
both true electric-representative admittances are positive-real
and the source map is invertible. Thus the full rotated
electromagnetic conductivity has strictly positive Hermitian
part for all nonzero applied electric source pairs in the
entire closed causal domain away from s=0.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

def work (Ex Ey Jx Jy:ℂ):ℝ:=dot Ex Jx+dot Ey Jy

lemma rotation_work {C S:ℝ} (angle:C^2+S^2=1) (x y p q:ℂ):
    work ((C:ℂ)*x+(S:ℂ)*q) ((C:ℂ)*y-(S:ℂ)*p)
      ((C:ℂ)*p+(S:ℂ)*y) ((C:ℂ)*q-(S:ℂ)*x)=work x y p q:=by
  unfold work dot
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,add_zero,zero_add]
  linear_combination (norm:=ring) ((x.re*p.re+x.im*p.im)+(y.re*q.re+y.im*q.im))*angle

lemma dot_admittance (l x:ℂ):dot x (l*x)=l.re*normSq x:=by
  simp [dot,Complex.mul_re,Complex.mul_im,normSq_apply];ring

theorem graph_work {l u v w t:ℂ} {C S:ℝ} (angle:C^2+S^2=1)
    {Ex Ey x y Jx Jy E:ℂ} (B:RotatedGraph l u v w t C S Ex Ey 0 x y Jx Jy E):
    work Ex Ey Jx Jy=l.re*normSq x+u.re*normSq y:=by
  rw [←B.sourceX,←B.sourceY,B.currentX,B.currentY]
  simp only [mul_zero,add_zero,sub_zero]
  simp only [mul_assoc]
  rw [rotation_work angle,work,dot_admittance,dot_admittance]

theorem graph_strict_passive {l u v w t:ℂ} {C S:ℝ} (lp:0<l.re) (up:0<u.re)
    (angle:C^2+S^2=1) {Ex Ey x y Jx Jy E:ℂ}
    (B:RotatedGraph l u v w t C S Ex Ey 0 x y Jx Jy E) (src:Ex≠0∨Ey≠0):
    0<work Ex Ey Jx Jy:=by
  have nz:x≠0∨y≠0:=by
    by_contra! n
    obtain ⟨a,b⟩:=n
    have X:Ex=0:=by rw [←B.sourceX,a,b];simp
    have Y:Ey=0:=by rw [←B.sourceY,a,b];simp
    exact src.elim (fun e=>e X) (fun e=>e Y)
  rw [graph_work angle B]
  rcases nz with X|Y
  · exact add_pos_of_pos_of_nonneg (mul_pos lp (lt_of_le_of_ne (normSq_nonneg _) (fun h=>X (normSq_eq_zero.mp h.symm))))
      (mul_nonneg up.le (normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg lp.le (normSq_nonneg _))
      (mul_pos up (lt_of_le_of_ne (normSq_nonneg _) (fun h=>Y (normSq_eq_zero.mp h.symm))))

theorem closed_domain_passive {a k μ:ℝ} {s:ℂ} (ha:0<a) (hot:a<3)
    (hk:k≠0) (hs:0≤s.re) (sn:s≠0):
    0<(causalL ha hot (sq_pos_of_ne_zero hk) hs μ).re ∧
    0<(causalU ha hot (sq_pos_of_ne_zero hk) hs).re:=by
  rcases hs.lt_or_eq with h|h
  · exact ⟨causalL_positive ha hot (sq_pos_of_ne_zero hk) h μ,
      causalU_positive ha hot (sq_pos_of_ne_zero hk) h⟩
  · obtain ⟨ω,e⟩:∃ω:ℝ,s=laplace ω:=by
      refine ⟨-s.im,?_⟩
      apply Complex.ext <;>simp [laplace,Complex.mul_re,Complex.mul_im,h.symm]
    have w:ω≠0:=by intro q;apply sn;rw [e,q];simp [laplace]
    subst s
    rw [(actual_fourier_admittances (μ:=μ) (ω:=ω) ha hot hk).1,
      (actual_fourier_admittances (μ:=μ) (ω:=ω) ha hot hk).2]
    exact ⟨longitudinal_passive ha hot hk w μ,transverse_passive ha hot hk w⟩

theorem lab_strict_passive {l u v:ℂ} {C S:ℝ}
    (lp:0<l.re) (up:0<u.re) (angle:C^2+S^2=1)
    {Ex Ey:ℂ} (src:Ex≠0∨Ey≠0):
    0<work Ex Ey (labJx l u v C S Ex Ey 0) (labJy l u v C S Ex Ey 0):=by
  have d:=passive_den lp up angle
  exact graph_strict_passive lp up angle (actual_graph (v:=v) (w:=0) (t:=0) d angle Ex Ey 0) src

theorem pure_magnetic_diagonal {l u:ℂ} (l0:l≠0) (u0:u≠0) (v:ℂ) (Ex Ey:ℂ):
    labJx l u v 0 1 Ex Ey 0=Ex/u ∧ labJy l u v 0 1 Ex Ey 0=Ey/l:=by
  unfold labJx labJy Hall den
  norm_num
  constructor <;>field_simp [l0,u0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
