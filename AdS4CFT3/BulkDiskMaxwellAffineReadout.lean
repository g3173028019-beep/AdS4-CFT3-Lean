import AdS4CFT3.BulkDiskMaxwellAffineFisher
import AdS4CFT3.BulkDiskMaxwellABJMCurrent

/-!
# Separating the two gradient contributions and measuring their sum

The inhomogeneity of F_zt and the tangential electric field contribute
equally. Using two disk radii about the same center removes the local
homogeneous charge response and isolates the squared current gradient.
The normalization is the separated Dirichlet C_J convention.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Affine
open D4FluxHopfCurrentNormalization

theorem equal_gradient_shares {R : ℝ} (rp : 0<R) :
    (∫z in (0:ℝ)..R,(R^2-z^2)^2*z^2/4)=2*R^7/105 ∧
    (∫z in (0:ℝ)..R,(R^2-z^2)^3/24)=2*R^7/105 := by
  have H:=eval_moment (p:=(2:ℝ)) rp (by norm_num)
  norm_num [wedgeMoment,Real.rpow_ofNat] at H
  have P : (∫z in (0:ℝ)..R,(R^2-z^2)^2*z^2/4)=2*R^7/105 := by
    calc _=∫z in (0:ℝ)..R,(1/4:ℝ)*(z^2*(R^2-z^2)^2) := by apply intervalIntegral.integral_congr; intro z _; ring
         _=_ := by rw [intervalIntegral.integral_const_mul,H]; ring
  have I : IntervalIntegrable (fun z:ℝ=>(R^2-z^2)^2*z^2/4) volume 0 R:=by apply Continuous.intervalIntegrable; fun_prop
  have J : IntervalIntegrable (fun z:ℝ=>(R^2-z^2)^3/24) volume 0 R:=by apply Continuous.intervalIntegrable; fun_prop
  have M:=longitudinal_moment R; rw [intervalIntegral.integral_add I J,P] at M
  exact ⟨P,by linarith only [M]⟩

def physicalProfile (g2 ρ b c : ℝ) : Profile := ⟨g2*ρ,g2*b,g2*c⟩

theorem aperture_difference {L g2 r R : ℝ} (LP : 0<L) (g : 0<g2) (lo : 0<r) (hi : 0<R)
    (ρ b c x y : ℝ) : let p:=physicalProfile g2 ρ b c
    wedge L g2 R p x y/R^4-wedge L g2 r p x y/r^4=
      8*(R^2-r^2)/(105*CJ (1/g2))*(b^2+c^2) := by
  dsimp only; rw [true_energy LP g hi,true_energy LP g lo]
  unfold CJ slopeSq physicalProfile charge; dsimp
  field_simp [pi_ne_zero,g.ne',lo.ne',hi.ne'] <;> ring

#print axioms equal_gradient_shares
#print axioms aperture_difference
end AdS4CFT3.BulkDiskModular.Maxwell.Affine
