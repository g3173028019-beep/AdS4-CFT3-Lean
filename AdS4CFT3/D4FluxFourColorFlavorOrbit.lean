import AdS4CFT3.D4FluxFourColorAngularBoundary
import AdS4CFT3.D4FluxNonuniformFlavorSymplectic

/-! # The actual SU(2) flavor phase space of a four-magnetic-color saddle

Rotating both microscopic flavor matrices by a common SU(2) preserves
their relative phases. At each tile only one of the two original
flavors is nonzero. Pullback of the complex canonical two-form gives
the *difference* of diagonal and offdiagonal occupations. This yields
a quantized spin different from the result of treating the two
magnetic colors as independent flavor collective coordinates. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorFlavorOrbit
open MeasureTheory Matrix Complex
open D4FluxFourColorAxialCurrents (C Tile M)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile current occ flux System transport)
open D4FluxNonuniformFlavorSymplectic (area herm Spin partner anti_area)
def line (b:Spin) (i j:C):Spin:=if i=j then b else partner b
def fields (A:Tile ℂ) (b:Spin) (a:C):M:=fun j i=>A i j*line b i j a
def momentum (Z:Tile ℝ) (A:Tile ℂ) (b:Spin) (a:C):M:=fun i j=> -I*(Z i j:ℂ)*star (fields A b a j i)
def twoForm (Z:Tile ℝ) (A:Tile ℂ) (u v:Spin):ℝ:=
  2*(∑a:C,((fields A u a*momentum Z A v a).trace-(fields A v a*momentum Z A u a).trace)).re
def cell (z:ℝ) (q:ℂ) (u v:Spin):ℝ:=2*(∑a:C,
    ((q*u a)*(-I*(z:ℂ)*star (q*v a))-(q*v a)*(-I*(z:ℂ)*star (q*u a)))).re
theorem one_tile (z:ℝ) (q:ℂ) (u v:Spin):cell z q u v= -2*z*normSq q*area u v := by
  simp [cell,area,herm,Fin.sum_univ_two,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring
theorem tile_sum (Z:Tile ℝ) (A:Tile ℂ) (u v:Spin):
    twoForm Z A u v=∑i:C,∑j:C,cell (Z i j) (A i j) (line u i j) (line v i j) := by
  simp [twoForm,cell,fields,momentum,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Complex.star_def,Complex.add_re,Complex.sub_re];ring
theorem local_form (Z:Tile ℝ) (A:Tile ℂ) (u v:Spin):
    twoForm Z A u v= -2*(Z 0 0*normSq (A 0 0)+Z 1 1*normSq (A 1 1)-
      Z 0 1*normSq (A 0 1)-Z 1 0*normSq (A 1 0))*area u v := by
  simp [tile_sum,Fin.sum_univ_two,one_tile,line,anti_area];ring
def scale (k:ℝ) (T:MatrixProfile):ℝ:=occ k T 0 0+occ k T 1 1-occ k T 0 1-occ k T 1 0
theorem integrated {h H:Profile} {Z f:MatrixProfile} (S:System h H (current Z f)) (k:ℝ)
    (A:ℝ→Tile ℂ) (norm:∀i j x,2*Real.pi*normSq (A x i j)=k*f i j x) (u v:Spin):
    (∫x in (-1:ℝ)..1,(2*Real.pi)*twoForm (fun i j=>Z i j x) (A x) u v)=scale k (current Z f)*area u v := by
  let T:=current Z f
  have pt (x:ℝ):(2*Real.pi)*twoForm (fun i j=>Z i j x) (A x) u v=
      (-k*area u v)*(T 0 0 x+T 1 1 x-T 0 1 x-T 1 0 x):=by
    rw [local_form];unfold T current
    linear_combination -2*area u v*Z 0 0 x*norm 0 0 x-2*area u v*Z 1 1 x*norm 1 1 x+
      2*area u v*Z 0 1 x*norm 0 1 x+2*area u v*Z 1 0 x*norm 1 0 x
  have it (i j:C):IntervalIntegrable (T i j) volume (-1:ℝ) 1:=D4FluxFourColorGaussOccupations.integrable (S.cT i j)
  simp_rw [pt];rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (((it 0 0).add (it 1 1)).sub (it 0 1)) (it 1 0),
    intervalIntegral.integral_sub ((it 0 0).add (it 1 1)) (it 0 1),intervalIntegral.integral_add (it 0 0) (it 1 1)]
  unfold scale occ;change (-k*area u v)*_=(_+_-_-_)*area u v;dsimp [T];ring
theorem flux_difference {h H:Profile} {T:MatrixProfile} (S:System h H T) (k:ℝ):
    scale k T=k*(2*flux H 0+flux h 1-flux h 0)-4*occ k T 1 0 := by
  obtain ⟨a,b,c⟩:=transport S k;rw [scale,a,b,c];ring
end AdS4CFT3.D4FluxFourColorFlavorOrbit
#print axioms AdS4CFT3.D4FluxFourColorFlavorOrbit.integrated
