import AdS4CFT3.D4FluxFourColorGaussOccupations

/-! # Four genuinely interacting tiles: algebraic SUSY constraints without division

For the explicit diagonal/offdiagonal two-flavor matrix ansatz of
arXiv:1007.4560 (3.35) the cubic matter force is the difference of the
two other-flavor populations in the same row/column. We evaluate
the matrix force itself, then eliminate the redundant radial BPS row.
The algebraic obstruction multiplies the occupied amplitude: a zero
tile cannot be divided out. Trace and winding constraints follow
when their specified pairs are occupied. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorBPSConstraint
open Complex Matrix
open D4FluxFourColorAxialCurrents (C Tile M phi)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile spatial temporal)
open D4FluxNonuniformMonopoleBPS (w)
def other (i:C):C:=i.rev
@[simp] theorem twice (i:C):other (other i)=i:=Fin.rev_rev i
def flavor (i j:C):C:=if i=j then 0 else 1
def force (A:Tile ℂ) (a:C):M:=phi A a*star (phi A (other a))*phi A (other a)-
    phi A (other a)*star (phi A (other a))*phi A a
def imbalance (f:Tile ℝ) (i j:C):ℝ:=f i (other j)-f (other i) j
theorem matrix_force (A:Tile ℂ) (i j:C):
    force A (flavor i j) j i=(imbalance (fun u v=>normSq (A u v)) i j:ℂ)*A i j := by
  fin_cases i <;>fin_cases j <;>simp [force,phi,flavor,other,Fin.rev,imbalance,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Complex.star_def,←Complex.mul_conj] <;>ring
def energy (g G:Profile) (ω:Tile ℝ):MatrixProfile:=fun i j x=> -(temporal g G ω i j x+1/2)
def residual (x:ℝ) (V W U:ℝ):ℝ:=x*V-W+U
theorem eliminate (x V W U:ℝ) (amp slope:ℂ):
    ((x*w x:ℝ)*slope=((w x*W-U:ℝ):ℂ)*amp ∧ (w x:ℂ)*slope=((-x*W+V:ℝ):ℂ)*amp) ↔
      ((w x:ℂ)*slope=((-x*W+V:ℝ):ℂ)*amp ∧ (residual x V W U:ℂ)*amp=0) := by
  unfold residual w;push_cast;constructor
  · rintro ⟨A,B⟩;refine ⟨B,?_⟩;linear_combination A-(x:ℂ)*B
  · rintro ⟨B,R⟩;refine ⟨?_,B⟩;linear_combination (x:ℂ)*B+R
theorem occupied {x V W U:ℝ} {amp slope:ℂ} (p:amp≠0)
    (a:(x*w x:ℝ)*slope=((w x*W-U:ℝ):ℂ)*amp)
    (b:(w x:ℂ)*slope=((-x*W+V:ℝ):ℂ)*amp):x*V=W-U := by
  have E:=(eliminate ..).mp ⟨a,b⟩
  have Z:(residual x V W U:ℂ)=0:=(mul_eq_zero.mp E.2).resolve_right p
  have q:residual x V W U=0:=by exact_mod_cast Z
  unfold residual at q;linarith
def constrain (g G h H:Profile) (ω m:Tile ℝ) (f:MatrixProfile) (i j:C) (x:ℝ):ℝ:=
  residual x (imbalance (fun a b=>f a b x) i j) (energy g G ω i j x) (spatial h H m i j x)
def center (A B:Profile) (x:ℝ):ℝ:=A 0 x+A 1 x-B 0 x-B 1 x
def circulation (z:Tile ℝ):ℝ:=z 1 0+z 0 1-z 0 0-z 1 1
theorem trace_compatibility {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {x:ℝ}
    (a:constrain g G h H ω m f 0 0 x=0) (b:constrain g G h H ω m f 1 1 x=0):
    center g G x+center h H x=ω 0 0+ω 1 1-m 0 0-m 1 1-1 := by
  simp [constrain,residual,imbalance,other,Fin.rev,energy,temporal,spatial,D4FluxFourColorGaussOccupations.diff] at a b
  unfold center;linarith
theorem frequency_curl {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {x:ℝ}
    (active:∀i j,constrain g G h H ω m f i j x=0):
    circulation ω=circulation m := by
  have a:=trace_compatibility (active 0 0) (active 1 1)
  have b:=active 0 1;have c:=active 1 0
  simp [constrain,residual,imbalance,other,Fin.rev,energy,temporal,spatial,D4FluxFourColorGaussOccupations.diff] at b c
  unfold center at a;unfold circulation;linarith
end AdS4CFT3.D4FluxFourColorBPSConstraint
#print axioms AdS4CFT3.D4FluxFourColorBPSConstraint.matrix_force
#print axioms AdS4CFT3.D4FluxFourColorBPSConstraint.frequency_curl
