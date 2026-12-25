import AdS4CFT3.BulkBallCartesianFGFlux

/-!
# Full inhomogeneous FG scalar-curvature variation on the AdS₄ slice

Working in Cartesian (x,y,z), write g=L²/z²[dz²+(I+η h)_ab dxᵃdxᵇ].
The tangential block is the general symmetric two-by-two matrix.
The conformal Levi-Civita symbols on the reference hyperbolic slice,
the variation of every symbol, Ricci contraction and the inverse
metric term are all retained. The final expression contains the
horizontal double divergence omitted by homogeneous calculations.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkBallGravity

abbrev I3 := Fin 3
def delta (i j : I3) : ℝ := if i=j then 1 else 0
def radial (i : I3) : ℝ := delta i 2
def block (a b c : ℝ) (i j : I3) :=
  if i=0 then (if j=0 then a else if j=1 then b else 0)
  else if i=1 then (if j=0 then b else if j=1 then c else 0) else 0
def hyperGamma (z : ℝ) (k i j : I3) :=
  (-delta k i*radial j-delta k j*radial i+radial k*delta i j)/z
def connPert (z : ℝ) (H : I3→I3→ℝ) (D : I3→I3→I3→ℝ) (k i j : I3) :=
  (D i j k+D j i k-D k i j)/2+radial k*H i j/z
def dcPert (z : ℝ) (H : I3→I3→ℝ) (D : I3→I3→I3→ℝ) (E : I3→I3→I3→I3→ℝ) (l k i j : I3) :=
  (E l i j k+E l j i k-E l k i j)/2+radial k*(D l i j/z-radial l*H i j/z^2)
def ricPert (z : ℝ) (H : I3→I3→ℝ) (D : I3→I3→I3→ℝ) (E : I3→I3→I3→I3→ℝ) (i j : I3) :=
  ∑k:I3,(dcPert z H D E k k i j-dcPert z H D E j k i k+
    ∑l:I3,(connPert z H D k k l*hyperGamma z l i j+hyperGamma z k k l*connPert z H D l i j-
          connPert z H D k j l*hyperGamma z l i k-hyperGamma z k j l*connPert z H D l i k))
def curvaturePert (L z : ℝ) (H : I3→I3→ℝ) (D : I3→I3→I3→ℝ) (E : I3→I3→I3→I3→ℝ) :=
  (z^2/L^2)*(∑i:I3, ricPert z H D E i i)+(2/L^2)*(∑i:I3,H i i)

def det2 (a b c η : ℝ) := (1+η*a)*(1+η*c)-(η*b)^2
def inverseXY (a b c η : ℝ) (i j : I3) :=
  block (1+η*c) (-η*b) (1+η*a) i j/det2 a b c η+radial i*radial j

theorem inverse_is_metric {a b c η : ℝ} (reg : det2 a b c η≠0) (i j : I3) :
    (∑k:I3,inverseXY a b c η i k*(delta k j+η*block a b c k j))=delta i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ,inverseXY,delta,radial,block]
    <;> field_simp [reg] <;> unfold det2 <;> ring

theorem det2_zero (a b c : ℝ) : det2 a b c 0=1 := by simp [det2]

theorem inverse_d (a b c : ℝ) (i j : I3) :
    HasDerivAt (fun η=>inverseXY a b c η i j) (-block a b c i j) 0 := by
  have X:=hasDerivAt_id' (0:ℝ)
  have D : HasDerivAt (det2 a b c) (a+c) 0 := by
    apply ((((X.mul_const a).const_add 1).fun_mul ((X.mul_const c).const_add 1)).fun_sub ((X.mul_const b).fun_pow 2)).congr_deriv
    simp
  have N : det2 a b c 0≠0 := by rw [det2_zero]; norm_num
  have AA := (((X.mul_const c).const_add 1).fun_div D N)
  have BB := (((X.neg).mul_const b).fun_div D N)
  have CC := (((X.mul_const a).const_add 1).fun_div D N)
  simp only [Pi.neg_apply,neg_mul] at BB
  fin_cases i <;> fin_cases j <;> norm_num [inverseXY,block,radial,delta] <;>
    first | apply AA.congr_deriv | apply BB.congr_deriv | apply CC.congr_deriv |
            exact hasDerivAt_const (0:ℝ) (0:ℝ) | exact hasDerivAt_const (0:ℝ) (1:ℝ)
  all_goals simp [det2_zero] <;> ring

/-- Exact normalized connection for this FG block, including its conformal terms. -/
def perturbedGamma (z a b c : ℝ) (D : I3→I3→I3→ℝ) (η : ℝ) (k i j : I3) :=
  (∑l:I3,inverseXY a b c η k l*(η*(D i j l+D j i l-D l i j)))/2+
    (-delta k i*radial j-delta k j*radial i+radial k*(delta i j+η*block a b c i j))/z

theorem inverse_base (a b c : ℝ) (i j : I3) : inverseXY a b c 0 i j=delta i j := by
  fin_cases i <;> fin_cases j <;> norm_num [inverseXY,block,delta,radial,det2]

theorem true_connection_d (z a b c : ℝ) (D : I3→I3→I3→ℝ) (k i j : I3) :
    HasDerivAt (fun η=>perturbedGamma z a b c D η k i j) (connPert z (block a b c) D k i j) 0 := by
  have X:=hasDerivAt_id' (0:ℝ)
  have S (l:I3) := (inverse_d a b c k l).fun_mul (X.mul_const (D i j l+D j i l-D l i j))
  have T := (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>S l)).div_const 2
  apply (T.fun_add ((((X.mul_const (block a b c i j)).const_add (delta i j)).const_mul (radial k) |>.const_add
    (-delta k i*radial j-delta k j*radial i)).div_const z)).congr_deriv
  simp [inverse_base,connPert,delta] <;> ring

theorem full_curvature {L z : ℝ} (lp : 0<L) (Z : 0<z) (a b c : ℝ)
    (a₁ b₁ c₁ : I3→ℝ) (a₂ b₂ c₂ : I3→I3→ℝ) :
    curvaturePert L z (block a b c) (fun i=>block (a₁ i) (b₁ i) (c₁ i))
      (fun i j=>block (a₂ i j) (b₂ i j) (c₂ i j))=
      z^2/L^2*(b₂ 0 1+b₂ 1 0-c₂ 0 0-a₂ 1 1-a₂ 2 2-c₂ 2 2+2/z*(a₁ 2+c₁ 2)) := by
  norm_num [curvaturePert,ricPert,connPert,dcPert,hyperGamma,delta,radial,block,Fin.sum_univ_succ]
  field_simp [lp.ne',Z.ne'] <;> ring

#print axioms true_connection_d
#print axioms full_curvature
end AdS4CFT3.BulkBallGravity
