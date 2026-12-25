import AdS4CFT3.BulkDiskMaxwellRankOneSlicing

/-!
# The current-polarized shape operator is ½g⁻¹∂ᵤg

A constant boundary signature matrix is used to identify covariant
tangential metrics with mixed matrices M. In g⁻¹∂g the two signature
factors cancel, even when the perturbation has nonzero t–x entries.
The proof differentiates the actual induced metric before multiplying
by its exact inverse. No eigenbasis of the current is needed.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular.Maxwell.FGSlice

def parameter (L n ε u : ℝ) := ε*exp (-n*u/L)
def conformal (L u : ℝ) := L^2*exp (2*u/L)
def sliceMetric (L n a b ε : ℝ) (j : Mode) (i k : Fin 3) (u : ℝ) :=
  let param:=parameter L n ε u
  conformal L u*(identity i k+param*matrix j a b i k)
def inverseSlice (L n a b ε : ℝ) (j : Mode) (u : ℝ) (i k : Fin 3) :=
  let x:=parameter L n ε u
  (1/conformal L u)*matrix j (1/A a x) (-b*x/(A a x*B (fluxSquare j) a b x)) i k

theorem conformal_d (L u : ℝ) : HasDerivAt (conformal L) ((2/L)*conformal L u) u := by
  apply (((((hasDerivAt_id' u).const_mul 2).div_const L).exp).const_mul (L^2)).congr_deriv
  unfold conformal; ring

theorem metric_d (L n a b ε u : ℝ) (j : Mode) (i k : Fin 3) :
    HasDerivAt (sliceMetric L n a b ε j i k)
      ((2/L)*sliceMetric L n a b ε j i k u-
       (n/L)*conformal L u*parameter L n ε u*matrix j a b i k) u := by
  have D:=radial_parameter L ε n u
  apply ((conformal_d L u).fun_mul ((D.mul_const (matrix j a b i k)).const_add (identity i k))).congr_deriv
  unfold sliceMetric parameter; ring

theorem physical_shape_inverse {L : ℝ} (LP : 0<L) (n a b ε u : ℝ) (j : Mode)
    (U : A a (parameter L n ε u)≠0) (V : B (fluxSquare j) a b (parameter L n ε u)≠0) (i k : Fin 3) :
    (1/2)*(∑l:Fin 3,inverseSlice L n a b ε j u i l*deriv (sliceMetric L n a b ε j l k) u)=
      matrix j (kI L n a (parameter L n ε u)) (kP L n (fluxSquare j) a b (parameter L n ε u)) i k := by
  let x:=parameter L n ε u
  let c:=conformal L u
  let I:=matrix j (1/A a x) (-b*x/(A a x*B (fluxSquare j) a b x))
  have P : c≠0:=by dsimp [c,conformal]; positivity
  have X (l : Fin 3) : identity l k+x*matrix j a b l k=matrix j (A a x) (b*x) l k := by unfold matrix A; ring
  have each (l : Fin 3) : inverseSlice L n a b ε j u i l*deriv (sliceMetric L n a b ε j l k) u=
      (2/L)*(I i l*matrix j (A a x) (b*x) l k)-(n*x/L)*(I i l*matrix j a b l k) := by
    rw [(metric_d L n a b ε u j l k).deriv]
    change (1/c*I i l)*((2/L)*(c*(identity l k+x*matrix j a b l k))-(n/L)*c*x*matrix j a b l k)=_
    rw [X]; field_simp [P,LP.ne'] <;> ring
  simp_rw [each]; rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have X0 : (∑l:Fin 3,I i l*matrix j (A a x) (b*x) l k)=identity i k:=actual_inverse j U V i k
  rw [X0,←actual_shape j U V L n i k]
  change (1/2)*(2/L*identity i k-n*x/L*(∑l:Fin 3,I i l*matrix j a b l k))=
    (1/L)*identity i k-n*x/(2*L)*(∑l:Fin 3,I i l*matrix j a b l k)
  ring

theorem actual_radial_derivative (L n ε u : ℝ) {F : ℝ→ℝ}
    (D : DifferentiableAt ℝ F (parameter L n ε u)) :
    deriv (fun v=>F (parameter L n ε v)) u=
      -(n/L)*parameter L n ε u*deriv F (parameter L n ε u) := by
  have H:=(D.hasDerivAt.comp u (radial_parameter L ε n u)).deriv
  change deriv (fun v=>F (parameter L n ε v)) u=_ at H
  rw [H]; unfold parameter; ring

#print axioms physical_shape_inverse
#print axioms actual_radial_derivative
end AdS4CFT3.BulkDiskModular.Maxwell.FGSlice
