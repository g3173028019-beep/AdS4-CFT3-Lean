import AdS4CFT3.BulkBallLorentzianAtlas

/-!
# Why no time symmetry of the *perturbation* is needed

The vacuum boosted hyperbolic slices are totally geodesic. The exact
contracted Gauss equation for a timelike unit normal contains both
K² and K_ij K^ij, with the inverse induced metric also varying.
Differentiation kills both terms when the background K vanishes.
This transports the exact Gauss and matter dictionary to the
linearized projection used by the disk atlas even when δK ≠ 0.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkBallGravity

abbrev ThreeMatrix := Fin 3→Fin 3→ℝ
def extTrace (g k : ℝ→ThreeMatrix) (η : ℝ) := ∑i:Fin 3,∑j:Fin 3,g η i j*k η i j
def extSquared (g k : ℝ→ThreeMatrix) (η : ℝ) :=
  ∑i:Fin 3,∑j:Fin 3,∑m:Fin 3,∑n:Fin 3,g η i m*g η j n*k η i j*k η m n

theorem trace_at_base {g k : ℝ→ThreeMatrix} (K0 : ∀i j,k 0 i j=0) : extTrace g k 0=0 := by simp [extTrace,K0]

theorem trace_has_derivative {g k : ℝ→ThreeMatrix} {dg dk : ThreeMatrix}
    (G : ∀i j,HasDerivAt (fun η=>g η i j) (dg i j) 0) (K : ∀i j,HasDerivAt (fun η=>k η i j) (dk i j) 0)
    (K0 : ∀i j,k 0 i j=0) :
    HasDerivAt (extTrace g k) (∑i:Fin 3,∑j:Fin 3,g 0 i j*dk i j) 0 := by
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _=>(G i j).fun_mul (K i j)))).congr_deriv
  simp [K0]

theorem norm_squared_has_zero_derivative {g k : ℝ→ThreeMatrix} {dg dk : ThreeMatrix}
    (G : ∀i j,HasDerivAt (fun η=>g η i j) (dg i j) 0) (K : ∀i j,HasDerivAt (fun η=>k η i j) (dk i j) 0)
    (K0 : ∀i j,k 0 i j=0) : HasDerivAt (extSquared g k) 0 0 := by
  have unit (i j m n : Fin 3) : HasDerivAt
      (fun η=>g η i m*g η j n*k η i j*k η m n) 0 0 := by
    apply (((G i m).fun_mul (G j n) |>.fun_mul (K i j)).fun_mul (K m n)).congr_deriv
    simp [K0]
  apply (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _=>HasDerivAt.fun_sum (u:=Finset.univ) (fun m _=>HasDerivAt.fun_sum (u:=Finset.univ)
      (fun n _=>unit i j m n))))).congr_deriv
  simp

def fullNormal (g k : ℝ→ThreeMatrix) (scalar matter : ℝ→ℝ) (Λ G η : ℝ) :=
  (scalar η+(extTrace g k η)^2-extSquared g k η)/2-Λ-8*π*G*matter η

theorem differentiating_gauss {g k : ℝ→ThreeMatrix} {dg dk : ThreeMatrix} (Λ G : ℝ)
    {curvature energy : ℝ→ℝ} {dr de : ℝ}
    (metric : ∀i j,HasDerivAt (fun η=>g η i j) (dg i j) 0)
    (extrinsic : ∀i j,HasDerivAt (fun η=>k η i j) (dk i j) 0) (K0 : ∀i j,k 0 i j=0)
    (R : HasDerivAt curvature dr 0) (T : HasDerivAt energy de 0) :
    HasDerivAt (fullNormal g k curvature energy Λ G) (dr/2-8*π*G*de) 0 := by
  have J:=trace_has_derivative metric extrinsic K0
  have D:=norm_squared_has_zero_derivative metric extrinsic K0
  apply (((((R.fun_add (J.fun_pow 2)).fun_sub D).div_const 2).sub_const Λ).fun_sub (T.const_mul (8*π*G))).congr_deriv
  simp [trace_at_base K0]

/-- Verify a common tensor realization of the atlas projection from an
exact unit-normal Gauss family, not an assumption about the unknown
vanishing of its residual. -/
theorem normal_projection_from_gauss_family {L G : ℝ} (s : SliceProfile L G) (P : BulkBallTomography.HalfSpace)
    (E : Tensor) (i:Fin 6) (Λ : ℝ) {g k : ℝ→ThreeMatrix} {dg dk : ThreeMatrix}
    {scalar matter normal : ℝ→ℝ}
    (metric : ∀i j,HasDerivAt (fun η=>g η i j) (dg i j) 0)
    (extrinsic : ∀i j,HasDerivAt (fun η=>k η i j) (dk i j) 0) (vacuum : ∀i j,k 0 i j=0)
    (R : HasDerivAt scalar (fgScalar L s.A s.B s.C P.1 P.2.1 P.2.2) 0)
    (T : HasDerivAt matter (s.energy P.1 P.2.1 P.2.2) 0)
    (gauss : normal=fullNormal g k scalar matter Λ G)
    (covariance : HasDerivAt normal (spatialProbe L (P.2.2:ℝ) E i) 0) :
    sliceResidual s P=spatialProbe L (P.2.2:ℝ) E i := by
  rw [gauss] at covariance; exact (differentiating_gauss Λ G metric extrinsic vacuum R T).unique covariance

#print axioms differentiating_gauss
#print axioms normal_projection_from_gauss_family
end AdS4CFT3.BulkBallGravity
