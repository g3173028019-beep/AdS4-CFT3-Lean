import AdS4CFT3.TwistedFlavorPhysical
/-! # The full two-node four-fugacity system as genuine polynomial rows
Multiplication by the two pole factors per matter edge preserves every
regular solution, including solutions outside the known logarithmic
window. The degree bound 2N+k is uniform in all four fugacities and
in the relative topological fugacity. No potential balance or reality is
needed for this finite-dimensional statement. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset MvPolynomial Abelian Physical
def numP {N:ℕ}(Y:Four)(i j:Fin N):Poly N:=
  C (Y 0*Y 1)*((xp i-C (Y 2)*yp j)*(xp i-C (Y 3)*yp j))
def denP {N:ℕ}(Y:Four)(i j:Fin N):Poly N:=
  (C (Y 0)*xp i-yp j)*(C (Y 1)*xp i-yp j)
def arm {N:ℕ}(f:Fin N→Fin N→Poly N)(u:Cartan N):Poly N:=match u with
  | .inl i=>∏j,f i j
  | .inr j=>∏i,f i j
def node {N:ℕ}(τ:ℂ)(u:Cartan N):ℂ:=Sum.elim (fun _=>1) (fun _=>τ) u
def fieldRow (N k:ℕ)(τ:ℂ)(Y:Four)(u:Cartan N):Poly N:=
  C (node τ u)*(X u^k*arm (numP Y) u)-arm (denP Y) u
def numEdge (Y:Four)(x t:ℂ):ℂ:=(Y 0*Y 1)*((x-Y 2*t)*(x-Y 3*t))
def denEdge (Y:Four)(x t:ℂ):ℂ:=(Y 0*x-t)*(Y 1*x-t)
def edgeArm {N:ℕ}(f:ℂ→ℂ→ℂ)(z:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∏j,f (z (low i)) (z (high j))
  | .inr j=>∏i,f (z (low i)) (z (high j))

theorem edge_fraction (Y:Four){x t:ℂ}(nx:x≠0) :
    scattering Y (t/x)=numEdge Y x t/denEdge Y x t:=by
  have a(c:ℂ):1-c*(t/x)=(x-c*t)/x:=by field_simp
  have b(c:ℂ):c-t/x=(c*x-t)/x:=by field_simp
  unfold scattering numer denom numEdge denEdge
  rw [a,a,b,b,div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_ne_zero nx nx)]
  ring

theorem regular_edges {N:ℕ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(r:regularFour Y z)(i j:Fin N):
    denEdge Y (z (low i)) (z (high j))≠0:=by
  let x:=z (low i);let t:=z (high j)
  have e(c:ℂ):c*x-t=(c-t/x)*x:=by dsimp [x];field_simp [nz]
  have h: (Y 0-t/x)*(Y 1-t/x)≠0:=(r i j).2
  have T:=mul_ne_zero_iff.mp h
  change (Y 0*x-t)*(Y 1*x-t)≠0;rw [e,e]
  exact mul_ne_zero (mul_ne_zero T.1 (nz _)) (mul_ne_zero T.2 (nz _))

theorem cleared_eval {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N)(u:Cartan N):
    eval z (fieldRow N k τ Y u)=node τ u*z u^k*edgeArm (numEdge Y) z u-
      edgeArm (denEdge Y) z u:=by
  cases u <;>simp [fieldRow,arm,numP,denP,xp,yp,numEdge,denEdge,node,edgeArm,low,high,mul_assoc]

theorem row_fraction {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N)(nz:∀u,z u≠0)(u:Cartan N):
    fourRows k τ Y z u=node τ u*z u^k*
      (edgeArm (numEdge Y) z u/edgeArm (denEdge Y) z u):=by
  cases u <;>simp [fourRows,edgeArm,node,edge_fraction Y (nz _),prod_div_distrib,low,high,mul_assoc]

theorem pole_arm_ne {N:ℕ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(r:regularFour Y z)(u:Cartan N):
    edgeArm (denEdge Y) z u≠0:=by
  cases u <;>apply prod_ne_zero_iff.mpr <;>intro j hj <;>exact regular_edges nz r _ _

theorem physical_clearing {N:ℕ}{Y:Four}{z:Point N}(k:ℕ)(τ:ℂ)(nz:∀u,z u≠0)(r:regularFour Y z)(u:Cartan N):
    eval z (fieldRow N k τ Y u)=edgeArm (denEdge Y) z u*(fourRows k τ Y z u-1):=by
  rw [cleared_eval,row_fraction k τ Y z nz];field_simp [pole_arm_ne nz r u]

theorem genuine_cleared_iff {N:ℕ}{Y:Four}{z:Point N}(k:ℕ)(τ:ℂ)(nz:∀u,z u≠0)(r:regularFour Y z):
    (∀u,eval z (fieldRow N k τ Y u)=0) ↔ (∀u,fourRows k τ Y z u=1):=by
  simp only [physical_clearing k τ nz r,mul_eq_zero,sub_eq_zero]
  constructor
  · intro h u;exact (h u).resolve_left (pole_arm_ne nz r u)
  · intro h u;exact Or.inr (h u)

private theorem linear_degree {N:ℕ}(a b:ℂ)(i j:Fin N):
    (C a*xp i-C b*yp j).totalDegree≤1:=by
  apply (totalDegree_sub _ _).trans;apply max_le
  · simpa [xp] using totalDegree_mul (C a:Poly N) (xp i)
  · simpa [yp] using totalDegree_mul (C b:Poly N) (yp j)

theorem edge_degrees {N:ℕ}(Y:Four)(i j:Fin N):
    (numP Y i j).totalDegree≤2 ∧ (denP Y i j).totalDegree≤2:=by
  have L(c:ℂ):(xp i-C c*yp j).totalDegree≤1:=by simpa using linear_degree 1 c i j
  have R(c:ℂ):(C c*xp i-yp j).totalDegree≤1:=by simpa using linear_degree c 1 i j
  constructor
  · unfold numP;apply (totalDegree_mul _ _).trans;rw [totalDegree_C,zero_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (L _) (L _))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (R _) (R _))

theorem arm_degree {N:ℕ}(f:Fin N→Fin N→Poly N)(d:∀i j,(f i j).totalDegree≤2)(u:Cartan N):
    (arm f u).totalDegree≤2*N:=by
  cases u with
  | inl i=>exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun j _=>d i j)).trans_eq (by simp;ring))
  | inr j=>exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun i _=>d i j)).trans_eq (by simp;ring))

theorem physical_total_degree (N k:ℕ)(τ:ℂ)(Y:Four)(u:Cartan N):
    (fieldRow N k τ Y u).totalDegree≤2*N+k:=by
  have d:=arm_degree (numP Y) (fun i j=>(edge_degrees Y i j).1) u
  have e:=arm_degree (denP Y) (fun i j=>(edge_degrees Y i j).2) u
  unfold fieldRow;apply (totalDegree_sub _ _).trans;apply max_le
  · apply (totalDegree_mul _ _).trans;rw [totalDegree_C,zero_add]
    apply (totalDegree_mul _ _).trans;rw [totalDegree_X_pow];omega
  · omega

#print axioms genuine_cleared_iff
#print axioms physical_total_degree
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
