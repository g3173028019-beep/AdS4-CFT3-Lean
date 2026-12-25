import AdS4CFT3.TwistedIndependentState
import AdS4CFT3.TwistedFlavorStripPhysical
/-! # The asymmetric force matrix is the actual four-fugacity Jacobian
No row derivative is discarded off shell. At a labelled regular chamber
root the reduced dissipative determinant is the full ordinary determinant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Filter Set Chamber Chamber.Homotopy Abelian Physical
open scoped Topology
theorem exp_rows {N k:ℕ}{p:Region}{w:Point N}(h:space p w)(u:Cartan N):
    Complex.exp (logBAE p k w u)=rows k (lift p) (hol w) u:=by
  have E(i j:Fin N):Complex.exp (logChi p (dif w i j))=kernel (lift p) (hol w (high j)/hol w (low i)):=by
    rw [lift_scatter (h i j),←physical_scattering,dif,Complex.exp_sub];rfl
  cases u <;>simp only [logBAE,rows,forceRow,Complex.exp_add,Complex.exp_sum,Complex.ofReal_natCast,Complex.exp_natCast_mul,hol,E,low,high]
theorem regular_pair {p:Region}{z:ℂ}(h:window p z):reg (fug (lift p)) (Complex.exp z):=by
  apply (scattering_nz (fug_nz _)).mp;rw [←lift_scatter h];exact Complex.exp_ne_zero _
attribute [local irreducible] logChi coeff scattering in
theorem score_slope {p:Region}{z:ℂ}(h:window p z):score (fug (lift p)) (Complex.exp z)=coeff p z:=by
  have op:IsOpen {u:ℂ|window p u}:=isOpen_Ioo.preimage (by fun_prop)
  have loc:(fun u:ℂ=>scattering (fug (lift p)) (Complex.exp u))=ᶠ[𝓝 z](fun u=>Complex.exp (logChi p u)):=by
    filter_upwards [op.mem_nhds h] with u hu;exact (lift_scatter hu).symm
  have P:=scattering_deriv (regular_pair h)
  have d:HasDerivAt (fun u:ℂ=>scattering (fug (lift p)) (Complex.exp u))
      ((scattering (fug (lift p)) (Complex.exp z)*logPrime (fug (lift p)) (Complex.exp z))*Complex.exp z) z:=P.comp z (Complex.hasDerivAt_exp z)
  have eq:=d.unique ((log_deriv h).cexp.congr_of_eventuallyEq loc)
  rw [lift_scatter h] at eq
  have nz:scattering (fug (lift p)) (Complex.exp z)≠0:=(scattering_nz (fug_nz _)).mpr (regular_pair h)
  apply mul_left_cancel₀ nz;unfold score;linear_combination eq
theorem holRat {N:ℕ}(w:Point N)(i j:Fin N):hol w (high j)/hol w (low i)=Complex.exp (dif w i j):=by rw [dif,Complex.exp_sub];rfl
theorem regular_chart {N:ℕ}{p:Region}{w:Point N}(h:space p w):regularFour (fug (lift p)) (hol w):=by
  intro i j;rw [holRat];exact regular_pair (h i j)
theorem jac_chart {N k:ℕ}{p:Region}{w:Point N}(h:space p w):
    ordinaryFour k 1 (fug (lift p)) (hol w)=Matrix.diagonal (rows k (lift p) (hol w))*jMatrix k (fun i j=>coeff p (dif w i j)):=by
  have E:pairScore (fug (lift p)) (hol w)=fun i j=>coeff p (dif w i j):=by
    funext i j;unfold pairScore;rw [holRat,score_slope (h i j)]
  rw [ordinaryFour,fourRows_chart,E]
theorem actualDet {N k:ℕ}(hk:0<k){p:Region}{w:Point N}(h:space p w)(sol:∀u,rows k (lift p) (hol w) u=1):
    (ordinaryFour k 1 (fug (lift p)) (hol w)).det≠0:=by
  rw [jac_chart h,Matrix.det_mul,Matrix.det_diagonal];simp only [sol,prod_const_one,one_mul]
  exact det_ne_zero_dissipative (k:=(k:ℝ)) (by exact_mod_cast hk.ne') (fun i j=>dissipative (h i j))
theorem actualHandle {N k:ℕ}(hk:0<k){p:Region}{w:Point N}(h:space p w)(sol:∀u,rows k (lift p) (hol w) u=1)(sep:separated (hol w)):
    fourHandle k 1 (fug (lift p)) (hol w)≠0:=by
  unfold fourHandle;apply div_ne_zero _ (pow_ne_zero _ (Strip.den_nonzero (fun _=>Complex.exp_ne_zero _) sep))
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (actualDet hk h sol)))
  exact prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>Strip.matter_nonzero (fun _=>Complex.exp_ne_zero _) (regular_chart h) i j
#print axioms actualHandle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
