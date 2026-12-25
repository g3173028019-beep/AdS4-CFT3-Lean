import AdS4CFT3.TwistedFlavorStrip
/-! # Identification with the four-flavor, off-shell ordinary Jacobian
The dissipative coefficients are identified with the actual rational
logarithmic derivative by differentiating the local exponential identity.
At a root no row multiplier is lost; chiral regularity, Weyl regularity,
and the nonzero determinant imply a nonvanishing complex genus-three weight. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Filter Set Chamber Chamber.Homotopy Abelian Physical
open scoped Topology
theorem exp_scatter {m:ℝ}{z:ℂ}(h:win m z):
    Complex.exp (pairLog m z)=scattering (fug (mass m)) (Complex.exp z):=(exp_pair h).trans (physical_scattering ..)
theorem regular_pair {m:ℝ}{z:ℂ}(h:win m z):reg (fug (mass m)) (Complex.exp z):=by
  apply (scattering_nz (fug_nz _)).mp;rw [←exp_scatter h];exact Complex.exp_ne_zero _
attribute [local irreducible] pairLog slope scattering in
theorem score_slope {m:ℝ}{z:ℂ}(h:win m z):score (fug (mass m)) (Complex.exp z)=slope m z:=by
  have op:IsOpen {u:ℂ|win m u}:=by apply IsOpen.inter (isOpen_Ioo.preimage ?_) (isOpen_Ioo.preimage ?_) <;>fun_prop
  have loc:(fun u:ℂ=>scattering (fug (mass m)) (Complex.exp u))=ᶠ[𝓝 z](fun u=>Complex.exp (pairLog m u)):=by
    filter_upwards [op.mem_nhds h] with u hu;exact (exp_scatter hu).symm
  have p:=scattering_deriv (regular_pair h)
  have d:HasDerivAt (fun u:ℂ=>scattering (fug (mass m)) (Complex.exp u))
      ((scattering (fug (mass m)) (Complex.exp z)*logPrime (fug (mass m)) (Complex.exp z))*Complex.exp z) z:=p.comp z (Complex.hasDerivAt_exp z)
  have eq:=d.unique ((pair_deriv h).cexp.congr_of_eventuallyEq loc)
  rw [exp_scatter h] at eq
  have nz:scattering (fug (mass m)) (Complex.exp z)≠0:=(scattering_nz (fug_nz _)).mpr (regular_pair h)
  apply mul_left_cancel₀ nz;unfold score;linear_combination eq
theorem holRat {N:ℕ}(w:Point N)(i j:Fin N):hol w (high j)/hol w (low i)=Complex.exp (dif w i j):=by rw [dif,Complex.exp_sub];rfl
theorem regular_chart {N:ℕ}{m:ℝ}{w:Point N}(h:space m w):regularFour (fug (mass m)) (hol w):=by
  intro i j;rw [holRat];exact regular_pair (h i j)
theorem jac_chart {N k:ℕ}{m:ℝ}{w:Point N}(h:space m w):
    ordinaryFour k 1 (fug (mass m)) (hol w)=Matrix.diagonal (rows k (mass m) (hol w))*jMatrix k (fun i j=>slope m (dif w i j)):=by
  have E:pairScore (fug (mass m)) (hol w)=fun i j=>slope m (dif w i j):=by
    funext i j;unfold pairScore;rw [holRat,score_slope (h i j)]
  rw [ordinaryFour,fourRows_chart,E]
theorem actualDet {N k:ℕ}(hk:0<k){m:ℝ}{w:Point N}(h:space m w)(sol:∀u,rows k (mass m) (hol w) u=1):
    (ordinaryFour k 1 (fug (mass m)) (hol w)).det≠0:=by
  rw [jac_chart h,Matrix.det_mul,Matrix.det_diagonal];simp only [sol,prod_const_one,one_mul]
  exact jac_regular (by exact_mod_cast hk.ne') h
theorem matter_nonzero {N:ℕ}{Y:Four}{z:Point N}(nz:∀u,z u≠0)(R:regularFour Y z)(i j:Fin N):
    fourMatter Y z i j≠0:=by
  let x:=z (low i);let y:=z (high j);have n:x≠0:=nz _
  have H:=R i j
  change (1-Y 2*(y/x))*(1-Y 3*(y/x))≠0 ∧ (Y 0-y/x)*(Y 1-y/x)≠0 at H
  have A (c:ℂ):y-c*x= -x*(c-y/x):=by field_simp [n];ring
  have B (c:ℂ):x-c*y=x*(1-c*(y/x)):=by field_simp [n]
  change (y-Y 0*x)*(y-Y 1*x)*(x-Y 2*y)*(x-Y 3*y)≠0
  rw [A,A,B,B];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n) (left_ne_zero_of_mul H.2))
    (mul_ne_zero (neg_ne_zero.mpr n) (right_ne_zero_of_mul H.2))) (mul_ne_zero n (left_ne_zero_of_mul H.1))) (mul_ne_zero n (right_ne_zero_of_mul H.1))
theorem den_nonzero {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(sep:separated z):denominator z≠0:=by
  apply mul_ne_zero
  · apply prod_ne_zero_iff.mpr;intro i _;apply pow_ne_zero;exact mul_ne_zero (nz _) (nz _)
  · apply prod_ne_zero_iff.mpr;intro i _;apply prod_ne_zero_iff.mpr;intro j _
    by_cases e:i=j
    · simp [vectorAt,e]
    · rw [vectorAt,if_neg e];apply mul_ne_zero
      · intro q;exact e (sep.1 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
      · intro q;exact e (sep.2 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
theorem actualHandle {N k:ℕ}(hk:0<k){m:ℝ}{w:Point N}(h:space m w)(sol:∀u,rows k (mass m) (hol w) u=1)(sep:separated (hol w)):
    fourHandle k 1 (fug (mass m)) (hol w)≠0:=by
  unfold fourHandle;apply div_ne_zero _ (pow_ne_zero _ (den_nonzero (fun _=>Complex.exp_ne_zero _) sep))
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (actualDet hk h sol)))
  exact prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>matter_nonzero (fun _=>Complex.exp_ne_zero _) (regular_chart h) i j
#print axioms score_slope
#print axioms actualHandle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

