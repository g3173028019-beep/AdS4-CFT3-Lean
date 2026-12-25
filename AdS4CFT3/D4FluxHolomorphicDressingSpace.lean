import AdS4CFT3.D4FluxHolomorphicSingleLetter

/-! # The exact operator space at each signed one-letter weight

The polynomial (not merely its restriction to invertible matrices)
equals a specified determinant power at nonnegative weights. At negative
weight it must vanish for a nonempty stack. In particular inverse
determinants valid on GL cannot masquerade as regular local matter
dressings. Anti-oriented bifundamentals give the opposite answer. -/
noncomputable section
namespace AdS4CFT3.D4FluxHolomorphicDressingSpace
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4FluxGNOStackBifundamental (character char_ne)
open D4FluxHolomorphicSingleLetter
def detP (n:ℕ):Poly n:=
  Matrix.det (fun i j:Fin n=>(MvPolynomial.X (i,j):Poly n))
theorem realize {n:ℕ} (A:ColorMatrix n):value (detP n) A=A.det := by
  let E:Poly n→+*ℂ:=MvPolynomial.eval (fun ij:Entry n=>A ij.1 ij.2)
  let X:Matrix (Fin n) (Fin n) (Poly n):=fun i j=>MvPolynomial.X (i,j)
  calc
    value (detP n) A=(X.map E).det:=E.map_det X
    _=A.det:=by
      apply congrArg Matrix.det
      ext i j
      change MvPolynomial.eval (fun ij:Entry n=>A ij.1 ij.2) (MvPolynomial.X (i,j))=A i j
      simp
theorem faithful {n:ℕ} {P Q:Poly n} (h:∀A:ColorMatrix n,value P A=value Q A):P=Q := by
  apply MvPolynomial.funext;intro x
  simpa only [value] using h (fun i j=>x (i,j))
theorem classify_polynomial {n p:ℕ} (F:Poly n):
    relative (p:ℤ) (value F) ↔ F=detP n^p*MvPolynomial.C (value F 1) := by
  constructor
  · intro h;apply faithful;intro A;calc
      value F A=A.det^p*value F 1:=classify F h A
      _=value (detP n^p*MvPolynomial.C (value F 1)) A:=by
        simp only [value,map_mul,map_pow,MvPolynomial.eval_C]
        rw [←realize A];rfl
  · intro h g A
    have eval_d (X:ColorMatrix n):value F X=X.det^p*value F 1:=by
      have e:=congrArg (fun W=>value W X) h
      simpa only [value,map_mul,map_pow,MvPolynomial.eval_C,←show
        MvPolynomial.eval (fun ij:Entry n=>X ij.1 ij.2) (detP n)=X.det from realize X] using e
    rw [eval_d,det_cov,mul_pow,eval_d A,zpow_natCast,mul_assoc]
theorem negative_diag {n d:ℕ} (F:Poly n) (h:relative (-(d+1:ℕ):ℤ) (value F)):
    productX n^(d+1)*onDiag F=MvPolynomial.C (value F 1) := by
  apply phase_ext;intro z
  rw [map_mul,map_pow,eval_productX,restrict_diag,MvPolynomial.eval_C,phase_test h]
  have nz:(∏i,(z i:ℂ))≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>Circle.coe_ne_zero (z i))
  simp only [_root_.zpow_neg,zpow_natCast,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul]
/-- Negative bare electric weight has no regular, nonzero holomorphic
    dressing in the opposite one-letter orientation. -/
theorem no_negative {n d:ℕ} (hn:0<n) (F:Poly n) (h:relative (-(d+1:ℕ):ℤ) (value F)):F=0 := by
  letI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  have eq:=negative_diag F h
  have c:=congrArg (MvPolynomial.eval (fun _:Fin n=>(0:ℂ))) eq
  have Z:(∏_:Fin n,(0:ℂ))=0:=Finset.prod_eq_zero (Finset.mem_univ (⟨0,hn⟩:Fin n)) rfl
  simp only [map_mul,map_pow,eval_productX,Z,zero_pow (Nat.succ_ne_zero _),zero_mul,MvPolynomial.eval_C] at c
  have prod_ne:productX n^(d+1)≠0:=by
    apply pow_ne_zero;unfold productX
    exact Finset.prod_ne_zero_iff.mpr fun i _=>MvPolynomial.X_ne_zero i
  have fz:onDiag F=0:=by
    apply (mul_eq_zero.mp _).resolve_left prod_ne
    simpa only [←c,map_zero] using eq
  apply faithful;intro A
  obtain ⟨g,v,ev⟩:=biunitary A;rw [ev,h,←restrict_diag,fz]
  simp [value]
end AdS4CFT3.D4FluxHolomorphicDressingSpace
#print axioms AdS4CFT3.D4FluxHolomorphicDressingSpace.classify_polynomial
#print axioms AdS4CFT3.D4FluxHolomorphicDressingSpace.no_negative
