import AdS4CFT3.D4FluxActualABJMChiralDiagonalFtermRestriction

/-! # Actual microscopic mesonic representative of every neutral row trace

For each balanced chiral row with #A=#B, an explicit 2×2
transport table pairs A₁,A₂ occupations with B₁,B₂
occupations. The trace of a product of the four genuine AB
matrix pairs with those powers is a microscopic gauge
invariant (both nodes cancel), and in the actual F-term
quotient its literal diagonal restriction equals the
neutral row trace. Every neutral trace generating letter
therefore has a genuine nonabelian polynomial representative,
not just an abstract diagonal monomial. This is a classical
F-flat lift; full quantum monopole/OPE statements are not made. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralMesonicTraceLift
open MvPolynomial Matrix
open D4FluxActualABJMChiralDiagonalFtermRestriction (CriticalRing Q restrictChiral actual_restrict_Q diagonalField)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight countA countB)
open D4FluxActualMultiflavorResidualRing (Row trace trace_value)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
variable {N:ℕ}
def n00 (r:Row):ℕ:=min (r 0) (r 2)
def n01 (r:Row):ℕ:=r 0-n00 r
def n10 (r:Row):ℕ:=r 2-n00 r
def n11 (r:Row):ℕ:=r 1-n10 r
theorem neutral_pairing_totals (r:Row) (h:signedWeight r=0):
    n00 r+n01 r=r 0 ∧ n10 r+n11 r=r 1 ∧
    n00 r+n10 r=r 2 ∧ n01 r+n11 r=r 3:=by
  unfold signedWeight countA countB at h
  by_cases H:r 0≤r 2
  · simp [n00,n01,n10,n11,min_eq_left H]
    omega
  · have J:r 2≤r 0:=by omega
    simp [n00,n01,n10,n11,min_eq_right J]
    omega
def mesonWord {K:Type*} [CommRing K] (Y:Fin 4→Matrix (Fin N) (Fin N) K) (r:Row):
    Matrix (Fin N) (Fin N) K:=
  (Y 0*Y 2)^n00 r*(Y 0*Y 3)^n01 r*(Y 1*Y 2)^n10 r*(Y 1*Y 3)^n11 r
def mesonOperator (N:ℕ) (r:Row):CriticalRing N:=(mesonWord (Q N) r).trace
theorem paired_value {K:Type*} [CommMonoid K] (r:Row) (h:signedWeight r=0) (x:Fin 4→K):
    (x 0*x 2)^n00 r*(x 0*x 3)^n01 r*(x 1*x 2)^n10 r*(x 1*x 3)^n11 r=
      ∏a:Fin 4,x a^r a:=by
  obtain ⟨E,F,G,H⟩:=neutral_pairing_totals r h
  rw [Fin.prod_univ_four,←E,←F,←G,←H]
  simp only [mul_pow,pow_add]
  ac_rfl
theorem mapped_pair_pow (N:ℕ) (a b:Fin 4) (n:ℕ):
    (restrictChiral N).toRingHom.mapMatrix ((Q N a*Q N b)^n)=
      diagonal (fun i=>((X (i,a):D4FluxActualDressedAlternantPieri.Polys N)*X (i,b))^n):=by
  rw [map_pow,map_mul,actual_restrict_Q,actual_restrict_Q,diagonalField,diagonalField,
    diagonal_mul_diagonal,diagonal_pow]
  rfl
theorem diagonal_word (N:ℕ) (r:Row) (h:signedWeight r=0):
    (restrictChiral N).toRingHom.mapMatrix (mesonWord (Q N) r)=
      diagonal (fun i=>∏a:Fin 4,(X (i,a):D4FluxActualDressedAlternantPieri.Polys N)^r a):=by
  unfold mesonWord
  rw [map_mul,map_mul,map_mul,mapped_pair_pow,mapped_pair_pow,mapped_pair_pow,mapped_pair_pow,
    diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  exact paired_value r h (fun a=>(X (i,a):D4FluxActualDressedAlternantPieri.Polys N))
theorem actual_mesonic_trace_lift (N:ℕ) (r:Row) (h:signedWeight r=0):
    restrictChiral N (mesonOperator N r)=trace (N:=N) r:=by
  unfold mesonOperator
  have E:(restrictChiral N) (mesonWord (Q N) r).trace=
      ((restrictChiral N).toRingHom.mapMatrix (mesonWord (Q N) r)).trace:=by simp [Matrix.trace,Matrix.diag]
  rw [E,diagonal_word N r h,trace_diagonal]
  apply MvPolynomial.funext
  intro x
  rw [map_sum,trace_value]
  simp [map_prod,map_pow,eval_X]
section Covariance
variable {K:Type*} [CommRing K]
variable (U Ui V Vi:Matrix (Fin N) (Fin N) K)
def signedGauge (Y:Fin 4→Matrix (Fin N) (Fin N) K) (a:Fin 4):Matrix (Fin N) (Fin N) K:=
  if a.val<2 then U*Y a*Vi else V*Y a*Ui
theorem pair_gauge (Y:Fin 4→Matrix (Fin N) (Fin N) K)
    (hV:Vi*V=1) (a b:Fin 4) (ha:a.val<2) (hb:¬b.val<2):
    signedGauge U Ui V Vi Y a*signedGauge U Ui V Vi Y b=U*(Y a*Y b)*Ui:=by
  rw [signedGauge,signedGauge,if_pos ha,if_neg hb]
  calc
    _=U*Y a*(Vi*V)*Y b*Ui:=by simp [Matrix.mul_assoc]
    _=_:=by rw [hV];simp [Matrix.mul_assoc]
theorem conjugate_product (hU:Ui*U=1) (A B:Matrix (Fin N) (Fin N) K):
    (U*A*Ui)*(U*B*Ui)=U*(A*B)*Ui:=by
  calc
    _=U*A*(Ui*U)*B*Ui:=by simp [Matrix.mul_assoc]
    _=_:=by rw [hU];simp [Matrix.mul_assoc]
theorem conjugate_power (hU:Ui*U=1) (hU':U*Ui=1) (A:Matrix (Fin N) (Fin N) K) (n:ℕ):
    (U*A*Ui)^n=U*A^n*Ui:=by
  induction n with
  | zero=>simp [hU']
  | succ n IH=>rw [pow_succ,IH,conjugate_product U Ui hU,←pow_succ]
theorem actual_mesonic_gauge (Y:Fin 4→Matrix (Fin N) (Fin N) K) (r:Row)
    (hU:Ui*U=1) (hU':U*Ui=1) (hV:Vi*V=1):
    (mesonWord (signedGauge U Ui V Vi Y) r).trace=(mesonWord Y r).trace:=by
  unfold mesonWord
  rw [pair_gauge U Ui V Vi Y hV 0 2 (by decide) (by decide),
    pair_gauge U Ui V Vi Y hV 0 3 (by decide) (by decide),
    pair_gauge U Ui V Vi Y hV 1 2 (by decide) (by decide),
    pair_gauge U Ui V Vi Y hV 1 3 (by decide) (by decide)]
  simp_rw [conjugate_power U Ui hU hU',conjugate_product U Ui hU]
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hU,one_mul]
end Covariance
end AdS4CFT3.D4FluxActualABJMChiralMesonicTraceLift
#print axioms AdS4CFT3.D4FluxActualABJMChiralMesonicTraceLift.actual_mesonic_trace_lift
#print axioms AdS4CFT3.D4FluxActualABJMChiralMesonicTraceLift.actual_mesonic_gauge
