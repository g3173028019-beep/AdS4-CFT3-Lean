import AdS4CFT3.M2CasimirTower
/-! # Casimir tower in the original adjoint oscillator and Fredholm determinant -/
namespace AdS4CFT3.M2CasimirObservable
noncomputable section
open Finset MeasureTheory MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2AllRankMomentMap M2FramingWick M2ColorTestAlgebra M2CasimirTower
open scoped BigOperators
variable {n:ℕ}
abbrev D (n:ℕ):=MonoidAlgebra ℝ (FreeMonoid (Adjoint n))
def m (w:List (Adjoint n)):D n:=MonoidAlgebra.of ℝ _ (FreeMonoid.ofList w)
def g (a:Adjoint n):D n:=m [a]
def inc:D n→ₐ[ℝ] E n:=MonoidAlgebra.lift ℝ (E n) _ (FreeMonoid.lift (fun a=>gen (emit a)))
def osc (z:Cfg n):D n→ₐ[ℝ] M2MatrixWard.Op n:=MonoidAlgebra.lift ℝ (M2MatrixWard.Op n) _ (FreeMonoid.lift (fun a=>M2MatrixWard.left z (original a)))
lemma inc_word (w:List (Adjoint n)):inc (m w)=mon (w.map emit):=by
  simp only [inc,m,MonoidAlgebra.lift_of,FreeMonoid.lift_apply,FreeMonoid.ofList_toList]
  induction w with
  | nil=>rfl
  | cons a w ih=>simp only [List.map_cons,List.prod_cons,ih,mon_cons]
lemma osc_word (z:Cfg n)(w:List (Adjoint n)):osc z (m w)=M2MatrixWard.wop z (w.map original):=by
  simp [osc,m,MonoidAlgebra.lift_of,FreeMonoid.lift_apply,M2MatrixWard.wop,List.map_map,Function.comp_def]
theorem interface (z:Cfg n)(B:D n):atPoint (M2AllRankColor.scale z) (val (inc B))=M2MatrixWard.vacuum (osc z B):=by
  induction B using MonoidAlgebra.induction_on with
  | of w=>
    change atPoint _ (val (inc (m w.toList)))=M2MatrixWard.vacuum (osc z (m w.toList))
    rw [inc_word,val_mon,←actual_eq,adjoint_restriction,osc_word,M2MatrixWard.vac_word]
  | add u v h k=>simp [h,k]
  | smul r u h=>simp [h]
def M (n:ℕ):Matrix (Fin n) (Fin n) (D n):=fun i j=>∑k:Fin n,
    (g ((i,k),false)*g ((k,j),true)-g ((k,j),false)*g ((i,k),true))
lemma incM (n:ℕ):(M n).map inc=AM n:=by
  ext i j;simp only [Matrix.map_apply,M,AM,map_sum,map_sub,map_mul,g,inc_word,List.map_cons,List.map_nil,gen,emit]
lemma oscM (z:Cfg n):(M n).map (osc z)=M2AllRankColor.mu z:=by
  ext i j;simp only [Matrix.map_apply,M,M2AllRankColor.mu,M2AllRankColor.O,map_sum,map_sub,map_mul,g,osc_word,
    List.map_cons,List.map_nil,M2MatrixWard.wop,List.prod_cons,List.prod_nil,mul_one,original,M2MatrixWard.M,Bool.false_eq_true,if_false,if_true]
lemma map_trace {R A:Type*}[Semiring R][Semiring A](F:R→+*A)(M:Matrix (Fin n) (Fin n) R):
    F (M.trace)=(M.map F).trace:=by simp [Matrix.trace,Matrix.diag,map_sum]
theorem conditional (m:ℕ)(z:Cfg n):atPoint (M2AllRankColor.scale z) (val ((T n m):E n))=
    M2MatrixWard.vacuum (((M2AllRankColor.mu z)^m).trace):=by
  let B:=((M n)^m).trace
  have a:inc B=((T n m):E n):=by
    change inc.toRingHom (((M n)^m).trace)=((AM n)^m).trace
    rw [map_trace inc.toRingHom,Matrix.map_pow];change (((M n).map inc)^m).trace=_;rw [incM]
  have b:osc z B=((M2AllRankColor.mu z)^m).trace:=by
    change (osc z).toRingHom (((M n)^m).trace)=_
    rw [map_trace (osc z).toRingHom,Matrix.map_pow];change (((M n).map (osc z))^m).trace=_;rw [oscM]
  rw [←a,←b];exact interface z B
/-- The numerical endpoint is the literal original normalized labeled-Wick matrix
observable at every rank and every power, not just the value of an abstract quotient. -/
theorem physical_tower (n m:ℕ):
    (∫x:Cfg n,QuantumGas.minor 1 x*M2MatrixWard.vacuum ((M2AllRankColor.mu (M2MatrixWard.coord x)^m).trace))/
      M2MatrixWard.den n=(valueZ n m:ℝ):=by
  have h:=measured n m
  change (∫x:Cfg n,QuantumGas.minor 1 x*atPoint (half x) (val ((T n m):E n)))/M2MatrixWard.den n=_ at h
  have p(x:Cfg n):M2MatrixWard.vacuum ((M2AllRankColor.mu (M2MatrixWard.coord x)^m).trace)=
    atPoint (half x) (val ((T n m):E n)):=by rw [←scale_coord,conditional]
  simpa only [p] using h
#print axioms conditional
#print axioms physical_tower
end
end AdS4CFT3.M2CasimirObservable
