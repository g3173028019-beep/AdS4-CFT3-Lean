import AdS4CFT3.SingletonWeights
import AdS4CFT3.FlavorCartanAction
/-! Match the oscillator's six vector labels to the *actual* six
Majorana Killing-spinor coordinates at k>2 by the three normalized
geometric Cartan two-frames. -/
noncomputable section
namespace AdS4CFT3.SingletonGeometric
open FlavorCartans BPSSquares UnitaryBPS Orthosymplectic InternalKillingBracket
open KillingSuperalgebra GravitinoClifford SingletonFermions SingletonWeights Matrix

def row (b:Bool) : Fin 2 := if b then 1 else 0
def bit (r:Fin 2) : Bool := decide (r=1)
private theorem row_bit (r:Fin 2) : row (bit r)=r := by revert r;decide
private theorem row_inj : Function.Injective row := by decide

def B (k:ℕ) : Matrix Axis (Label k 0) ℝ := fun x=>basis k x.1 (row x.2)

theorem BBt (k:ℕ) : B k*(B k).transpose=1 := by
  ext ⟨a,r⟩ ⟨b,s⟩
  change ((basis k a*(basis k b).transpose) (row r) (row s))=(1:Internal Axis) (a,r) (b,s)
  by_cases h:a=b
  · subst b;rw [orthonormal];simp [Matrix.one_apply,row_inj.eq_iff]
  · rw [orthogonal k a b h];simp [Matrix.one_apply,h]

theorem BtB (k:ℕ) (hk:2<k) : (B k).transpose*B k=1 := by
  letI:NeZero k:=⟨by omega⟩
  apply (Matrix.mul_eq_one_comm_of_card_eq Axis (Label k 0) ℝ _).mp (BBt k)
  simp [Axis,Label,N_standard,if_neg (not_le.mpr hk)]

def pick (a:A) : Matrix (Fin 2) Axis ℝ := fun r j=>if j=(a,bit r) then 1 else 0

theorem pick_B (k:ℕ) (a:A) : pick a*B k=basis k a := by
  ext r j;rw [Matrix.mul_apply];simp [pick,ite_mul,Finset.sum_ite_eq',B,row_bit]

theorem pick_plane (a:A) : (pick a).transpose*plane*pick a=(axisR a).1 := by
  ext ⟨i,r⟩ ⟨j,s⟩;rw [Matrix.mul_apply];simp only [Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply]
  cases r <;> cases s <;> by_cases hx:i=a <;> by_cases hy:j=a <;> simp [pick,axisR,plane,asR,planeZ,bit,Matrix.single_apply,hx,hy,eq_comm] <;> aesop

def eo (k:ℕ) : Odd (Label k 0)→ₗ[ℝ]Odd Axis where
  toFun Q:=Q*(B k).transpose
  map_add' _ _:=Matrix.add_mul _ _ _
  map_smul' _ _:=Matrix.smul_mul _ _ _

def ev (k:ℕ) : (Internal (Label k 0)×RMat)→ₗ[ℝ](Internal Axis×RMat) where
  toFun X:=(B k*X.1*(B k).transpose,X.2)
  map_add' X Y:=by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' t X:=by simp [Matrix.mul_smul,Matrix.smul_mul]

theorem obs_H (k:ℕ) : ev k BPSSquares.H=BPSSquares.H := by simp [ev,BPSSquares.H]
theorem obs_J (k:ℕ) : ev k BPSSquares.J=BPSSquares.J := by simp [ev,BPSSquares.J]
theorem obs_R (k:ℕ) (a:A) : ev k (R (basis k a))=axisR a := by
  change (B k*((basis k a).transpose*plane*basis k a)*(B k).transpose,0)=(_,0)
  rw [←pick_B k a,Matrix.transpose_mul]
  have h:B k*((B k).transpose*(pick a).transpose*plane*(pick a*B k))*(B k).transpose=
      (B k*(B k).transpose)*((pick a).transpose*plane*pick a)*(B k*(B k).transpose):=by simp only [Matrix.mul_assoc]
  rw [h,BBt,Matrix.one_mul,Matrix.mul_one,pick_plane];rfl

theorem preserves (k:ℕ) (hk:2<k) (Q P:Odd (Label k 0)) :
    ev k (ri Q P,ad Q P)=(ri (eo k Q) (eo k P),ad (eo k Q) (eo k P)) := by
  apply Prod.ext
  · change B k*ri Q P*(B k).transpose=ri (Q*(B k).transpose) (P*(B k).transpose)
    simp only [ri,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  · change ad Q P=ad (Q*(B k).transpose) (P*(B k).transpose)
    have e (X Y:Odd (Label k 0)) : (X*(B k).transpose)*(Y*(B k).transpose).transpose=X*Y.transpose := by
      rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc (B k).transpose,BtB k hk,Matrix.one_mul]
    unfold ad;rw [e,e]

/-- Pull a unitary core back through the actual isometric odd/even
identification. It therefore applies to concrete singleton and tensor
models without positing an arbitrary match of R-charges. -/
def pull {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k:ℕ) (hk:2<k)
    (π:Core Axis V) : Core (Label k 0) V where
  even:=π.even.comp (ev k)
  odd:=π.odd.comp (eo k)
  symmetric:=fun Q u v=>π.symmetric _ _ _
  square:=by intro Q;change π.even (ev k (ri Q Q,ad Q Q))=_;rw [preserves k hk,π.square];rfl

end AdS4CFT3.SingletonGeometric
#print axioms AdS4CFT3.SingletonGeometric.pull
#print axioms AdS4CFT3.SingletonGeometric.obs_R
