import AdS4CFT3.D4FluxAllRankSignedIndexGround

/-! # A genuine saturating Fock occupation for every matched signed cocharacter

The variational lower bound is not an empty conditional statement:
placing k|m_i| undifferentiated bosons of the appropriate orientation
on every same-color diagonal produces a finite list with the exact
two-node Gauss charge at every color for all magnetic charges.
This is a bare Cartan occupation witness. The projection onto
compact residual color singlets is a distinct dressing-space result;
a bare diagonal monomial need not itself be a nonabelian invariant. -/
namespace AdS4CFT3.D4FluxSignedIndexGroundWitness
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
def direction (a:ℤ):Bool:=decide (a<0)
def localMode {N:ℕ} (m:Flux N) (i:Fin N):Mode N:=.matter i i (direction (m i)) false 0 0
def copies {N:ℕ} (k:ℕ) (m:Flux N) (i:Fin N):List (Mode N):=
  List.replicate (k*(m i).natAbs) (localMode m i)
theorem oriented_charge (k:ℕ) (a:ℤ):
    ((k*a.natAbs:ℕ):ℤ)*orientation (direction a)=k*a := by
  rw [Nat.cast_mul,Int.natCast_natAbs]
  rcases lt_or_ge a 0 with h|h
  · simp [direction,orientation,h,abs_of_neg h]
  · simp [direction,orientation,not_lt.mpr h,abs_of_nonneg h]
theorem local_charge {N:ℕ} (k:ℕ) (m:Flux N) (i c:Fin N) (b:Bool):
    total (copies k m i) b c=k*m i*unit i c := by
  cases b <;>simp only [total,copies,List.map_replicate,localMode,charge,Bool.false_eq_true,ite_false,ite_true,
    List.sum_replicate,nsmul_eq_mul,←mul_assoc,oriented_charge]
theorem local_ground {N:ℕ} (k:ℕ) (m:Flux N) (i:Fin N):
    ∀v∈copies k m i,pure m v := by
  intro v hx
  by_cases z:m i=0
  · simp [copies,z] at hx
  · have e:v=localMode m i:=(List.mem_replicate.mp hx).2
    rw [e];change scalarGround _ _ _ _ _
    rcases lt_or_gt_of_ne z with h|h
    · simp [scalarGround,direction,h,not_lt_of_gt h]
    · simp [scalarGround,direction,h,not_lt_of_gt h]
def inventory {N:ℕ} (k:ℕ) (m:Flux N) (cs:List (Fin N)):List (Mode N):=cs.flatMap (copies k m)
theorem charges {N:ℕ} (k:ℕ) (m:Flux N) (cs:List (Fin N)) (b:Bool) (c:Fin N):
    total (inventory k m cs) b c=(cs.map fun i=>k*m i*unit i c).sum := by
  induction cs with
  | nil=>simp [inventory,total]
  | cons i cs ih=>
    simp only [inventory,List.flatMap_cons,List.map_cons,List.sum_cons]
    change total (copies k m i ++ inventory k m cs) b c=_ 
    rw [show total (copies k m i ++ inventory k m cs) b c=total (copies k m i) b c+total (inventory k m cs) b c by simp [total]]
    rw [local_charge,ih]
noncomputable def witness {N:ℕ} (k:ℕ) (m:Flux N):List (Mode N):=inventory k m Finset.univ.toList
theorem balanced {N:ℕ} (k:ℕ) (m:Flux N):Gauss k m (witness k m) := by
  intro b c;rw [witness,charges,Finset.sum_map_toList];simp [unit,mul_ite]
theorem ground {N:ℕ} (k:ℕ) (m:Flux N):
    indexDegree4 m (witness k m)=2*k*(∑i,|m i|) := by
  apply (ground_iff (balanced k m)).2.mpr
  intro v h;obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h;exact local_ground k m i v hi
theorem minimum {N:ℕ} (k:ℕ) (m:Flux N):
    IsLeast {t:ℤ|∃xs:List (Mode N),Gauss k m xs ∧ indexDegree4 m xs=t} (2*k*(∑i,|m i|)) := by
  refine ⟨⟨witness k m,balanced k m,ground k m⟩,?_⟩
  rintro t ⟨xs,h,rfl⟩;exact (ground_iff h).1
end AdS4CFT3.D4FluxSignedIndexGroundWitness
#print axioms AdS4CFT3.D4FluxSignedIndexGroundWitness.minimum
