import AdS4CFT3.D4FluxAllRankIndexLetterBound

/-! # Sharp ground support for arbitrary signed matched monopole flux

The charge at *each* color and each gauge node is computed from the
actual localization letters. Balance includes oriented vector
roots, whose total Cartan charge vanishes but which cannot simply
be discarded color by color. Contracting these equalities with the
signed color potential proves the sharp lower bound
x^{(k/2) sum_i |m_i|} and characterizes every allowed lowest-order
monomial. No large-N chamber, strict positivity, or nonzero total
topological charge is necessary. Equal-color roots at the bottom
are retained for the unbroken nonabelian Haar projection. -/
namespace AdS4CFT3.D4FluxAllRankSignedIndexGround
open D4FluxAllRankIndexLetterBound
abbrev Flux (N:ℕ):=Fin N→ℤ
def unit {N:ℕ} (i j:Fin N):ℤ:=if i=j then 1 else 0
def charge {N:ℕ} (x:Mode N) (node:Bool) (c:Fin N):ℤ:=match x with
  | .matter i j r _ _ _=>orientation r*unit (if node then j else i) c
  | .vector b i j=>if node=b then unit i c-unit j c else 0
def total {N:ℕ} (xs:List (Mode N)) (node:Bool) (c:Fin N):ℤ:=(xs.map (fun x=>charge x node c)).sum
def Gauss {N:ℕ} (k:ℤ) (m:Flux N) (xs:List (Mode N)):Prop:=∀node c,total xs node c=k*m c
def potential {N:ℕ} (m:Flux N) (q:Bool→Fin N→ℤ):ℤ:=(∑i,sign (m i)*q false i)+(∑i,sign (m i)*q true i)
theorem test_unit {N:ℕ} (v:Flux N) (i:Fin N):(∑c,v c*unit i c)=v i := by simp [unit,mul_ite]
theorem contract {N:ℕ} (m:Flux N) (x:Mode N):potential m (charge x)=score m x := by
  cases x with
  | matter i j r f s b=>
    simp [potential,charge,score,matterScore,mul_left_comm,←Finset.mul_sum,test_unit,mul_add]
  | vector b i j=>
    cases b <;>simp [potential,charge,score,vectorScore,mul_sub,Finset.sum_sub_distrib,test_unit]
theorem total_score {N:ℕ} (m:Flux N) (xs:List (Mode N)):potential m (total xs)=(xs.map (score m)).sum := by
  induction xs with
  | nil=>simp [potential,total]
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,←ih,←contract m x]
    unfold potential total
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib];ring
theorem gauss_score {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs):
    (xs.map (score m)).sum=2*k*∑i,|m i| := by
  rw [←total_score,potential]
  have e:∀i,sign (m i)*(k*m i)=k*|m i|:=fun i=>by rw [←calibrated (m i)];ring
  have bal (b:Bool) (i:Fin N):total xs b i=k*m i:=H b i
  simp only [bal,e,←Finset.mul_sum];ring
theorem supports {N:ℕ} (m:Flux N) (xs:List (Mode N)):
    (xs.map (score m)).sum≤(xs.map (degree m)).sum ∧
    ((xs.map (degree m)).sum=(xs.map (score m)).sum ↔ ∀x∈xs,pure m x) := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
    have h:=estimate m x;have j:=ih.1
    constructor
    · omega
    · constructor
      · intro eq;exact ⟨(sharp m x).mp (by omega),ih.2.mp (by omega)⟩
      · rintro ⟨a,b⟩;rw [(sharp m x).mpr a,ih.2.mpr b]
def indexDegree4 {N:ℕ} (m:Flux N) (xs:List (Mode N)):ℤ:=
  4*D4FluxBareCasimirCuts.epsilon m m+(xs.map (degree m)).sum
theorem ground_iff {N:ℕ} {k:ℤ} {m:Flux N} {xs:List (Mode N)} (H:Gauss k m xs):
    2*k*(∑i,|m i|) ≤ indexDegree4 m xs ∧ (indexDegree4 m xs=2*k*(∑i,|m i|) ↔ ∀x∈xs,pure m x) := by
  have z:D4FluxBareCasimirCuts.epsilon m m=0:=(D4FluxBareCasimirMatching.match_iff m m).mpr ⟨Equiv.refl _,fun _=>rfl⟩
  simp only [indexDegree4,z,mul_zero,zero_add,←gauss_score H];exact supports m xs
end AdS4CFT3.D4FluxAllRankSignedIndexGround
#print axioms AdS4CFT3.D4FluxAllRankSignedIndexGround.ground_iff
