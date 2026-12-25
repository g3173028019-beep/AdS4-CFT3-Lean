import AdS4CFT3.D4FluxFullIndexGroundGap

/-! # Ground support for actual finite multisets of indexed matter quanta

Each excitation retains its bifundamental tile, orientation, statistics,
and holomorphic derivative shell. We fold exact quantum numbers and
grade from the finite list rather than supposing each Fock state has
separate aggregate counter data. Flavor polarizations and Pauli
restrictions can be imposed independently: the strict exclusion is
already true in the relaxed list containing every allowed monomial. -/
namespace AdS4CFT3.D4FluxFockIndexSupport
open D4FluxRankTwoGroundTransport
open D4FluxFullIndexGroundGap
structure Mode where
  left:Fin 2
  right:Fin 2
  reverse:Bool
  fermion:Bool
  shell:ℕ
  flavor:Fin 2
  deriving DecidableEq
def one (i j:Fin 2):Matter:=if i=0 then (if j=0 then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩)
  else if j=0 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩
def flow (rev:Bool):List Mode→Matter
  | []=>zero
  | m::ms=>if m.reverse=rev then join (one m.left m.right) (flow rev ms) else flow rev ms
def fermions (ms:List Mode):ℕ:=(ms.filter (·.fermion)).length
def shells (ms:List Mode):ℕ:=(ms.map (·.shell)).sum
def letter2 (s d h:ℤ) (m:Mode):ℤ:=1+2*|lf s d h m.left-rf s d h m.right|+2*m.fermion.toNat+4*m.shell
def degree2 (s d h:ℤ) (r:RootTerms) (ms:List Mode):ℤ:=
  2*D4FluxBareCasimirCuts.epsilon (lf s d h) (rf s d h)+roots2 s d h r+(ms.map (letter2 s d h)).sum
theorem joined (s d h:ℤ) (A B:Matter):matter2 s d h (join A B)=matter2 s d h A+matter2 s d h B := by
  unfold matter2 join;ring
theorem singleton (s d h:ℤ) (i j:Fin 2):matter2 s d h (one i j)=1+2*|lf s d h i-rf s d h j| := by
  fin_cases i <;>fin_cases j <;>simp [one,matter2]
theorem graded (s d h:ℤ) (r:RootTerms) (ms:List Mode):
    degree2 s d h r ms=total2 s d h r (flow false ms) (flow true ms) (fermions ms) (shells ms) := by
  have G:(ms.map (letter2 s d h)).sum=
      matter2 s d h (flow false ms)+matter2 s d h (flow true ms)+2*fermions ms+4*shells ms:=by
    induction ms with
    | nil=>simp [fermions,shells,flow,zero,matter2]
    | cons m ms ih=>
      cases R:m.reverse <;>cases F:m.fermion <;>
        simp [flow,R,fermions,shells,F,letter2,joined,singleton,fermions,shells] at * <;>omega
  rw [degree2,total2,joined,G];ring
theorem positive (b:Bool) (ms:List Mode):physical (flow b ms) := by
  induction ms with
  | nil=>simp [flow,physical,zero]
  | cons m ms ih=>
    by_cases E:m.reverse=b
    · simp only [flow,E,if_pos];obtain ⟨a,b,c,d⟩:=ih
      have v:physical (one m.left m.right):=by unfold one;split <;>split <;>norm_num [physical]
      obtain ⟨x,y,z,w⟩:=v;exact ⟨add_nonneg x a,add_nonneg y b,add_nonneg z c,add_nonneg w d⟩
    · simpa [flow,E] using ih
def count (t:Matter):ℤ:=t.a+t.b+t.c+t.f
theorem census (b:Bool) (ms:List Mode):count (flow b ms)=((ms.filter (fun m=>m.reverse==b)).length:ℕ) := by
  induction ms with
  | nil=>simp [flow,count,zero]
  | cons m ms ih=>
    have v:count (one m.left m.right)=1:=by unfold one;split <;>split <;>rfl
    have add (A B:Matter):count (join A B)=count A+count B:=by unfold count join;ring
    by_cases E:m.reverse=b <;>simp [flow,E,add,v,ih,List.filter_cons];omega
theorem purity {k s d h:ℤ} (D:0≤d) (H:0≤h) (ms:List Mode) (r:RootTerms)
    (bal:balanced k s d h r (difference (flow false ms) (flow true ms)))
    (ground:degree2 s d h r ms=ground2 k s d h):
    ∀m∈ms,m.reverse=false ∧ m.fermion=false ∧ m.shell=0 := by
  rw [graded] at ground
  obtain ⟨back,ferm,desc,_⟩:=(ground_only D H bal (positive false ms) (positive true ms) _ _).mp ground
  have cnt:=census true ms;rw [back] at cnt
  have backnil:ms.filter (fun m=>m.reverse==true)=[]:=by
    apply List.length_eq_zero_iff.mp;change (0:ℤ)=_ at cnt;exact_mod_cast cnt.symm
  have fermnil:ms.filter (·.fermion)=[]:=List.length_eq_zero_iff.mp ferm
  intro m hm
  have R:m.reverse=false:=by
    cases e:m.reverse with
    | false=>rfl
    | true=>
      have v:m∈ms.filter (fun z=>z.reverse==true):=List.mem_filter.mpr ⟨hm,by simp [e]⟩
      rw [backnil] at v;exact False.elim (List.not_mem_nil v)
  have F:m.fermion=false:=by
    cases e:m.fermion with
    | false=>rfl
    | true=>
      have v:m∈ms.filter (·.fermion):=List.mem_filter.mpr ⟨hm,e⟩
      rw [fermnil] at v;exact False.elim (List.not_mem_nil v)
  refine ⟨R,F,?_⟩
  have le:m.shell≤(ms.map (·.shell)).sum:=List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map.mpr ⟨m,hm,rfl⟩)
  change (ms.map (·.shell)).sum=0 at desc;omega
end AdS4CFT3.D4FluxFockIndexSupport
#print axioms AdS4CFT3.D4FluxFockIndexSupport.purity
