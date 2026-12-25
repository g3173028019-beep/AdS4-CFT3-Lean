import AdS4CFT3.D4FluxIndexModeSubdeterminants
import AdS4CFT3.D4FluxIndexPerturbativeWindow

/-! # One bifundamental orientation has no nonzero perturbative coefficient

Retain every vector root, all derivatives and fermion numerators
of one electric orientation. In the zero magnetic background the
first-node center counts the total excited matter occupation with
one fixed sign. Gauss neutrality forces this nonnegative integer
to vanish, hence all terms on a positive-energy shell have zero
Haar integral. This cleanly distinguishes color projection from
termwise deletion of charged excitations at fixed holonomy. -/
noncomputable section
namespace AdS4CFT3.D4FluxPureOrientationIndex
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxIndexModeSubdeterminants (mask determinant support)
open D4FluxNonabelianHolonomyShell (gaugeWeight)
open D4FluxIndexHaarProjection (Weight Holonomy edge atom probability char_zero)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxAbelianAllOrderFock (Local charge1 includeAtom)
def keep {n d:ℕ} (o:Bool):Modes n d→Bool
  | .inl (_,_,a)=>a.1==o
  | .inr _=>true
def count {n d:ℕ} (v:Fock n d):ℕ:=∑u:Fin n×Fin n×Local d,(v (.inl u)).val
def left {n:ℕ} (q:Weight (Color n)):ℤ:=∑i,q (false,i)
theorem matter {n d:ℕ} (i j:Fin n) (a:Local d):
    left (D4FluxNonabelianOrdinaryIndexShell.gauge (.inl (i,j,a)))= -(charge1 (includeAtom a)) := by
  simp [left,D4FluxNonabelianOrdinaryIndexShell.gauge,edge,atom,Pi.single_apply,Finset.sum_add_distrib]
theorem vector {n d:ℕ} (a:Root n):left (D4FluxNonabelianOrdinaryIndexShell.gauge (d:=d) (.inr a))=0 := by
  rcases a with ⟨⟨b,i,j⟩,h⟩;cases b <;>simp [left,D4FluxNonabelianOrdinaryIndexShell.gauge,root,edge,atom,Pi.single_apply,Finset.sum_add_distrib]
theorem sign {n d:ℕ} (o:Bool) (v:Fock n d) (K:mask (keep o) v≠0):
    left (colorCharge v)= (if o then -1 else 1)*(count v:ℤ) := by
  have E:left (colorCharge v)=∑a:Modes n d,((v a).val:ℤ)*left (D4FluxNonabelianOrdinaryIndexShell.gauge a):=by
    unfold left colorCharge;simp only [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro a _;rw [Finset.mul_sum];rfl
  rw [E,Fintype.sum_sum_type];simp only [vector,mul_zero,Finset.sum_const_zero,add_zero]
  unfold count;push_cast;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro u _;rcases u with ⟨i,j,a⟩;rw [matter]
  by_cases h:(v (.inl (i,j,a))).val=0
  · simp [h]
  · have same:a.1=o:=by simpa [keep] using support (keep o) v K (.inl (i,j,a)) h
    simp [charge1,includeAtom,same];cases o <;>simp
theorem neutral {n d:ℕ} (o:Bool) (v:Fock n d) (K:mask (keep o) v≠0) (h:gaugeWeight 0 (0:Flux n) 0 v=0):
    count v=0 := by
  have E:colorCharge v=0:=by simpa only [gaugeWeight,D4FluxIndexPerturbativeWindow.free_phase,zero_add] using h
  have H:=sign o v K;rw [E] at H;have z:left (0:Weight (Color n))=0:=by simp [left]
  rw [z] at H;cases o <;>simpa using H.symm
theorem no_matter {n d:ℕ} (v:Fock n d) (c:count v=0) (u:Fin n×Fin n×Local d):(v (.inl u)).val=0 := by
  have l:(v (.inl u)).val≤count v:=Finset.single_le_sum (f:=fun a=>(v (.inl a)).val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ u);omega
theorem unexcited {n d:ℕ} (o:Bool) (v:Fock n d) (K:mask (keep o) v≠0) (h:gaugeWeight 0 (0:Flux n) 0 v=0):
    totalCost (0:Flux n) 0 v=0 := by
  unfold totalCost;apply Finset.sum_eq_zero;intro a _
  cases a with
  | inl a=>rw [no_matter v (neutral o v K h) a,zero_mul]
  | inr a=>simp [cost]
theorem vanishes (n d:ℕ) (H:0<d) (o:Bool) (r s:ℂ):
    (∫x:Holonomy (Color n),(determinant (d:=d) (keep o) (0:Flux n) 0 r s x).coeff d ∂probability (Color n))=0 := by
  have E:=D4FluxIndexModeSubdeterminants.haar (d:=d) (keep o) 0 (0:Flux n) 0 r s
  simp only [D4FluxIndexPerturbativeWindow.free_phase,char_zero,one_mul] at E
  rw [E];apply Finset.sum_eq_zero;intro v hv;split_ifs with g
  · by_cases z:mask (keep o) v=0
    · rw [z,zero_mul]
    · have D:totalCost (0:Flux n) 0 v=d:=(Finset.mem_filter.mp hv).2
      have U:=unexcited o v z g;omega
  · rfl
end AdS4CFT3.D4FluxPureOrientationIndex
#print axioms AdS4CFT3.D4FluxPureOrientationIndex.vanishes
