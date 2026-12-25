import AdS4CFT3.TwistedFlavorMarkBudget
import AdS4CFT3.TwistedFlavorMarkCount
/-! # Number of angular outliers in any fixed macroscopic radial interval
Microbins have physical width one; labels carry the sign of the error.
The resulting square bound works on a saturated tail as well as the core. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def microSize (N:ℕ)(a b:ℝ):ℕ:=⌈(b-a)*Real.sqrt N⌉₊+1
theorem micro_size {N:ℕ}(hn:0<N){a b:ℝ}(ab:a≤b):
    b<a+(microSize N a b:ℝ)*(1/Real.sqrt N) ∧ (microSize N a b:ℝ)+1≤(b-a+3)*Real.sqrt N:=by
  let R:=Real.sqrt N;have rn:0<R:=Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have one:1≤R:=Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have lo:=Nat.le_ceil ((b-a)*R);have hi:=Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr ab) rn.le)
  change b<a+(microSize N a b:ℝ)*(1/R) ∧ (microSize N a b:ℝ)+1≤(b-a+3)*R
  unfold microSize;change b<a+((⌈(b-a)*R⌉₊+1:ℕ):ℝ)*(1/R) ∧ ((⌈(b-a)*R⌉₊+1:ℕ):ℝ)+1≤(b-a+3)*R
  push_cast;constructor
  · rw [one_div,←div_eq_mul_inv];have h: b-a<((⌈(b-a)*R⌉₊:ℝ)+1)/R:=(lt_div_iff₀ rn).mpr (by linarith);linarith
  · nlinarith only [hi,one]
def badMarks {N:ℕ}(a b e:ℝ)(w:Point N)(v:Fin N→ℝ)(η:ℝ):Finset (Fin N):=
  univ.filter (fun i=>position w i∈Set.Icc a b ∧ e≤|apart w i-testAng η v i|)
theorem signed_far {x y e:ℝ}(X:e≤|x|)(Y:e≤|y|)(same:decide (0≤x)=decide (0≤y)):2*e≤|x+y|:=by
  by_cases a:0≤x <;>by_cases b:0≤y
  · rw [abs_of_nonneg a] at X;rw [abs_of_nonneg b] at Y;rw [abs_of_nonneg (add_nonneg a b)];linarith
  · simp [a,b] at same
  · simp [a,b] at same
  · have l:=le_of_not_ge a;have r:=le_of_not_ge b
    rw [abs_of_nonpos l] at X;rw [abs_of_nonpos r] at Y;rw [abs_of_nonpos (add_nonpos l r)];linarith
theorem mark_count_budget {k N:ℕ}{p:Region}{η a b e d:ℝ}(hk:0<k)(hn:0<N)(ab:a≤b)(dp:0<d)
    (uniform:∀s∈Set.Icc (0:ℝ) 1,∀x∈Set.Icc (lower p) (upper p),∀y∈Set.Icc (lower p) (upper p),2*e≤|x-y|→d≤markJ p s x y)
    {w:Point N}(S:Baryonic.State p (levelTime k hk) η w){v:Fin N→ℝ}(B:∀i,volt (sortedD p η) (v i)):
    d*(((badMarks a b e w v η).card:ℝ)/(N:ℝ))^2≤(b-a+3)*(vacuumValue k p η w-probeValue k p η w v):=by
  classical
  let R:=Real.sqrt N;let M:=microSize N a b;let U:=badMarks a b e w v η;let E:=markEdge p η w v;let G:=vacuumValue k p η w-probeValue k p η w v
  have np:0<(N:ℝ):=by exact_mod_cast hn
  have rn:0<R:=Real.sqrt_pos.mpr np;have sq:R^2=(N:ℝ):=Real.sq_sqrt np.le
  let δ:=1/R;have step:0<δ:=one_div_pos.mpr rn
  let bin:=fun i=>index (M:=M) a step (position w i)
  let dx:=fun i=>apart w i-testAng η v i
  let tag:=fun (i:Fin N)=>(bin i,decide (0≤dx i))
  have sz:=micro_size (a:=a) (b:=b) hn ab
  have cover(i:Fin N)(hi:i∈U):∃j,bin i=some j:=by
    cases hj:bin i with
    |some j=>exact ⟨j,rfl⟩
    |none=>
      have bnd:=idx_outside (M:=M) (a:=a) (t:=position w i) step hj;have H:=((mem_filter.mp hi).2).1
      rcases bnd with less|big
      · exact ((not_lt.mpr H.1) less).elim
      · have lo:b<a+(M:ℝ)*δ:=sz.1;exact (not_lt_of_ge big (H.2.trans_lt lo)).elim
  have row(i:Fin N)(hi:i∈U)(j:Fin N)(hj:j∈U)(same:tag i=tag j):d≤E i j:=by
    obtain ⟨m,eq⟩:=cover i hi
    have eq':bin j=some m:=(congrArg Prod.fst same).symm.trans eq
    have L:=idx_inside (a:=a) (t:=position w i) step eq;have T:=idx_inside (a:=a) (t:=position w j) step eq'
    have near:|position w i-position w j|≤δ:=by apply abs_le.mpr;constructor <;>linarith [L.1,L.2,T.1,T.2]
    have ds:|rpart w i-rpart w j|=R*|position w i-position w j|:=by
      rw [←abs_of_pos rn,←abs_mul,mul_sub,physical_scale hn w i,physical_scale hn w j,neg_sub_neg,abs_sub_comm]
    have s:|rpart w i-rpart w j|≤1:=by rw [ds];exact (mul_le_mul_of_nonneg_left near rn.le).trans_eq (by dsimp [δ];field_simp)
    have signs:decide (0≤dx i)=decide (0≤dx j):=congrArg Prod.snd same
    have diff:=signed_far ((mem_filter.mp hi).2.2) ((mem_filter.mp hj).2.2) signs
    apply uniform _ ⟨abs_nonneg _,s⟩ _ (closed_pairs (actual_box S) i j) _ (closed_pairs (test_box B) i j)
    simpa only [show apart w i+apart w j-(testAng η v i+testAng η v j)=dx i+dx j by dsimp [dx];ring] using diff
  have nn(i j:Fin N):0≤E i j:=markEdge_nn S B i j
  have cnt:=local_count U tag E nn dp.le row
  have cr:(Fintype.card (Option (Fin M)×Bool):ℝ)=2*((M:ℝ)+1):=by simp;push_cast;ring
  rw [cr] at cnt
  have total:0≤∑i,∑j,E i j:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>nn i j))
  have mx:2*((M:ℝ)+1)≤2*((b-a+3)*R):=by linarith only [sz.2]
  have ub:=cnt.trans (mul_le_mul_of_nonneg_right mx total)
  have tail:=mul_le_mul_of_nonneg_left (mark_budget hk hn S B) (mul_nonneg (show 0≤b-a+3 by linarith) rn.le)
  change (b-a+3)*R*(2*∑i,∑j,E i j)≤(b-a+3)*R*(G*((N:ℝ)*R)) at tail
  have fin:d*(U.card:ℝ)^2≤((b-a+3)*G)*(N:ℝ)^2:=by
    calc
      _≤(b-a+3)*R*(2*∑i,∑j,E i j):=by linarith only [ub]
      _≤_:=tail.trans_eq (by rw [←sq];ring)
  change d*((U.card:ℝ)/(N:ℝ))^2≤(b-a+3)*G
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos np)];exact fin
#print axioms mark_count_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
