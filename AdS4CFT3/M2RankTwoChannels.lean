import AdS4CFT3.M2RankTwoNonextremal
import AdS4CFT3.MesonThreePoint
/-! # Extract individual unequal-spin integrals from the actual rank-two generator
Finite source differences make coefficient extraction and integration commute without
any analytic derivative-under-the-integral assumption. -/
namespace AdS4CFT3.M2RankTwoChannels
noncomputable section
open M2RankTwoNonextremal GaussianWickQuadratic M2RankTwoMoments M2RankTwoTower
open MeasureTheory MvPolynomial Finset
open scoped BigOperators

/-- Commuting translations iff the increments commute; we only apply this to additive
commutative source spaces. The formula itself works for arbitrary additive domains. -/
def dif {A B:Type*} [Add A] [Sub B] : List A→(A→B)→A→B
  | [],f,t=>f t
  | a::l,f,t=>dif l (fun y=>f (y+a)-f y) t
lemma dif_sub {A B:Type*} [Add A] [AddCommGroup B] (l:List A) (f g:A→B) (t:A) :
    dif l (fun x=>f x-g x) t=dif l f t-dif l g t := by
  induction l generalizing f g with
  | nil=>rfl
  | cons a l ih=>
    simp only [dif];convert ih (fun x=>f (x+a)-f x) (fun x=>g (x+a)-g x) using 2
    funext y;abel
lemma dif_lin {A B C':Type*} [Add A] [AddCommGroup B] [AddCommGroup C'] (L:B→+C') (l:List A) (f:A→B) (t:A) :
    dif l (fun x=>L (f x)) t=L (dif l f t) := by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>simpa [dif,map_sub] using ih (fun x=>f (x+a)-f x)
lemma dif_domain {A B C':Type*} [AddMonoid A] [AddMonoid B] [Sub C'] (L:A→+B) (l:List A) (f:B→C') (t:A) :
    dif l (fun x=>f (L x)) t=dif (l.map L) f (L t) := by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>simpa [dif,map_add] using ih (fun x=>f (x+L a)-f x)
lemma dif_sum {A R ι:Type*} [Add A] [CommRing R] (l:List A) (I:Finset ι) (c:ι→R) (f:ι→A→R) (t:A) :
    dif l (fun y=>∑i∈I,c i*f i y) t=∑i∈I,c i*dif l (f i) t := by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>simpa [dif,mul_sub,sum_sub_distrib] using ih (fun i x=>f i (x+a)-f i x)
lemma pow_diff {R:Type*} [CommRing R] (n:ℕ) (x a:R) :
    (x+a)^n-x^n=∑i∈range n,((n.choose i:R)*a^(n-i))*x^i := by
  rw [add_pow,sum_range_succ];simp;apply sum_congr rfl;intro i _;ring
/-- The n-th mixed finite difference of an n-th power equals n! times its actual product.
Lower degrees are annihilated. This holds in the polynomial ring of the microscopic fields. -/
theorem polar_power {R:Type*} [CommRing R] (l:List R) (n:ℕ) (le:n≤l.length) (t:R) :
    dif l (fun x=>x^n) t=if n=l.length then (n.factorial:R)*l.prod else 0 := by
  induction l generalizing n with
  | nil=>have e:n=0:=by simpa using le
         simp [e,dif]
  | cons a l ih=>
    simp only [dif,pow_diff,dif_sum]
    have sub (i:ℕ) (hi:i∈range n) : i≤l.length:=by have:=mem_range.mp hi;simp at le;omega
    by_cases hn:n=l.length+1
    · subst n;rw [sum_eq_single l.length]
      · rw [ih _ (by omega),if_pos rfl];simp [Nat.factorial_succ,Nat.choose_succ_self_right];ring
      · intro i hi hne;rw [ih i (sub i hi),if_neg hne];ring
      · simp
    · have hlt (i:ℕ) (hi:i∈range n) : i≠l.length:=by have:=mem_range.mp hi;simp at le;omega
      rw [sum_eq_zero (fun i hi=>by rw [ih i (sub i hi),if_neg (hlt i hi)];ring)]
      simp [hn]


abbrev Sources := Tri→ℝ
def setting (d:Data) (t:Sources) : Data := { d with t₀:=t 0,t₁:=t 1,t₂:=t 2 }
def site (i:Tri) : P Node := X (i,(0:Tri))^2+2*X (i,(1:Tri))*X (i,(2:Tri))
def source : Sources→+P Node where
  toFun t:=∑i,C (t i)*site i
  map_zero':=by simp
  map_add' _ _:=by simp [add_mul,sum_add_distrib]
def axis (i:Tri) : Sources := Pi.single i 1
lemma source_axis (i:Tri) : source (axis i)=site i := by
  change (∑j,C (axis i j)*site j)=site i
  rw [sum_eq_single i];simp [axis]
  · intro j _ h;simp [axis,h]
  · simp
lemma source_quad (d:Data) (t:Sources) : quad (M (setting d t))=source t := by
  rw [physical_quad];change physicalQ (setting d t)=∑i,C (t i)*site i;unfold physicalQ
  apply sum_congr rfl;intro i _;fin_cases i <;> rfl
lemma V_setting (d:Data) (t:Sources) (h:ℝ) : V (setting d t) h=V d h:=rfl
def axes (j k l:ℕ) := List.replicate j (axis 0)++List.replicate k (axis 1)++List.replicate l (axis 2)
@[simp] lemma len_axes (j k l:ℕ) : (axes j k l).length=j+k+l:=by simp [axes,Nat.add_assoc]
def mon (j k l:ℕ) : P Node := site 0^j*site 1^k*site 2^l
lemma axes_prod (j k l:ℕ) : ((axes j k l).map source).prod=mon j k l :=by simp [axes,mon,source_axis,mul_assoc]
def observed (d:Data) (j k l:ℕ) := M2RankTwoWick.average
  (fun h=>wick (V d h) (j+k+l) (mon j k l))
def evaluated (d:Data) (n:ℕ) (h:ℝ) (t:Sources) := PowerSeries.coeff n (F (setting d t) h)
lemma extraction_fixed (d:Data) (j k l:ℕ) (h:ℝ) :
    dif (axes j k l) (evaluated d (j+k+l) h) 0=wick (V d h) (j+k+l) (mon j k l) := by
  let n:=j+k+l
  let L : P Node→ₗ[ℝ]ℝ := ((n.factorial:ℝ)⁻¹) • wick (V d h) n
  have e (t:Sources) : evaluated d n h t=L ((source t)^n) := by
    simp only [evaluated,F,gaussianSeries,PowerSeries.coeff_mk,genCoeff,source_quad,V_setting,L,LinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul]
  change dif (axes j k l) (evaluated d n h) 0=_
  rw [funext e];change dif _ (fun x=>L.toAddMonoidHom ((source x)^n)) _=_
  rw [dif_lin L.toAddMonoidHom,show (fun (x:Sources)=>(source x)^n)=(fun x=>(fun a:P Node=>a^n) (source x)) from rfl,dif_domain source (axes j k l) (fun a:P Node=>a^n) 0,map_zero]
  have nl : n=((axes j k l).map source).length := by simp [n]
  rw [polar_power _ n nl.le,if_pos nl,axes_prod]
  change (n.factorial:ℝ)⁻¹*(wick (V d h) n ((n.factorial:P Node)*(mon j k l)))=_
  rw [show (n.factorial:P Node)=C (n.factorial:ℝ) by simp,wick_Cmul]
  field_simp <;> rfl
lemma evaluated_int (d:Data) (n:ℕ) (t:Sources) : integrably (fun h=>evaluated d n h t) := by
  have eq (h:ℝ) : evaluated d n h t=∑ m∈range (n+1),
      PowerSeries.coeff n (invariant (setting d t)^m)*PowerSeries.coeff m (radial (s h)) := by
    unfold evaluated;rw [fixed_generator,finite_comp];apply sum_congr rfl;intro m _;ring
  simp_rw [eq];exact (average_sum _ _ _ (fun m _=>(radial_averaged m).1)).1
lemma avg_sub {f g:ℝ→ℝ} (hf:integrably f) (hg:integrably g) :
    integrably (fun h=>f h-g h) ∧ M2RankTwoWick.average (fun h=>f h-g h)=M2RankTwoWick.average f-M2RankTwoWick.average g := by
  constructor
  · unfold integrably;simp_rw [mul_sub];exact hf.sub hg
  · unfold M2RankTwoWick.average;simp_rw [mul_sub];rw [integral_sub hf hg,sub_div]
lemma avg_dif {A':Type*} [Add A'] (xs:List A') (f:A'→ℝ→ℝ) (hf:∀x,integrably (f x)) (t:A') :
    integrably (fun h=>dif xs (fun x=>f x h) t) ∧ M2RankTwoWick.average (fun h=>dif xs (fun x=>f x h) t)=
      dif xs (fun x=>M2RankTwoWick.average (f x)) t := by
  induction xs generalizing f with
  | nil=>exact ⟨hf t,rfl⟩
  | cons a l ih=>
    have hh:=ih (fun x h=>f (x+a) h-f x h) (fun x=>(avg_sub (hf _) (hf _)).1)
    simp only [dif];refine ⟨hh.1,hh.2.trans ?_⟩;congr 1;funext x;exact (avg_sub (hf _) (hf _)).2
/-- Explicit finite polarization of the exactly integrated generator, equal to the individual
three *original* microscopic Wick insertions; no formal coefficient-matching assumption. -/
theorem individual (d:Data) (j k l:ℕ) :
    observed d j k l=dif (axes j k l) (fun t=>PowerSeries.coeff (j+k+l) (compose (setting d t) theoretical)) 0 := by
  unfold observed;simp_rw [←extraction_fixed d j k l]
  rw [(avg_dif _ (fun t h=>evaluated d (j+k+l) h t) (evaluated_int d _) _).2]
  congr 1;funext t
  have h:=congrArg (PowerSeries.coeff (j+k+l)) (exact_three_generator (setting d t))
  simpa only [actual,PowerSeries.coeff_mk,evaluated] using h


lemma dif_append {A B:Type*} [Add A] [Sub B] (l r:List A) (f:A→B) (t:A) :
    dif (l++r) f t=dif r (dif l f) t := by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>simp only [List.cons_append,dif];exact ih _
lemma mdif {A:Type*} [AddMonoid A] (L:A→+ℝ) (v:A) (n:ℕ) (f:ℝ→ℝ) (g:A→ℝ)
    (hg:∀t,g (t+v)=g t) (t:A) :
    dif (List.replicate n v) (fun x=>f (L x)*g x) t=
    dif (List.replicate n (L v)) f (L t)*g t := by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    simp only [List.replicate_succ,dif,map_add,hg,←sub_mul];exact ih (fun x=>f (x+L v)-f x)
def coord (i:Tri) : Sources→+ℝ where
  toFun x:=x i
  map_zero':=rfl
  map_add' _ _:=rfl
def mono (a b c:ℕ) (t:Sources) := t 0^a*t 1^b*t 2^c
def diffPow (j a:ℕ) (t:ℝ) := dif (List.replicate j 1) (fun x=>x^a) t
lemma diff_small {a j:ℕ} (ha:a≤j) (t:ℝ) : diffPow j a t=if a=j then (a.factorial:ℝ) else 0 := by
  simpa [diffPow] using polar_power (List.replicate j (1:ℝ)) a (by simpa using ha) t
lemma mono_extract (j k l a b c:ℕ) (t:Sources) : dif (axes j k l) (mono a b c) t=
    diffPow j a (t 0)*diffPow k b (t 1)*diffPow l c (t 2) := by
  have e₀ (t:Sources) : dif (List.replicate j (axis 0)) (mono a b c) t=diffPow j a (t 0)*(t 1^b*t 2^c) := by
    have q:=mdif (coord 0) (axis 0) j (fun x=>x^a) (fun x:Sources=>x 1^b*x 2^c) (by simp [axis,Pi.single_apply]) t
    change dif _ (fun t=>t 0^a*t 1^b*t 2^c) t=_;simpa [coord,axis,Pi.single_apply,diffPow,mul_assoc] using q
  have e₁ (t:Sources) : dif (List.replicate k (axis 1)) (fun x=>diffPow j a (x 0)*(x 1^b*x 2^c)) t=
      diffPow k b (t 1)*(diffPow j a (t 0)*t 2^c) := by
    have q:=mdif (coord 1) (axis 1) k (fun x=>x^b) (fun x:Sources=>diffPow j a (x 0)*x 2^c) (by simp [axis,Pi.single_apply]) t
    simpa [coord,axis,Pi.single_apply,diffPow,mul_assoc,mul_left_comm,mul_comm] using q
  have e₂ (t:Sources) : dif (List.replicate l (axis 2)) (fun x=>diffPow k b (x 1)*(diffPow j a (x 0)*x 2^c)) t=
      diffPow l c (t 2)*(diffPow k b (t 1)*diffPow j a (t 0)) := by
    have q:=mdif (coord 2) (axis 2) l (fun x=>x^c) (fun x:Sources=>diffPow k b (x 1)*diffPow j a (x 0)) (by simp [axis,Pi.single_apply]) t
    simpa [coord,axis,Pi.single_apply,diffPow,mul_assoc,mul_left_comm,mul_comm] using q
  unfold axes;rw [dif_append,show dif (List.replicate j (axis 0)++List.replicate k (axis 1)) (mono a b c)=dif (List.replicate k (axis 1)) (dif (List.replicate j (axis 0)) (mono a b c)) from funext (dif_append _ _ _),funext e₀,funext e₁,e₂];ring
theorem extract_homogeneous {j k l a b c:ℕ} (h:a+b+c=j+k+l) :
    dif (axes j k l) (mono a b c) 0 =
      if a=j ∧ b=k ∧ c=l then (j.factorial:ℝ)*k.factorial*l.factorial else 0 := by
  rw [mono_extract]
  split_ifs with eq
  · obtain ⟨rfl,rfl,rfl⟩:=eq;simp [diff_small (le_refl _)]
  · have ht:a<j ∨ b<k ∨ c<l:=by omega
    rcases ht with ht|ht|ht
    · rw [diff_small ht.le,if_neg ht.ne];ring
    · rw [diff_small ht.le,if_neg ht.ne];ring
    · rw [diff_small ht.le,if_neg ht.ne];ring


abbrev Counts := Fin 4→ℕ
def powers (e:Counts) : Tri→ℕ := ![e 0+e 1+e 3,e 0+e 2+e 3,e 1+e 2+e 3]
def level (e:Counts) := powers e 0+powers e 1+powers e 2
def amp (d:Data) (e:Counts) := (Nat.multinomial univ e:ℝ)*
  (4*d.a^2)^e 0*(4*d.b^2)^e 1*(4*d.c^2)^e 2*(16*d.a*d.b*d.c)^e 3
def edges (d:Data) (t:Sources) : Fin 4→PS :=
  ![cx (4*d.a^2*t 0*t 1)*xx^2,cx (4*d.b^2*t 0*t 2)*xx^2,
    cx (4*d.c^2*t 1*t 2)*xx^2,cx (16*d.a*d.b*d.c*t 0*t 1*t 2)*xx^3]
lemma edge_sum (d:Data) (t:Sources) : invariant (setting d t)=∑i,edges d t i := by
  simp [invariant,edges,setting,u,v,Fin.sum_univ_four,cx,map_ofNat];ring
lemma counted (d:Data) (t:Sources) (e:Counts) :
    (Nat.multinomial univ e:PS)*(∏i,edges d t i^e i)=
      cx (amp d e*mono (powers e 0) (powers e 1) (powers e 2) t)*xx^level e := by
  have m1:xx^(level e)=(xx^2)^(e 0)*(xx^2)^(e 1)*(xx^2)^(e 2)*(xx^3)^(e 3) := by
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add];congr 1;simp [level,powers];omega
  rw [m1]
  simp [edges,amp,mono,powers,Fin.prod_univ_four,mul_pow,pow_add,cx,map_ofNat];ring
lemma four_expansion (d:Data) (t:Sources) (n m:ℕ) :
    PowerSeries.coeff n (invariant (setting d t)^m)=∑e∈piAntidiag (univ:Finset (Fin 4)) m,
      (if level e=n then amp d e else 0)*mono (powers e 0) (powers e 1) (powers e 2) t := by
  rw [edge_sum,Finset.sum_pow_eq_sum_piAntidiag,map_sum];apply sum_congr rfl;intro e he
  rw [counted,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all [eq_comm]
def Fits (e:Counts) (j k l:ℕ) := powers e 0=j ∧ powers e 1=k ∧ powers e 2=l
instance (e:Counts) (j k l:ℕ) : Decidable (Fits e j k l):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Four nonnegative counts (three doubled edges, one oriented triangle). This finite
factorial formula gives every individual separated microscopic correlator, not just its
generating series. No spectrum or auxiliary eigenvalue integral remains. -/
theorem channel_formula (d:Data) (j k l:ℕ) : observed d j k l=
    ∑m∈range (j+k+l+1),universal m*(∑e∈piAntidiag (univ:Finset (Fin 4)) m,
      if Fits e j k l then amp d e*((j.factorial:ℝ)*k.factorial*l.factorial) else 0) := by
  rw [individual]
  simp_rw [finite_comp,theoretical,PowerSeries.coeff_mk,four_expansion]
  rw [dif_sum];apply sum_congr rfl;intro m _;congr 1
  rw [dif_sum];apply sum_congr rfl;intro e _
  by_cases he:level e=j+k+l
  · rw [if_pos he,extract_homogeneous he]
    by_cases yes:powers e 0=j ∧ powers e 1=k ∧ powers e 2=l
    · rw [if_pos yes,if_pos (show Fits e j k l from yes)]
    · rw [if_neg yes,if_neg (show ¬Fits e j k l from yes)];ring
  · have hne:¬Fits e j k l:=by rintro ⟨ha,hb,hc⟩;apply he;unfold level;rw [ha,hb,hc]
    rw [if_neg he,if_neg hne];ring
lemma fit_triangle {e:Counts} {j k l:ℕ} (h:Fits e j k l) : MesonThreePoint.Tri j k l := by
  obtain ⟨a,b,c⟩:=h;unfold MesonThreePoint.Tri;simp [powers] at a b c;omega
theorem outside_triangle {j k l:ℕ} (h:¬MesonThreePoint.Tri j k l) (d:Data) : observed d j k l=0 := by
  rw [channel_formula];apply sum_eq_zero;intro m _
  rw [sum_eq_zero (fun e _=>if_neg (fun p=>h (fit_triangle p)))];ring


/-- det(p,q)=det(q,r)=det(p,r)=1, realized e.g. by p=(1,0),q=(0,1),r=(−1,1). -/
def standard : Data := ⟨0,0,0,1,1,1⟩
def entries (p q t r:ℕ) : Counts := ![p,q,t,r]
lemma sum_counts (e:Counts) (m:ℕ) : e∈piAntidiag (univ:Finset (Fin 4)) m ↔ e 0+e 1+e 2+e 3=m := by
  simp [mem_piAntidiag,Fin.sum_univ_four,Nat.add_assoc]
lemma amp_pos (e:Counts) : 0<amp standard e :=by
  unfold amp standard;dsimp;have hp:0<(Nat.multinomial univ e:ℝ):=by exact_mod_cast Nat.multinomial_pos univ e
  positivity
lemma universal_pos (m:ℕ) : 0<universal m :=by unfold universal;positivity
/-- No accidental extra parity rule: every triangular triple, odd total degree included,
is strictly nonzero at the canonical positive polarization. -/
theorem support_iff (j k l:ℕ) : 0<observed standard j k l ↔ MesonThreePoint.Tri j k l := by
  constructor
  · intro h;by_contra hn;rw [outside_triangle hn] at h;exact lt_irrefl _ h
  · intro h
    let r:=(j+k+l)%2
    let e:=entries ((j+k-l-r)/2) ((j+l-k-r)/2) ((k+l-j-r)/2) r
    have fits:Fits e j k l:=by
      obtain ⟨h₁,h₂,h₃⟩:=h
      simp [Fits,powers,e,entries,r] <;> omega
    let m:=e 0+e 1+e 2+e 3
    have he:e∈piAntidiag (univ:Finset (Fin 4)) m:=(sum_counts e m).2 rfl
    have hm:m∈range (j+k+l+1):=by
      obtain ⟨a,b,c⟩:=fits;dsimp [powers] at a b c;simp only [mem_range];dsimp [m];omega
    rw [channel_formula];apply sum_pos'
    · intro x _;apply mul_nonneg (universal_pos _).le;apply sum_nonneg;intro u _;split_ifs
      · exact mul_nonneg (amp_pos _).le (by positivity)
      · rfl
    · refine ⟨m,hm,mul_pos (universal_pos _) (sum_pos' ?_ ?_)⟩
      · intro u _;split_ifs
        · exact mul_nonneg (amp_pos _).le (by positivity)
        · rfl
      · refine ⟨e,he,?_⟩;rw [if_pos fits];exact mul_pos (amp_pos _) (by positivity)
def marked (j:ℕ) := entries 0 j 0 1
lemma marked_iff (j:ℕ) (e:Counts) : Fits e (j+1) 1 (j+1) ↔ e=marked j := by
  constructor
  · rintro ⟨ha,hb,hc⟩;change e 0+e 1+e 3=j+1 at ha; change e 0+e 2+e 3=1 at hb; change e 1+e 2+e 3=j+1 at hc
    funext i;fin_cases i <;> simp [marked,entries] <;> omega
  · rintro rfl;simp [Fits,powers,marked,entries]
lemma marked_mem (j m:ℕ) : marked j∈piAntidiag (univ:Finset (Fin 4)) m↔j+1=m :=by
  rw [sum_counts];simp [marked,entries]
lemma marked_amp (j:ℕ) (d:Data) :
    amp d (marked j)=(j+1:ℝ)*(4*d.b^2)^j*(16*d.a*d.b*d.c) := by
  have hh:=Nat.multinomial_spec (s:=univ) (f:=marked j)
  have hn:Nat.multinomial univ (marked j)=j+1 := by
    simp [Fin.prod_univ_four,Fin.sum_univ_four,marked,entries,Nat.factorial_succ] at hh
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j)
    simpa [Nat.mul_comm,marked,entries] using hh
  unfold amp;rw [hn];simp [marked,entries]
theorem current_raw (j:ℕ) (d:Data) :
    observed d (j+1) 1 (j+1)=universal (j+1)*((j+1:ℝ)*(4*d.b^2)^j*(16*d.a*d.b*d.c)*
      (((j+1).factorial:ℝ)^2)) := by
  rw [channel_formula,sum_eq_single (j+1)]
  · congr 1;rw [sum_eq_single (marked j)]
    · rw [if_pos ((marked_iff _ _).2 rfl),marked_amp];simp [pow_two]
    · intro e _ he;exact if_neg (fun h=>he ((marked_iff _ _).1 h))
    · intro hn;exact (hn ((marked_mem _ _).2 rfl)).elim
  · intro m _ hm;rw [sum_eq_zero];ring
    intro e he;apply if_neg;intro f;rw [(marked_iff _ _).1 f] at he;exact hm ((marked_mem _ _).1 he).symm
  · simp
/-- A genuinely nonextremal unequal-spin tower j,1,j agrees with the independent
noncommutative A₁ shift-algebra trace for every j≥1. -/
theorem all_current_match (j:ℕ) :
    observed standard (j+1) 1 (j+1)/4^(2*(j+1)+1)=MesonThreePoint.coeff 0 (j+1) 1 (j+1) := by
  rw [current_raw,MesonThreePoint.current_channel,MesonExtremalOPE.interacting_norm]
  unfold universal;norm_num [standard]
  rw [show 2*(j+1)+1=(j+1)+(j+1)+1 by omega,pow_succ (4:ℝ),pow_add,pow_succ (4:ℝ)]
  field_simp <;> ring
#print axioms individual
#print axioms channel_formula
#print axioms support_iff
#print axioms all_current_match

end
end AdS4CFT3.M2RankTwoChannels
