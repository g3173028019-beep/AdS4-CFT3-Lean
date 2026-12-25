import AdS4CFT3.M2RankTwoMoments
/-! # The full N=2, k=1 protected single trace tr(X⁴)
In the ordered null-polarization chamber the rank-two matrix entries have distinct
propagators 1±tanh(π(σ₀−σ₁)). We expand the trace as a polynomial in the four
matrix entries, contract every labeled field, and integrate with the true mirror
two-eigenvalue determinant. This is not a primary/multitrace Gram–Schmidt projection. -/
namespace AdS4CFT3.M2RankTwoWick
open M2RankTwoMoments M2PlanarGraph Real MeasureTheory
open scoped BigOperators

abbrev Profile := ℕ × List ℕ
/-- Matrix-entry labels (00,01,10,11) = (0,1,2,3). Repeated fields remain distinct slots. -/
def quartic : List Profile := [(1,[0,0,0,0]),(1,[3,3,3,3]),(4,[0,0,1,2]),(4,[0,3,1,2]),(4,[3,3,1,2]),(2,[1,1,2,2])]
def entryValue {R:Type*} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) (i:ℕ) : R :=
  match i with | 0=>A 0 0 | 1=>A 0 1 | 2=>A 1 0 | _=>A 1 1
theorem trace_four {R:Type*} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A^4)=(quartic.map (fun e=>(e.1:R)*(e.2.map (entryValue A)).prod)).sum := by
  simp [quartic,entryValue,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,show A^4=A*A*(A*A) by noncomm_ring];ring
/-- At rank two and at null polarization this single trace is already a multitrace.
Thus the exact ratios below must not be called a primitive single-particle primary OPE. -/
theorem finite_rank_trace_relation {R:Type*} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) :
    2*Matrix.trace (A^4) = Matrix.trace (A^2)^2+2*(A.trace)^2*Matrix.trace (A^2)-(A.trace)^4 := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,show A^4=A*A*(A*A) by noncomm_ring,pow_two];ring
abbrev Slot := ℕ × ℕ
abbrev Degree := ℕ × ℕ
abbrev Term := Degree × ℕ
def bump (a b:Degree) : Degree := (a.1+b.1,a.2+b.2)
/-- Exponents of 1+h and 1−h for the correctly time-oriented covariance.
Different components have zero covariance unless the indices are reversed.
Equal-time/null self-contractions vanish. -/
def colorProp (a b:Slot) : Option Degree :=
  if a.1=b.1 then none else
  match a.2,b.2 with
    | 0,0 | 3,3 => some (0,0)
    | 1,2 => some (if a.1<b.1 then (1,0) else (0,1))
    | 2,1 => some (if a.1<b.1 then (0,1) else (1,0))
    | _,_ => none
/-- All ways to choose precisely one partner; duplicates at different positions are retained. -/
def picks {α:Type*} : List α → List (α × List α)
  | []=>[]
  | a::l=>(a,l)::(picks l).map (fun r=>(r.1,a::r.2))
lemma picks_length {α:Type*} (l:List α) : (picks l).length=l.length := by induction l <;> simp [picks, *]
def labeled : ℕ → List Slot → List Degree
  | _,[]=>[(0,0)]
  | 0,_::_=>[]
  | n+1,a::l=>(picks l).flatMap (fun r=>match colorProp a r.1 with
    | none=>[] | some k=>(labeled n r.2).map (bump k))
/-- Direct scalar Wick recursion. No genus truncation and no fitted spectral polynomial. -/
noncomputable def val (h:ℝ) (k:Degree) : ℝ := (1+h)^k.1*(1-h)^k.2
noncomputable def orderedWick (h:ℝ) : ℕ → List Slot → ℝ
  | _,[]=>1
  | 0,_::_=>0
  | n+1,a::l=>((picks l).map (fun r=>match colorProp a r.1 with
    | none=>0 | some k=>val h k * orderedWick h n r.2)).sum
lemma val_bump (h:ℝ) (a b:Degree) : val h (bump a b)=val h a*val h b := by simp [val,bump,pow_add];ring
lemma sum_map_scale {α:Type*} (l:List α) (f:α→ℝ) (c:ℝ) :
    (l.map (fun x=>c*f x)).sum=c*(l.map f).sum := by induction l <;> simp [*,mul_add]
lemma sum_flat {α:Type*} (l:List α) (f:α→List ℝ) :
    (l.flatMap f).sum=(l.map (fun a=>(f a).sum)).sum := by induction l <;> simp [*]
lemma labeled_correct (h:ℝ) (n:ℕ) (l:List Slot) :
    ((labeled n l).map (val h)).sum=orderedWick h n l := by
  induction n generalizing l with
  | zero => cases l <;> simp [labeled,orderedWick,val]
  | succ n ih =>
    cases l with
    | nil => simp [labeled,orderedWick,val]
    | cons a l =>
      simp only [labeled,orderedWick,List.map_flatMap,sum_flat]
      congr 1;apply List.map_congr_left;intro r _
      cases hr:colorProp a r.1 with
      | none => simp [hr]
      | some k => simp [hr,List.map_map,Function.comp_def,val_bump,sum_map_scale,ih]
/-- Product of complete cyclic traces, expanded before the linear Wick functional. -/
def words (profile:List Profile) : List ℕ → List (ℕ × List Slot)
  | []=>[(1,[])]
  | v::vs=>profile.flatMap (fun p=>(words profile vs).map (fun r=>(p.1*r.1,(p.2.map (fun i=>(v,i)))++r.2)))
def terms (profile:List Profile) (m:ℕ) : List Term :=
  (words profile (List.range m)).flatMap fun w=>(labeled (2*m) w.2).map (fun d=>(d,w.1))
noncomputable def spec (profile:List Profile) (m:ℕ) (h:ℝ) : ℝ :=
  ((words profile (List.range m)).map fun w=>(w.1:ℝ)*orderedWick h (2*m) w.2).sum
noncomputable def evalTerms (h:ℝ) (l:List Term) := (l.map (fun t=>(t.2:ℝ)*val h t.1)).sum
lemma terms_correct (profile:List Profile) (m:ℕ) (h:ℝ) : evalTerms h (terms profile m)=spec profile m h := by
  simp only [evalTerms,terms,spec,List.map_flatMap,sum_flat]
  congr 1;apply List.map_congr_left;intro w _
  simp [List.map_map,Function.comp_def,sum_map_scale,labeled_correct]
def collect1 (d:Degree) (n:ℕ) : List Term→List Term
  | []=>[(d,n)]
  | a::l=>if a.1=d then (d,a.2+n)::l else a::collect1 d n l
def collect (l:List Term) := l.foldr (fun t s=>collect1 t.1 t.2 s) []
lemma collect1_correct (h:ℝ) (d:Degree) (n:ℕ) (l:List Term) :
    evalTerms h (collect1 d n l)=(n:ℝ)*val h d+evalTerms h l := by
  induction l with
  | nil=>simp [collect1,evalTerms]
  | cons a l ih =>
    by_cases ha:a.1=d
    · simp [collect1,ha,evalTerms,add_mul];ring
    · simp only [collect1,if_neg ha,evalTerms,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih];ring
lemma collect_correct (h:ℝ) (l:List Term) : evalTerms h (collect l)=evalTerms h l := by
  induction l with
  | nil => rfl
  | cons t l ih=> change evalTerms h (collect1 t.1 t.2 (collect l))=_;rw [collect1_correct,ih];rfl


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem full_two_table : collect (terms quartic 2)=[((2,2),16),((1,1),80),((0,0),48)] := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem full_three_table : collect (terms quartic 3)=[((2,4),64),((3,3),512),((4,2),64),((2,2),1920),
  ((1,2),1792),((2,1),1792),((1,1),2304),((0,0),3456)] := by decide +kernel
theorem full_two (h:ℝ) : spec quartic 2 h=48+80*(1-h^2)+16*(1-h^2)^2 := by
  rw [←terms_correct,←collect_correct,full_two_table];norm_num [evalTerms,val];ring
theorem full_three (h:ℝ) : spec quartic 3 h=3456+5888*(1-h^2)+2176*(1-h^2)^2+384*(1-h^2)^3 := by
  rw [←terms_correct,←collect_correct,full_three_table];norm_num [evalTerms,val];ring


noncomputable def average (f:ℝ→ℝ) :=
  (∫ z:ℝ×ℝ, density z * f (H (z.1-z.2))) / moment 0
/-- Integration against the true normalized mirror ensemble, for any cubic in the gap-sech square. -/
theorem average_cubic (f:ℝ→ℝ) (a b c d:ℝ)
    (ef:∀h,f h=a+b*(1-h^2)+c*(1-h^2)^2+d*(1-h^2)^3) :
    average f=a+b/6+3*c/40+5*d/112 := by
  have eq (z:ℝ×ℝ): density z * f (H (z.1-z.2)) =
      a*integrand 0 z+b*integrand 1 z+c*integrand 2 z+d*integrand 3 z := by
    rw [ef,show 1-H (z.1-z.2)^2=K (z.1-z.2)^2 by linarith [pit (z.1-z.2)]]
    norm_num [integrand];ring
  have i0:Integrable (fun z=>a*integrand 0 z):=(integrand_int 0).const_mul a
  have i1:Integrable (fun z=>b*integrand 1 z):=(integrand_int 1).const_mul b
  have i2:Integrable (fun z=>c*integrand 2 z):=(integrand_int 2).const_mul c
  have i3:Integrable (fun z=>d*integrand 3 z):=(integrand_int 3).const_mul d
  have i01:Integrable (fun z=>a*integrand 0 z+b*integrand 1 z):=i0.add i1
  have i012:Integrable (fun z=>a*integrand 0 z+b*integrand 1 z+c*integrand 2 z):=i01.add i2
  unfold average;simp_rw [eq]
  rw [integral_add i012 i3,integral_add i01 i2,integral_add i0 i1]
  simp_rw [integral_const_mul]
  change (a*moment 0+b*moment 1+c*moment 2+d*moment 3)/moment 0=_
  obtain ⟨m0,m1,m2,m3⟩:=first_moments
  rw [m0,m1,m2,m3];field_simp [pi_ne_zero];ring
/-- The fully averaged 2pt/3pt for the specified single trace, not an orthogonalized primary.
External flavor determinants are stripped (or set to unit magnitude); E ordered propagators
also carry the common factor (−1/(8π))^E, with E=4,6 respectively. -/
theorem finite_rank_correlators : average (spec quartic 2)=938/15 ∧ average (spec quartic 3)=484856/105 := by
  constructor
  · rw [average_cubic _ 48 80 16 0 (fun h=>by rw [full_two];ring)];norm_num
  · rw [average_cubic _ 3456 5888 2176 384 full_three];norm_num
theorem normalized_three_squared :
    (average (spec quartic 3)/(8*π)^6)^2/(average (spec quartic 2)/(8*π)^4)^3=
        440785013880/5054923741 := by
  obtain ⟨b,c⟩:=finite_rank_correlators;rw [b,c];field_simp [pi_ne_zero] <;> ring
#print axioms finite_rank_correlators
#print axioms normalized_three_squared

end AdS4CFT3.M2RankTwoWick
