import AdS4CFT3.M2PlanarGraph
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Exact finite ribbon Wick contractions of the k=1 spin-two protected operator
Each insertion is a cyclic word of four distinguishable darts. Self-contractions
vanish for a null SU(2) flavor polarization. All cross-vertex matchings are
enumerated without a factorial-sized arbitrary permutation search; no native oracle. -/
namespace AdS4CFT3.M2PlanarWick
open Finset
abbrev Pair := ℕ × ℕ
abbrev Diagram := List Pair
def crossing (i j : ℕ) := i/4≠j/4
instance (i j : ℕ) : Decidable (crossing i j) := inferInstanceAs (Decidable (_≠_))
def partner : Diagram → ℕ → ℕ
  | [], a => a
  | (x,y)::p, a => if a=x then y else if a=y then x else partner p a

/-- Canonical diagram orientation: fix the first remaining dart and select its partner. -/
def enum : ℕ → List ℕ → List Diagram
  | 0, [] => [[]]
  | 0, _::_ => []
  | _+1, [] => [[]]
  | k+1, a::l => l.flatMap (fun b=>if crossing a b then (enum k (l.erase b)).map ((a,b)::·) else [])

inductive Pairing : List ℕ → Diagram → Prop
  | nil : Pairing [] []
  | cons {x y l p} (hy:y∈l) (cross:crossing x y) (tail:Pairing (l.erase y) p) :
      Pairing (x::l) ((x,y)::p)

lemma enum_iff (k : ℕ) (l : List ℕ) (hl : l.length≤2*k) (p : Diagram) :
    p ∈ enum k l ↔ Pairing l p := by
  induction k generalizing l p with
  | zero =>
    have h:l=[]:=List.length_eq_zero_iff.mp (by omega);subst l
    constructor
    · simp [enum];rintro rfl;exact .nil
    · intro h;cases h;simp [enum]
  | succ k IH =>
    cases l with
    | nil =>
      constructor
      · simp [enum];rintro rfl;exact .nil
      · intro h;cases h;simp [enum]
    | cons x l =>
      constructor
      · rw [enum,List.mem_flatMap];rintro ⟨y,hy,hp⟩
        by_cases h:crossing x y
        · rw [if_pos h,List.mem_map] at hp;obtain ⟨q,hq,rfl⟩:=hp
          exact .cons hy h ((IH _ (by have hh:=List.length_erase_of_mem hy;simp at hl;omega) _).mp hq)
        · simpa [h] using hp
      · intro h;cases h with
        | cons hy hc hp =>
          rw [enum,List.mem_flatMap];refine ⟨_,hy,?_⟩
          rw [if_pos hc,List.mem_map];exact ⟨_,(IH _ (by have hh:=List.length_erase_of_mem hy;simp at hl;omega) _).mpr hp,rfl⟩

lemma no_repeats (k : ℕ) (l : List ℕ) (hl : l.Nodup) : (enum k l).Nodup := by
  induction k generalizing l with
  | zero => cases l <;> simp [enum]
  | succ k IH =>
    cases l with
    | nil => simp [enum]
    | cons x l =>
      simp only [enum,List.nodup_flatMap]
      constructor
      · intro i hi;by_cases h:crossing x i
        · rw [if_pos h];exact (IH _ (hl.of_cons.erase _)).map (by intro a b e;exact List.cons.inj e |>.2)
        · simp [h]
      · refine List.Pairwise.imp (fun {a b} hne=>?_) hl.of_cons
        apply List.disjoint_left.mpr
        intro p hp hq;by_cases ha:crossing x a <;> by_cases hb:crossing x b <;> simp only [ha,hb,if_true,if_false,List.mem_map,List.not_mem_nil] at hp hq
        · obtain ⟨p0,_,rfl⟩:=hp;obtain ⟨q0,_,e⟩:=hq;exact hne (Prod.mk.inj (List.cons.inj e).1).2.symm


/-- Every fixed-point-free dart involution with no pair on one trace is represented.
Thus the finite list is not just a convenient subset of the Wick pairings. -/
lemma complete_partner (k : ℕ) (l : List ℕ) (hl : l.length≤2*k) (nd : l.Nodup)
    (f : ℕ→ℕ) (inv : Function.Involutive f) (closed : ∀i∈l,f i∈l) (noSelf : ∀i∈l,crossing i (f i)) :
    ∃ p∈enum k l,∀i∈l,partner p i=f i := by
  induction k generalizing l with
  | zero =>
    have h:l=[]:=List.length_eq_zero_iff.mp (by omega);subst l;exact ⟨[],by simp [enum],by simp⟩
  | succ k IH =>
    cases l with
    | nil => exact ⟨[],by simp [enum],by simp⟩
    | cons x l =>
      have hx:=List.nodup_cons.mp nd
      let y:=f x
      have cross:=noSelf x (List.mem_cons_self)
      have neq : x≠y:=by intro e;exact cross (congrArg (·/4) e)
      have hy : y∈l:= (List.mem_cons.mp (closed x List.mem_cons_self)).resolve_left neq.symm
      have close' : ∀i∈l.erase y,f i∈l.erase y := by
        intro i hi
        have im:=List.mem_of_mem_erase hi
        have nxy:i≠x:=fun e=>hx.1 (e ▸ im)
        have iny : i≠y:=fun e=>(hx.2.not_mem_erase) (e ▸ hi)
        have fy : f i≠y:=fun e=>nxy (inv.injective e)
        have fx : f i≠x:=by intro e;apply iny;unfold y;rw [← e,inv i]
        exact (List.mem_erase_of_ne fy).2 ((List.mem_cons.mp (closed i (List.mem_cons_of_mem _ im))).resolve_left fx)
      obtain ⟨p,hp,lookup⟩:=IH (l.erase y) (by have hh:=List.length_erase_of_mem hy;simp at hl;omega)
        (hx.2.erase _) close' (fun i hi=>noSelf i (List.mem_cons_of_mem _ (List.mem_of_mem_erase hi)))
      refine ⟨(x,y)::p,?_,?_⟩
      · rw [enum,List.mem_flatMap];refine ⟨y,hy,?_⟩
        rw [if_pos cross,List.mem_map];exact ⟨p,hp,rfl⟩
      · intro i hi
        by_cases ex:i=x
        · subst i;simp [partner,y]
        · by_cases ey:i=y
          · subst i;simp [partner,neq.symm,y,inv x]
          · simp only [partner,if_neg ex,if_neg ey];exact lookup i ((List.mem_erase_of_ne ey).2 ((List.mem_cons.mp hi).resolve_left ex))


lemma outside {l p} (h : Pairing l p) (a : ℕ) (ha : a ∉ l) : partner p a=a := by
  induction h with
  | nil => rfl
  | @cons x y l p hy hc tail ih =>
    have nx : a≠x := fun e=>ha (e ▸ List.mem_cons_self)
    have ny : a≠y := fun e=>ha (List.mem_cons_of_mem _ (e ▸ hy))
    simp only [partner,if_neg nx,if_neg ny]
    exact ih (fun hm=>ha (List.mem_cons_of_mem _ (List.mem_of_mem_erase hm)))

theorem pairing_sound {l p} (h : Pairing l p) (nd : l.Nodup) :
    (∀i∈l,partner p i∈l ∧ crossing i (partner p i)) ∧ Function.Involutive (partner p) := by
  induction h with
  | nil => exact ⟨by simp,fun _=>rfl⟩
  | @cons x y l p hy hc ht ih =>
    have nh:=List.nodup_cons.mp nd
    have ne : x≠y:=fun e=>hc (congrArg (·/4) e)
    obtain ⟨cl,inv⟩:=ih (nh.2.erase _)
    have xP : partner ((x,y)::p) x=y:=by simp [partner]
    have yP : partner ((x,y)::p) y=x:=by simp [partner,ne.symm]
    have crossY : crossing y x:=Ne.symm hc
    constructor
    · intro i hi
      by_cases ex:i=x
      · subst i;rw [xP];exact ⟨List.mem_cons_of_mem _ hy,hc⟩
      by_cases ey:i=y
      · subst i;rw [yP];exact ⟨List.mem_cons_self,crossY⟩
      have he: i∈ l.erase y:=(List.mem_erase_of_ne ey).2 ((List.mem_cons.mp hi).resolve_left ex)
      obtain ⟨hrs,co⟩:=cl i he
      simp only [partner,if_neg ex,if_neg ey]
      exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase hrs),co⟩
    · intro i
      by_cases ex:i=x
      · subst i;rw [xP,yP]
      by_cases ey:i=y
      · subst i;rw [yP,xP]
      simp only [partner,if_neg ex,if_neg ey]
      by_cases he:i∈ l.erase y
      · have hi:=(cl i he).1
        have px : partner p i≠x:=fun e=>nh.1 (e ▸ List.mem_of_mem_erase hi)
        have py : partner p i≠y:=fun e=>nh.2.not_mem_erase (e ▸ hi)
        simp only [if_neg px,if_neg py,inv i]
      · rw [outside ht i he];simp [ex,ey,outside ht i he]

def seedTwo : Diagram := [(0,4),(1,7),(2,6),(3,5)]
def seedThree : Diagram := [(0,4),(1,7),(2,8),(3,11),(5,10),(6,9)]



/-- Four-cycle on the ordered darts of every single trace. -/
def rot (i : ℕ) := 4*(i/4)+(i+1)%4
def nextFace (d : Diagram) (i : ℕ) := rot (partner d i)
/-- True when no smaller dart is reached before returning to start, or in n
steps. For a permutation of n darts all possible orbit elements occur. -/
def isLeast (f : ℕ→ℕ) (i : ℕ) : ℕ→ℕ→Bool
  | 0,_ => true
  | n+1,j => if j = i then true else if j < i then false else isLeast f i n (f j)
def faces (n : ℕ) (d : Diagram) := (List.range n).countP
  (fun i => isLeast (nextFace d) i n (nextFace d i))
def diagrams (vertices : ℕ) := enum (2*vertices) (List.range (4*vertices))

def block (b : ℕ) : List Diagram :=
  (enum 5 ((List.range' 1 11).erase b)).map ((0,b)::·)

def turn (a b c i : ℕ) := 4*(i/4)+(i%4+(if i/4=0 then a else if i/4=1 then b else c))%4
def rotated (a b c : ℕ) (d : Diagram) := d.map (fun e=>(turn a b c e.1,turn a b c e.2))
def canonicalTurn (a b c : ℕ) (d : Diagram) :=
  (rotated a b c d).insertionSort (fun u v=>u.1≤v.1)
def orbit (d : Diagram) := (List.range 4).flatMap fun a=>(List.range 4).flatMap fun b=>
  (List.range 4).map fun c=>canonicalTurn a b c d
def faceStats (n : ℕ) (seed : Diagram) (d : List Diagram) :=
  let f := d.map (faces n)
  let k := if n=8 then 4 else 5
  (f.length,f.count 1,f.count 2,f.count 3,f.count 4,f.count 5,
     d.all fun p=> if faces n p=k then (orbit seed).contains p else true)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem census_two : faceStats 8 seedTwo (diagrams 2)=(24,0,20,0,4,0,true) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block_census (b : Fin 8) : faceStats 12 seedThree (block (b.val+4))=(216,72,0,136,0,8,true) := by
  fin_cases b <;> decide +kernel


abbrev Stats := ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×Bool
def join : Stats→Stats→Stats
 | (a,b,c,d,e,f,h),(u,v,w,x,y,z,j) => (a+u,b+v,c+w,d+x,e+y,f+z,h && j)
lemma stats_append (n : ℕ) (s : Diagram) (p q : List Diagram) :
    faceStats n s (p++q)=join (faceStats n s p) (faceStats n s q) := by
  simp [faceStats,join,List.count_append]
lemma three_decomp : diagrams 3=([4,5,6,7,8,9,10,11] : List ℕ).flatMap block := by rfl

lemma combine_blocks (h : ∀b:Fin 8,faceStats 12 seedThree (block (b.val+4))=(216,72,0,136,0,8,true)) :
    faceStats 12 seedThree (diagrams 3)=(1728,576,0,1088,0,64,true) := by
  have hh (i : ℕ) (hlo : 4 ≤ i) (hhi : i < 12) : faceStats 12 seedThree (block i)=(216,72,0,136,0,8,true) := by
    simpa only [Nat.sub_add_cancel hlo] using h ⟨i-4,by omega⟩
  rw [three_decomp];simp (disch := decide) only [List.flatMap_cons,List.flatMap_nil,stats_append,hh]
  rfl

theorem in_orbit_iff (d p : Diagram) : p∈orbit d ↔ ∃a<4,∃b<4,∃c<4,canonicalTurn a b c d=p := by
  simp [orbit,List.mem_flatMap,List.mem_map]

lemma planar_class {n : ℕ} {s p : Diagram} {d : List Diagram} {a b c e f g : ℕ}
    (hc : faceStats n s d=(a,b,c,e,f,g,true)) (hp : p∈d) (hf : faces n p=(if n=8 then 4 else 5)) :
    ∃i<4,∃j<4,∃k<4,canonicalTurn i j k s=p := by
  have ha:=congrArg (fun x : Stats => x.2.2.2.2.2.2) hc
  change (d.all (fun p=>if faces n p=(if n=8 then 4 else 5) then (orbit s).contains p else true))=true at ha
  have hh:=List.all_eq_true.mp ha p hp
  apply (in_orbit_iff _ _).mp;apply List.contains_iff_mem.mp
  simpa only [hf,if_true] using hh

/-- A color label attached to a matrix-index dart is constrained only by equality
along the face permutation. The modulus is inert on both actual representatives. -/
def faceStep (n : ℕ) [NeZero n] (d : Diagram) (i : Fin n) := Fin.ofNat n (nextFace d i)
abbrev Colors {n : ℕ} (f : Fin n→Fin n) (I : Type*) := {c : Fin n→I // ∀i,c (f i)=c i}
def colorEquiv {n j : ℕ} (f : Fin n→Fin n) (tag : Fin n→Fin j) (sec : Fin j→Fin n)
    (hstep : ∀i,tag (f i)=tag i) (hsec : ∀i,tag (sec i)=i)
    (hpath : ∀i,∃k,(f^[k]) i=sec (tag i)) (I : Type*) : Colors f I ≃ (Fin j→I) where
  toFun c i := c.1 (sec i)
  invFun g := ⟨g ∘ tag,fun i=>congrArg g (hstep i)⟩
  left_inv c := by
    apply Subtype.ext;funext i
    obtain ⟨k,hk⟩:=hpath i
    change c.1 (sec (tag i))=c.1 i
    rw [←hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k IH => rw [Function.iterate_succ_apply',c.2];exact IH
  right_inv g := by funext i;exact congrArg g (hsec i)

def twoTag : Fin 8→Fin 4 := ![0,2,1,3,2,0,3,1]
def threeTag : Fin 12→Fin 5 := ![0,2,1,3,2,0,4,1,3,1,4,0]
def twoRep : Fin 4→Fin 8 := ![0,2,1,3]
def threeRep : Fin 5→Fin 12 := ![0,2,1,3,6]

def freeTwo (I : Type*) : Colors (faceStep 8 seedTwo) I ≃ (Fin 4→I) :=
  colorEquiv _ twoTag twoRep (by decide +kernel) (by decide +kernel) (by
    intro i;fin_cases i <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩) I
def freeThree (I : Type*) : Colors (faceStep 12 seedThree) I ≃ (Fin 5→I) :=
  colorEquiv _ threeTag threeRep (by decide +kernel) (by decide +kernel) (by
    intro i;fin_cases i <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩) I
/-- There really are respectively four and five freely summed color indices, even
at finite rank (no distinctness requirement on labels or eigenvalues). -/
theorem free_color_factors (N : ℕ) :
    Fintype.card (Colors (faceStep 8 seedTwo) (Fin N))=N^4 ∧
    Fintype.card (Colors (faceStep 12 seedThree) (Fin N))=N^5 := by
  constructor
  · rw [Fintype.card_congr (freeTwo (Fin N))];simp
  · rw [Fintype.card_congr (freeThree (Fin N))];simp

theorem census_three : faceStats 12 seedThree (diagrams 3)=(1728,576,0,1088,0,64,true) :=
  combine_blocks block_census
/-- Euler's oriented connected ribbon rule: E=2V, and 2−2g=F−V. -/
def ribbonGenus (vertices faceNumber : ℕ) := (2+vertices-faceNumber)/2
theorem planar_ribbon_inventory :
    (faceStats 8 seedTwo (diagrams 2)=(24,0,20,0,4,0,true)) ∧
    (faceStats 12 seedThree (diagrams 3)=(1728,576,0,1088,0,64,true)) ∧
    ([4,2].map (ribbonGenus 2)=[0,1]) ∧ ([5,3,1].map (ribbonGenus 3)=[0,1,2]) :=
  ⟨census_two,census_three,rfl,rfl⟩

noncomputable section
open Real M2PlanarGraph
/-- Directed positive-time-chamber fixed-eigenvalue propagator, stripping the
common flavor determinant and −1/(8π). The first argument is the time separation,
the second the difference of the incoming/outgoing matrix color eigenvalues. -/
def localizedEdge (t x : ℝ) := exp (-t*x)*(1+tanh (π*x))
lemma localized_edge_kernel (t x : ℝ) : localizedEdge t x=exp ((π-t)*x)*K x := by
  unfold localizedEdge K
  rw [tanh_eq_sinh_div_cosh]
  have h:1+sinh (π*x)/cosh (π*x)=exp (π*x)*(cosh (π*x))⁻¹ := by
    rw [←cosh_add_sinh];field_simp [(cosh_pos _).ne'] <;> ring
  rw [h,←mul_assoc,←exp_add];congr 2;ring

def timeAt (t0 t1 t2 : ℝ) : ℕ → ℝ
 | 0 => t0 | 1 => t1 | _ => t2

def colorsTwo (x y u v : ℝ) : ℕ → ℝ
 | 0 => x | 1 => u | 2 => y | 3 => v | 4 => u | 5 => x | 6 => v | 7 => y | _ => 0

def colorsThree (x y u v w : ℝ) : ℕ → ℝ
 | 0 => x | 1 => u | 2 => y | 3 => v | 4 => u | 5 => x | 6 => w | 7 => y | 8 => v | 9 => y | 10 => w | 11 => x | _ => 0

/-- Actual full Wick-edge product before changing from dart colors to face colors. -/
def wickWeight (d : Diagram) (col time : ℕ → ℝ) :=
  (d.map (fun e => localizedEdge (time (e.1/4)-time (e.2/4)) (col e.1-col (rot e.1)))).prod

def doubleEdges (n : ℕ) (x y : ℝ) (u : Fin n → ℝ) :=
  ∏ i,K (u i-x)*K (u i-y)
lemma doubleEdges_swap (n : ℕ) (x y : ℝ) (u : Fin n→ℝ) : doubleEdges n x y u=doubleEdges n y x u := by
  simp only [doubleEdges,mul_comm]
lemma kernel_rev (x y : ℝ) : K (x-y)=K (y-x) := by
  unfold K;rw [show π*(x-y)= -(π*(y-x)) by ring,cosh_neg]

lemma weight_factor (d : Diagram) (col time : ℕ→ℝ) :
    wickWeight d col time =
      exp ((d.map (fun e => (π-(time (e.1/4)-time (e.2/4)))*(col e.1-col (rot e.1)))).sum) *
      (d.map (fun e => K (col e.1-col (rot e.1)))).prod := by
  induction d with
  | nil => simp [wickWeight]
  | cons e d IH =>
    simp only [wickWeight,List.map_cons,List.prod_cons,List.sum_cons] at *
    rw [localized_edge_kernel,IH,exp_add];ring

theorem square_weight (x y u v t0 t1 : ℝ) :
    wickWeight seedTwo (colorsTwo x y u v) (timeAt t0 t1 0) =
      doubleEdges 2 x y ![u,v] := by
  rw [weight_factor];unfold seedTwo doubleEdges
  norm_num [colorsTwo,timeAt,rot,Fin.prod_univ_succ]
  rw [show (π-(t0-t1))*(x-u)+((π-(t0-t1))*(u-y)+((π-(t0-t1))*(y-v)+(π-(t0-t1))*(v-x)))=0 by ring,exp_zero,
    kernel_rev x u,kernel_rev y v];ring

theorem triangle_weight (x y u v w t0 t1 t2 : ℝ) :
    wickWeight seedThree (colorsThree x y u v w) (timeAt t0 t1 t2) =
      exp (π*(x-y))*doubleEdges 3 x y ![u,v,w] := by
  rw [weight_factor];unfold seedThree doubleEdges
  norm_num [colorsThree,timeAt,rot,Fin.prod_univ_succ]
  congr 1
  · congr 1;ring
  · rw [kernel_rev x u,kernel_rev y v,kernel_rev x w];ring

/-- Summing the two junction colors independently, even in a *finite*
eigenvalue configuration, changes the oriented exponential to a cosh. -/
theorem sum_junctions {I : Type*} [Fintype I] (σ : I→ℝ) (u v w t0 t1 t2 : ℝ) :
    (∑ i,∑ j,wickWeight seedThree (colorsThree (σ i) (σ j) u v w) (timeAt t0 t1 t2)) =
    ∑ i,∑ j,cosh (π*(σ i-σ j))*doubleEdges 3 (σ i) (σ j) ![u,v,w] := by
  simp only [triangle_weight]
  let A : I→I→ℝ := fun i j => exp (π*(σ i-σ j))*doubleEdges 3 (σ i) (σ j) ![u,v,w]
  have he : ∀ i j,cosh (π*(σ i-σ j))*doubleEdges 3 (σ i) (σ j) ![u,v,w] = (A i j + A j i)/2 := by
    intro i j;unfold A;rw [cosh_eq,show -(π*(σ i-σ j))=π*(σ j-σ i) by ring,
      doubleEdges_swap 3 (σ j) (σ i)];ring
  simp_rw [he]
  simp only [←Finset.sum_div,Finset.sum_add_distrib]
  change (∑ i,∑ j,A i j)=((∑ i,∑ j,A i j)+(∑ j,∑ i,A i j))/2
  rw [Finset.sum_comm (f:=A)];ring

lemma turn_div (a b c i : ℕ) : turn a b c i/4=i/4 := by
  unfold turn;omega
lemma rot_div (i : ℕ) : rot i/4=i/4 := by unfold rot;omega
lemma rot_turn (a b c i : ℕ) : rot (turn a b c i)=turn a b c (rot i) := by
  simp only [rot,turn_div,turn]
  have e : (4*(i/4)+(i+1)%4)/4=i/4 := by omega
  simp only [e];split_ifs <;> omega
lemma unturn_turn (a b c i : ℕ) : turn (4-a%4) (4-b%4) (4-c%4) (turn a b c i)=i := by
  unfold turn
  have e := turn_div a b c i
  unfold turn at e;simp only [e];split_ifs <;> omega

theorem wickWeight_perm {d p : Diagram} (hp : d.Perm p) (col t : ℕ→ℝ) :
    wickWeight d col t=wickWeight p col t := (hp.map _).prod_eq

/-- Arbitrary independent cyclic changes of starting positions of the three
traces give exactly the same fixed-spectrum integrand after relabeling darts. -/
theorem cyclic_integrand (a b c : ℕ) (d : Diagram) (col t : ℕ→ℝ) :
    wickWeight (canonicalTurn a b c d) (col ∘ turn (4-a%4) (4-b%4) (4-c%4)) t =
    wickWeight d col t := by
  unfold canonicalTurn
  rw [wickWeight_perm (List.perm_insertionSort _ _)]
  unfold wickWeight rotated
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left;intro e he
  simp only [Function.comp_apply,turn_div,rot_turn,unturn_turn]


def liftColor {n : ℕ} [NeZero n] {I : Type*} (σ : I→ℝ) (g : Fin n→I) (i : ℕ) := σ (g (Fin.ofNat n i))
def matrixSum {n : ℕ} [NeZero n] (d : Diagram) {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I→ℝ) (t : ℕ→ℝ) := ∑ c : Colors (faceStep n d) I, wickWeight d (liftColor σ c.1) t
lemma two_lift {I : Type*} (σ : I→ℝ) (g : Fin 4→I) (t : ℕ→ℝ) :
  wickWeight seedTwo (liftColor σ ((freeTwo I).symm g).1) t =
  wickWeight seedTwo (colorsTwo (σ (g 0)) (σ (g 1)) (σ (g 2)) (σ (g 3))) t := by
  unfold wickWeight;apply congrArg List.prod;apply List.map_congr_left
  rintro e he;apply congrArg (localizedEdge _);simp [seedTwo] at he
  rcases he with (rfl|rfl|rfl|rfl) <;> rfl
lemma three_lift {I : Type*} (σ : I→ℝ) (g : Fin 5→I) (t : ℕ→ℝ) :
  wickWeight seedThree (liftColor σ ((freeThree I).symm g).1) t =
  wickWeight seedThree (colorsThree (σ (g 0)) (σ (g 1)) (σ (g 2)) (σ (g 3)) (σ (g 4))) t := by
  unfold wickWeight;apply congrArg List.prod;apply List.map_congr_left
  rintro e he;apply congrArg (localizedEdge _);simp [seedThree] at he
  rcases he with (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
lemma finite_square {I : Type*} [Fintype I] [DecidableEq I] (σ : I→ℝ) (t0 t1 : ℝ) :
  matrixSum (n:=8) seedTwo σ (timeAt t0 t1 0)=∑g : Fin 4→I,doubleEdges 2 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3)] := by
  unfold matrixSum;rw [←Equiv.sum_comp (freeTwo I).symm]
  simp only [two_lift,square_weight]
lemma oriented_triangle {I : Type*} [Fintype I] [DecidableEq I] (σ : I→ℝ) (t0 t1 t2 : ℝ) :
  matrixSum (n:=12) seedThree σ (timeAt t0 t1 t2)=∑g : Fin 5→I,
    exp (π*(σ (g 0)-σ (g 1)))*doubleEdges 3 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3),σ (g 4)] := by
  unfold matrixSum;rw [←Equiv.sum_comp (freeThree I).symm]
  simp only [three_lift,triangle_weight]

def swapJunctions {I : Type*} : (Fin 5→I) ≃ (Fin 5→I) := (Equiv.swap (0:Fin 5) 1).arrowCongr (Equiv.refl I)
lemma junction_swap (g : Fin 5→I) (i : Fin 5) : swapJunctions g i=g (Equiv.swap (0:Fin 5) 1 i) := rfl

theorem finite_triangle {I : Type*} [Fintype I] [DecidableEq I] (σ : I→ℝ) (t0 t1 t2 : ℝ) :
  matrixSum (n:=12) seedThree σ (timeAt t0 t1 t2)=∑g : Fin 5→I,
    cosh (π*(σ (g 0)-σ (g 1)))*doubleEdges 3 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3),σ (g 4)] := by
  rw [oriented_triangle]
  let A (g : Fin 5→I) := exp (π*(σ (g 0)-σ (g 1)))*doubleEdges 3 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3),σ (g 4)]
  have h (g : Fin 5→I) : cosh (π*(σ (g 0)-σ (g 1)))*doubleEdges 3 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3),σ (g 4)]
    = (A g + A (swapJunctions g))/2 := by
    dsimp only [A];simp only [junction_swap]
    norm_num [Equiv.swap_apply_def]
    rw [cosh_eq,show -(π*(σ (g 0)-σ (g 1)))=π*(σ (g 1)-σ (g 0)) by ring,doubleEdges_swap 3 (σ (g 1)) (σ (g 0))];ring
  simp_rw [h];rw [←Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp];change _=( (∑g,A g)+(∑g,A g))/2;ring

lemma turn_unturn (a b c i : ℕ) : turn a b c (turn (4-a%4) (4-b%4) (4-c%4) i)=i := by
  have e:=turn_div (4-a%4) (4-b%4) (4-c%4) i;unfold turn at *;simp only [e];split_ifs <;> omega
lemma turnBound {m i : ℕ} (a b c : ℕ) (h : i < 4*m) : turn a b c i < 4*m := by
  have h1:=turn_div a b c i;omega
lemma rotBound {m i : ℕ} (h : i < 4*m) : rot i < 4*m := by have hh:=rot_div i;omega
def dartPerm (m a b c : ℕ) : Equiv.Perm (Fin (4*m)) where
  toFun i := ⟨turn a b c i,turnBound a b c i.isLt⟩
  invFun i := ⟨turn (4-a%4) (4-b%4) (4-c%4) i,turnBound _ _ _ i.isLt⟩
  left_inv i := Fin.ext (unturn_turn a b c i)
  right_inv i := Fin.ext (turn_unturn a b c i)

def conjugateColors {n : ℕ} (f g : Fin n→Fin n) (e : Equiv.Perm (Fin n))
    (hc : ∀i,g (e i)=e (f i)) (I : Type*) : Colors f I ≃ Colors g I where
  toFun c := ⟨c.1 ∘ e.symm,by intro j;obtain ⟨i,rfl⟩:=e.surjective j;simp only [Function.comp_apply,hc,Equiv.symm_apply_apply,c.2]⟩
  invFun c := ⟨c.1 ∘ e,by intro j;simp only [Function.comp_apply,←hc,c.2]⟩
  left_inv c := by apply Subtype.ext;funext i;simp
  right_inv c := by apply Subtype.ext;funext i;simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma two_conjugacy (a b c : Fin 4) : ∀i,(faceStep 8 (canonicalTurn a b c seedTwo)) (dartPerm 2 a b c i)=
    dartPerm 2 a b c (faceStep 8 seedTwo i) := by decide +revert +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma three_conjugacy (a b c : Fin 4) : ∀i,(faceStep 12 (canonicalTurn a b c seedThree)) (dartPerm 3 a b c i)=
    dartPerm 3 a b c (faceStep 12 seedThree i) := by decide +revert +kernel

lemma weight_on_darts (p : Diagram) (t f g : ℕ→ℝ) {m : ℕ}
    (supp : ∀e∈p,e.1 < 4*m) (h : ∀i<4*m,f i=g i) : wickWeight p f t=wickWeight p g t := by
  unfold wickWeight;apply congrArg List.prod;apply List.map_congr_left
  intro e he;rw [h _ (supp e he),h _ (rotBound (supp e he))]

lemma turn_supported (a b c m : ℕ) (p : Diagram) (h : ∀e∈p,e.1 < 4*m) :
    ∀e∈canonicalTurn a b c p,e.1 < 4*m := by
  intro e he
  have hh := (List.perm_insertionSort _ _).mem_iff.mp he
  obtain ⟨ed,hed,rfl⟩:=List.mem_map.mp hh
  exact turnBound a b c (h ed hed)

lemma integrand_transport {m : ℕ} [NeZero (4*m)] (a b c : ℕ) (p : Diagram) (t : ℕ→ℝ)
    (h : ∀e∈p,e.1 < 4*m) (hc : ∀i,faceStep (4*m) (canonicalTurn a b c p) (dartPerm m a b c i)=
      dartPerm m a b c (faceStep (4*m) p i)) {I : Type*} (σ : I→ℝ) (g : Colors (faceStep (4*m) p) I) :
    wickWeight (canonicalTurn a b c p) (liftColor σ ((conjugateColors _ _ _ hc I g).1)) t=
    wickWeight p (liftColor σ g.1) t := by
  rw [←cyclic_integrand a b c p (liftColor σ g.1) t]
  apply weight_on_darts _ _ _ _ (turn_supported a b c m p h)
  intro i hi;unfold liftColor;apply congrArg σ;apply congrArg g.1;apply Fin.ext
  change turn (4-a%4) (4-b%4) (4-c%4) (i%(4*m))=(turn (4-a%4) (4-b%4) (4-c%4) i)%(4*m)
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (turnBound _ _ _ hi)]

lemma matrixSum_transport {m : ℕ} [NeZero (4*m)] (a b c : ℕ) (p : Diagram) (t : ℕ→ℝ)
    (h : ∀e∈p,e.1 < 4*m) (hc : ∀i,faceStep (4*m) (canonicalTurn a b c p) (dartPerm m a b c i)=
      dartPerm m a b c (faceStep (4*m) p i)) {I : Type*} [Fintype I] [DecidableEq I] (σ : I→ℝ) :
    matrixSum (n:=4*m) (canonicalTurn a b c p) σ t = matrixSum (n:=4*m) p σ t := by
  unfold matrixSum;rw [←Equiv.sum_comp (conjugateColors _ _ _ hc I)]
  apply Finset.sum_congr rfl;intro i _
  exact integrand_transport a b c p t h hc σ i

lemma count_project4 (n : ℕ) (s : Diagram) (d : List Diagram) {a b c e f g : ℕ} {h : Bool}
  (H : faceStats n s d=(a,b,c,e,f,g,h)) : ((d.map (faces n)).count 4)=f := congrArg (fun x:Stats=>x.2.2.2.2.1) H
lemma count_project5 (n : ℕ) (s : Diagram) (d : List Diagram) {a b c e f g : ℕ} {h : Bool}
  (H : faceStats n s d=(a,b,c,e,f,g,h)) : ((d.map (faces n)).count 5)=g := congrArg (fun x:Stats=>x.2.2.2.2.2.1) H
lemma constant_face_sum (n f : ℕ) (ds : List Diagram) (T : Diagram→ℝ) (v : ℝ)
    (h : ∀d∈ds,faces n d=f→T d=v) :
    ((ds.filter (fun d=>faces n d=f)).map T).sum=(((ds.map (faces n)).count f:ℕ):ℝ)*v := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have hs:=ih (fun d hd=>h d (List.mem_cons_of_mem _ hd))
    by_cases he : faces n x=f
    · simp [he,h x List.mem_cons_self he,List.count_cons,hs];ring
    · simp [he,Ne.symm he,List.count_cons,hs]

def planarSum {n : ℕ} [NeZero n] (vertices f : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I→ℝ) (t : ℕ→ℝ) :=
  (((diagrams vertices).filter fun p=>faces n p=f).map fun p=>matrixSum (n:=n) p σ t).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The entire planar finite-spectrum two/three-trace Wick sector: actual
constrained matrix-color sums for *every* planar diagram, including legitimate
coincident colors. No large-N saddle, decorrelation, or continuum law here. -/
theorem all_planar_matrix_sums {I : Type*} [Fintype I] [DecidableEq I] (σ : I→ℝ) (t0 t1 t2 : ℝ) :
    planarSum (n:=8) 2 4 σ (timeAt t0 t1 0)=
      4*(∑g:Fin 4→I,doubleEdges 2 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3)]) ∧
    planarSum (n:=12) 3 5 σ (timeAt t0 t1 t2)=
      64*(∑g:Fin 5→I,cosh (π*(σ (g 0)-σ (g 1)))*
        doubleEdges 3 (σ (g 0)) (σ (g 1)) ![σ (g 2),σ (g 3),σ (g 4)]) := by
  constructor
  · have he : ∀d∈diagrams 2,faces 8 d=4→matrixSum (n:=8) d σ (timeAt t0 t1 0)=matrixSum (n:=8) seedTwo σ (timeAt t0 t1 0) := by
      intro d hd hf
      obtain ⟨a,ha,b,hb,c,hc,rfl⟩:=planar_class census_two hd (by simpa using hf)
      exact matrixSum_transport (m:=2) a b c seedTwo _ (by simpa using List.all_eq_true.mp (by decide : seedTwo.all (fun e=>e.1 < 4*2)=true))
        (two_conjugacy ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩) σ
    have ct : ((diagrams 2).map (faces 8)).count 4=4 := count_project4 8 seedTwo (diagrams 2) census_two
    exact (constant_face_sum _ _ _ _ _ he).trans (congrArg₂ (·*·) (congrArg (fun n:ℕ=>(n:ℝ)) ct) (finite_square σ t0 t1))
  · have he : ∀d∈diagrams 3,faces 12 d=5→matrixSum (n:=12) d σ (timeAt t0 t1 t2)=matrixSum (n:=12) seedThree σ (timeAt t0 t1 t2) := by
      intro d hd hf
      obtain ⟨a,ha,b,hb,c,hc,rfl⟩:=planar_class census_three hd (by simpa using hf)
      exact matrixSum_transport (m:=3) a b c seedThree _ (by simpa using List.all_eq_true.mp (by decide : seedThree.all (fun e=>e.1 < 4*3)=true))
        (three_conjugacy ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩) σ
    have ct : ((diagrams 3).map (faces 12)).count 5=64 := count_project5 12 seedThree (diagrams 3) census_three
    exact (constant_face_sum _ _ _ _ _ he).trans (congrArg₂ (·*·) (congrArg (fun n:ℕ=>(n:ℝ)) ct) (finite_triangle σ t0 t1 t2))

end
#print axioms all_planar_matrix_sums
end AdS4CFT3.M2PlanarWick
