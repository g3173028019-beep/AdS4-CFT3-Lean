import AdS4CFT3.MellinChargeFactoredPoles
import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Certified interpolation of rational expressions on a regular charge ray

The polynomial degree budget, all potential exceptional poles, and a
finite exact replay are separate inputs. When the replay contains enough
distinct rational nodes it proves a universal identity at *every* charge
above the retained poles, not only eventual equality on the odd lattice.
-/
namespace AdS4CFT3.MellinChargeRayCertificate
open Polynomial Finset
open MellinChargeFactoredPoles

instance : Mul Mono:=⟨Mono.mul⟩
instance : Div Mono:=⟨fun a b=>a.mul b.inv⟩
instance : Pow Mono ℕ:=⟨Mono.pow⟩
@[simp] theorem mono_mul (a b:Mono) (p:ℚ):(a*b).at p=a.at p*b.at p:=Mono.mul_at ..
@[simp] theorem mono_div (a b:Mono) (p:ℚ):(a/b).at p=a.at p/b.at p:=by
  change (a.mul b.inv).at p=_;simp [div_eq_mul_inv]
@[simp] theorem mono_pow (a:Mono) (k:ℕ) (p:ℚ):(a^k).at p=(a.at p)^k:=Mono.pow_at ..

structure Affine where
  slope:ℚ
  shift:ℚ
deriving Inhabited
def Affine.at (a:Affine) (p:ℚ):ℚ:=a.slope*p+a.shift
def c (q:ℚ):Affine:=⟨0,q⟩
def z:Affine:=⟨1,0⟩
instance : Add Affine:=⟨fun a b=>⟨a.slope+b.slope,a.shift+b.shift⟩⟩
instance : Sub Affine:=⟨fun a b=>⟨a.slope-b.slope,a.shift-b.shift⟩⟩
def twice (a:Affine):Affine:=a+a
def halve (a:Affine):Affine:=⟨a.slope/2,a.shift/2⟩
def factor (a:Affine):Mono:=Mono.line a.slope a.shift
def const:=Mono.const
def rise (a:Affine):ℕ→Mono
  | 0=>const 1
  | k+1=>factor (a+c k)*rise a k

@[simp] theorem c_at (q p:ℚ):(c q).at p=q:=by simp [Affine.at,c]
@[simp] theorem z_at (p:ℚ):z.at p=p:=by simp [Affine.at,z]
@[simp] theorem add_at (a b:Affine) (p:ℚ):(a+b).at p=a.at p+b.at p:=by
  change (a.slope+b.slope)*p+(a.shift+b.shift)=_;unfold Affine.at;ring
@[simp] theorem sub_at (a b:Affine) (p:ℚ):(a-b).at p=a.at p-b.at p:=by
  change (a.slope-b.slope)*p+(a.shift-b.shift)=_;unfold Affine.at;ring
@[simp] theorem twice_at (a:Affine) (p:ℚ):(twice a).at p=2*a.at p:=by simp [twice,two_mul]
@[simp] theorem half_at (a:Affine) (p:ℚ):(halve a).at p=a.at p/2:=by unfold halve Affine.at;ring
@[simp] theorem factor_at (a:Affine) (p:ℚ):(factor a).at p=a.at p:=Mono.line_at ..
@[simp] theorem const_at (q p:ℚ):(const q).at p=q:=Mono.const_at ..
@[simp] theorem rise_at (a:Affine) (k:ℕ) (p:ℚ):(rise a k).at p=
    MellinOddKKCompositionQuadrature.poch (a.at p) k:=by
  induction k with
  | zero=>simp [rise,MellinOddKKCompositionQuadrature.poch]
  | succ k ih=>simp [rise,ih,MellinOddKKCompositionQuadrature.poch]

def times (a b:Sheet):Sheet where
  den:=a.den+b.den
  cap:=a.cap+b.cap
  threshold:=max a.threshold b.threshold
  value:=fun p=>a.value p*b.value p
  witness:=by
    obtain ⟨f,hf,ef⟩:=a.witness
    obtain ⟨g,hg,eg⟩:=b.witness
    refine ⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),?_⟩
    intro p hp
    rw [eval_mul,on_add,ef p ((le_max_left ..).trans_lt hp),eg p ((le_max_right ..).trans_lt hp)]
    ring

def minus (a b:Sheet):Sheet:=a.plus (b.weight (const (-1)))
def sum (f:ℕ→Sheet):ℕ→Sheet
  | 0=>scalar 0
  | n+1=>(sum f n).plus (f n)

@[simp] theorem times_val (a b:Sheet) (p:ℚ):(times a b).value p=a.value p*b.value p:=rfl
@[simp] theorem minus_val (a b:Sheet) (p:ℚ):(minus a b).value p=a.value p-b.value p:=by
  simp [minus,sub_eq_add_neg]
@[simp] theorem sum_value (f:ℕ→Sheet) (n:ℕ) (p:ℚ):
    (sum f n).value p=∑j∈range n,(f j).value p:=by
  induction n with
  | zero=>simp [sum,scalar]
  | succ n ih=>simp [sum,ih,Finset.sum_range_succ]

/-- Outside this stated threshold every generic numerator witness gives
the actual numerical value, including the original totalized divisions. -/
def boundary (s:Sheet):ℚ:=max s.threshold (last s.den)

theorem zero_from_samples (s:Sheet) (S:Finset ℚ) (more:s.cap<S.card)
    (data:∀p∈S,s.threshold<p ∧ s.value p=0) :
    ∀p,boundary s<p→s.value p=0 := by
  obtain ⟨f,hf,eq⟩:=s.witness
  have vanish:f=0:=by
    by_contra hn
    have inclusion:S.val⊆f.roots:=by
      intro p hp
      obtain ⟨reg,zero⟩:=data p hp
      apply (Polynomial.mem_roots hn).mpr
      change f.eval p=0;rw [eq p reg,zero,zero_mul]
    have d:=Polynomial.card_le_degree_of_subset_roots inclusion
    exact (not_le_of_gt more) (d.trans hf)
  intro p hp
  have h:=eq p ((le_max_left ..).trans_lt hp)
  rw [vanish,eval_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (no_zero ((le_max_right ..).trans_lt hp))

def nodes (n:ℕ):Finset ℚ:=(range n).image (fun i:ℕ=>(i:ℚ)+2)
theorem nodes_card (n:ℕ):(nodes n).card=n:=by
  unfold nodes;rw [card_image_of_injective,card_range]
  intro i j eq;exact_mod_cast add_right_cancel eq

theorem certify (s:Sheet) (regular:boundary s≤1) (n:ℕ) (more:s.cap<n)
    (replay:∀i:Fin n,s.value ((i.val:ℚ)+2)=0) :
    ∀p:ℚ,1<p→s.value p=0 := by
  have H:=zero_from_samples s (nodes n) (by rwa [nodes_card])
  apply fun p hp=>H ?_ p (regular.trans_lt hp)
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  exact ⟨((le_max_left ..).trans regular).trans_lt (by linarith [(Nat.cast_nonneg i:0≤(i:ℚ))]),
    replay ⟨i,mem_range.mp hi⟩⟩

#print axioms certify
end AdS4CFT3.MellinChargeRayCertificate
