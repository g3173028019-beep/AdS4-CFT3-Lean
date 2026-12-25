import AdS4CFT3.MellinOddKKIntegerReplay
/-!
# Shared step-two ladders of the four ordered Mack legs

For an admissible angular composition the two exponents of the u
string sum to J; the same is true of the w string. The charge-dependent
products can be constructed once at each node rather than rebuilding
eight rising factorials in every angular monomial. All quantities in
the hot contraction are signed integers before restoring its one common
denominator. This is a direct rearrangement of the old contour; it does
not use a putative value of a new primary as a replacement for it.
-/
namespace AdS4CFT3.MellinOddKKLadderCache
open MellinOddKKIntegerAngular (ladder multinomial isum core term shell)
def tab (J : ℕ) (f : ℕ → ℤ) : Array ℤ := ((List.range (J+1)).map f).toArray
def get (a : Array ℤ) (i : ℕ) : ℤ := a[i]?.getD 0
theorem get_tab (J : ℕ) (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ J) : get (tab J f) i = f i := by
  simp only [get,tab,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (show i < J+1 by omega),
    Option.map_some,Option.getD_some]

structure Frame where
  pairU : Array ℤ
  pairW : Array ℤ
  plusV : Array ℤ
  minusV : Array ℤ

def frame (V : ℤ) (J d m : ℕ) : Frame :=
  let u := V-1
  let w := 2-V-2*(J:ℤ)
  let v := V+2*(d:ℤ)+2*(m:ℤ)
  let t := -2*(m:ℤ)
  ⟨tab J (fun k=>ladder u k*ladder u (J-k)),
   tab J (fun k=>ladder w k*ladder w (J-k)),tab J (ladder v), tab J (ladder t)⟩

def packed (F : Frame) (J r a b c e : ℕ) : ℤ :=
  (-1:ℤ)^(a+e)*get F.pairU (J-r-a-b)*get F.pairW (J-r-a-c)*
    get F.plusV a*get F.minusV b*get F.minusV c*get F.plusV e

theorem packed_eq (V : ℤ) (J d m r a b c e : ℕ) (hr : 2*r ≤ J) (h : a+b+c+e=J-2*r) :
    packed (frame V J d m) J r a b c e = core V J d m r a b c e := by
  simp only [packed,frame,core]
  rw [get_tab _ _ (show J-r-a-b≤J by omega),get_tab _ _ (show J-r-a-c≤J by omega),
    get_tab _ _ (show a≤J by omega),get_tab _ _ (show b≤J by omega),
    get_tab _ _ (show c≤J by omega),get_tab _ _ (show e≤J by omega)]
  rw [show J-(J-r-a-b)=J-r-c-e by omega,show J-(J-r-a-c)=J-r-b-e by omega]
  ring

def contract (F : Frame) (J m r : ℕ) : ℤ :=
  let M:=J-2*r
  isum (fun a=>isum (fun b=>isum (fun c=>
    (multinomial M a b c:ℤ)*packed F J r a b c (M-a-b-c))
    (min m (M-a-b)+1)) (min m (M-a)+1)) (M+1)

theorem isum_congr (n : ℕ) {f g : ℕ → ℤ} (h : ∀ i, i<n → f i=g i) : isum f n = isum g n := by
  induction n with
  | zero=>rfl
  | succ k ih=>rw [isum,isum,ih (fun i hi=>h i (by omega)),h k (by omega)]

theorem contract_eq (V : ℤ) (J d m r : ℕ) (hr : 2*r ≤ J) :
    contract (frame V J d m) J m r = shell V J d m r := by
  simp only [contract,shell]
  apply isum_congr;intro a ha
  apply isum_congr;intro b hb
  apply isum_congr;intro c hc
  unfold term
  rw [packed_eq V J d m r a b c _ hr (by omega)]

/-- The frame is shared across all r contributing to a single Newton node. -/
def node (V : ℤ) (J d m : ℕ) : ℚ :=
  let F:=frame V J d m
  MellinOddKKTriangularReplay.addTerms (fun r=>MellinOddKKIntegerReplay.radial V J d r*
    ((contract F J m r:ℚ)/MellinOddKKIntegerAngular.denom J r)) (min d (J/2)+1)

theorem node_eq (V : ℤ) (J d m : ℕ) : node V J d m = MellinOddKKIntegerReplay.node V J d m := by
  simp only [node,MellinOddKKIntegerReplay.node,MellinOddKKIntegerReplay.sum_range]
  apply Finset.sum_congr rfl
  intro r hr
  rw [contract_eq _ _ _ _ _ (by have H:=Finset.mem_range.mp hr;omega)]

#print axioms node_eq
end AdS4CFT3.MellinOddKKLadderCache
