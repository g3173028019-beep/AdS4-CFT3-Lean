import AdS4CFT3.TwistedABJMActualRadialShellCounting
/-! # A sufficient spacing estimate for actual radial-shell populations

For a finite real radial list in which distinct labels are separated
by at least s>0, a unit radial shell around any center has at most
2(1+1/s) labels. Separate positive and negative offsets and bin each
absolute distance within that unit shell into intervals of width s.
The sign/bin map is injective by the actual spacing condition.
Consequently candidate radial spacing s_N≥σ/√(N+1) implies a
uniform O(√N) shell count for both nodes. This is an optional
sufficient geometric candidate check; no spacing of true Bethe
vacua is assumed or inferred without that input.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N:ℕ}

theorem radial_unit_shell_count_of_spacing {I:Type*}[Fintype I]
    (x:I→ℝ)(c:ℝ)(n:ℕ){s:ℝ}(s0:0<s)
    (Spacing:∀i j:I,i≠j→s≤|x i-x j|):
    ((radialUnitShell x c n).card:ℝ)≤2*(1+1/s):=by
  classical
  let J:=radialUnitShell x c n
  let g(i:I):ℝ:=(|x i-c|-(n:ℝ))/s
  let f(i:I):Bool×ℕ:=(decide (c≤x i),⌊g i⌋₊)
  let K:Finset (Bool×ℕ):=univ.product (range (⌊1/s⌋₊+1))
  have G(i:I)(hi:i∈J):0≤g i ∧ g i≤1/s:=by
    obtain ⟨L,U⟩:=radial_unit_shell_distance x c n i hi
    exact ⟨div_nonneg (sub_nonneg.mpr L) s0.le,
      div_le_div_of_nonneg_right (by linarith) s0.le⟩
  have Maps(i:I)(hi:i∈J):f i∈K:=by
    have E:⌊g i⌋₊≤⌊1/s⌋₊:=Nat.floor_mono (G i hi).2
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le E)⟩
  have Inj:Set.InjOn f (J:Set I):=by
    intro i hi j hj F
    have bs:decide (c≤x i)=decide (c≤x j):=congrArg Prod.fst F
    have ns:⌊g i⌋₊=⌊g j⌋₊:=congrArg Prod.snd F
    have Li:=Nat.floor_le (G i hi).1
    have Lj:=Nat.floor_le (G j hj).1
    have Ui:=Nat.lt_floor_add_one (g i)
    have Uj:=Nat.lt_floor_add_one (g j)
    rw [ns] at Li Ui
    have X:|g i-g j|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩
    have Y:|(|x i-c|-(n:ℝ))-(|x j-c|-(n:ℝ))|<s:=by
      have D:|g i-g j|=|(|x i-c|-(n:ℝ))-(|x j-c|-(n:ℝ))|/s:=by
        unfold g
        rw [←sub_div,abs_div,abs_of_pos s0]
      rw [D,div_lt_iff₀ s0] at X
      simpa only [one_mul] using X
    have U:|(|x i-c|)-(|x j-c|)|<s:=by
      convert Y using 2 <;> ring
    have V:|x i-x j|<s:=by
      by_cases H:c≤x i
      · have H':c≤x j:=by
          by_contra C
          simp [H,C] at bs
        rw [abs_of_nonneg (sub_nonneg.mpr H),abs_of_nonneg (sub_nonneg.mpr H')] at U
        convert U using 2 <;> ring
      · have H':¬c≤x j:=by
          intro C
          simp [H,C] at bs
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge H)),abs_of_neg (sub_neg.mpr (lt_of_not_ge H'))] at U
        rw [show -(x i-c)- -(x j-c)= -(x i-x j) by ring,abs_neg] at U
        exact U
    by_contra h
    exact (not_lt_of_ge (Spacing i j h)) V
  have E:J.card≤K.card:=Finset.card_le_card_of_injOn f Maps Inj
  have F:(J.card:ℝ)≤(K.card:ℝ):=by exact_mod_cast E
  have C:K.card=2*(⌊1/s⌋₊+1):=by simp [K]
  rw [C] at F
  push_cast at F
  have D:=Nat.floor_le (show 0≤1/s by positivity)
  change (J.card:ℝ)≤2*(1+1/s)
  linarith

theorem actual_radial_shell_population_from_spacing(l:CoeffPoint N){s:ℝ}(s0:0<s)
    (L:∀i j:Fin N,i≠j→s≤|(l (.inl i)).re-(l (.inl j)).re|)
    (U:∀i j:Fin N,i≠j→s≤|(l (.inr i)).re-(l (.inr j)).re|):
    actualRadialRowShellPopulationBound l (2*(1+1/s)):=by
  exact ⟨fun i n=>radial_unit_shell_count_of_spacing _ _ n s0 U,
    fun j n=>radial_unit_shell_count_of_spacing _ _ n s0 L⟩

#print axioms radial_unit_shell_count_of_spacing
#print axioms actual_radial_shell_population_from_spacing
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
