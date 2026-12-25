import AdS4CFT3.TwistedABJMActualSplitPhysicalTriangleMass
import Mathlib.Analysis.SumIntegralComparisons
/-! # Matching sharp fixed-angle short-range cell lattice recovery estimate

At any fixed true strict natural split angle the physical
positive kernel is even and decreasing away from the center.
A finite uniformly spaced trial cell therefore has pair energy
at most m times its center self term plus twice the positive
tail lattice sum. Antitone integral comparison gives a bound
by m K(0)+m*mass(K)/s for spacing s>0, with the exact cubic mass.
At physical s=sqrt(N)*length/m this matches the sharp local
liminf and leaves only a vanishing diagonal O(N^(-1/2)) term.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory intervalIntegral Finset
open AdS4CFT3.Twisted
variable {a b α:ℝ}

theorem actual_split_physical_lattice_tail_sum(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s:ℝ}(s0:0<s)(m:ℕ):
    (∑n∈range m,actualSplitPhysicalTail a b α (s*((n+1:ℕ):ℝ)))≤
      bethePoly (actualSplitCenteredCharges a b) α/(4*Real.pi*s):=by
  let f(t:ℝ):ℝ:=actualSplitPhysicalTail a b α (s*t)
  have M:AntitoneOn f (Set.Icc 0 (0+(m:ℝ))) :=by
    intro x hx y hy XY
    exact actual_split_physical_tail_antitone P A (mul_nonneg s0.le hx.1) (mul_le_mul_of_nonneg_left XY s0.le)
  have E:=M.sum_le_integral
  simp only [zero_add] at E
  have Z:(∫t in (0:ℝ)..(m:ℝ),f t)≤s⁻¹*(∫t in Set.Ioi (0:ℝ),actualSplitPhysicalTail a b α t):=by
    unfold f
    rw [intervalIntegral.integral_comp_mul_left _ s0.ne',smul_eq_mul,mul_zero,intervalIntegral.integral_of_le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (actual_split_physical_tail_integrable P A)
        (.of_forall fun t=>(actual_split_physical_tail_nonneg P A t)) Ioc_subset_Ioi_self.eventuallySubset)
      (by positivity)
  have K:=actual_split_physical_kernel_mass a b α P A
  unfold actualSplitPhysicalKernel at K
  rw [integral_comp_abs] at K
  have I:∫t in Set.Ioi (0:ℝ),actualSplitPhysicalTail a b α t=bethePoly (actualSplitCenteredCharges a b) α/(4*Real.pi):=by
    have T:=congrArg (fun x:ℝ=>x/2) K
    convert T using 1 <;>ring
  have H:=E.trans Z
  rw [I] at H
  convert H using 1 <;>ring

theorem actual_split_physical_lattice_forward_sum(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s:ℝ}(s0:0<s){m:ℕ}(i:Fin m):
    (∑j∈(univ.filter fun j:Fin m=>i < j),
      actualSplitPhysicalKernel a b α (s*(j.val:ℝ)-s*(i.val:ℝ)))≤
      bethePoly (actualSplitCenteredCharges a b) α/(4*Real.pi*s):=by
  let J:Finset (Fin m):=univ.filter (fun j=>i < j)
  let g(j:Fin m):ℕ:=j.val-i.val-1
  have G:∀j∈J,g j∈range m:=by
    intro j hj
    apply Finset.mem_range.mpr
    unfold g
    omega
  have Inj:∀j∈J,∀k∈J,g j=g k→j=k:=by
    intro j hj k hk E
    have P1:i.val<j.val:=(mem_filter.mp hj).2
    have P2:i.val<k.val:=(mem_filter.mp hk).2
    apply Fin.ext
    unfold g at E
    omega
  have H(j:Fin m)(hj:j∈J):actualSplitPhysicalKernel a b α (s*(j.val:ℝ)-s*(i.val:ℝ))=
      actualSplitPhysicalTail a b α (s*((g j+1:ℕ):ℝ)):=by
    have I:i.val<j.val:=(mem_filter.mp hj).2
    have T:(i.val:ℝ)≤(j.val:ℝ):=by exact_mod_cast I.le
    have E:(g j+1:ℕ)=j.val-i.val:=by unfold g;omega
    unfold actualSplitPhysicalKernel
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left T s0.le)),E,Nat.cast_sub I.le]
    ring
  change (∑j∈J,actualSplitPhysicalKernel a b α (s*(j.val:ℝ)-s*(i.val:ℝ)))≤_
  calc
    _=∑j∈J,actualSplitPhysicalTail a b α (s*((g j+1:ℕ):ℝ)):=Finset.sum_congr rfl H
    _=∑n∈J.image g,actualSplitPhysicalTail a b α (s*((n+1:ℕ):ℝ)):=by rw [Finset.sum_image Inj]
    _≤∑n∈range m,actualSplitPhysicalTail a b α (s*((n+1:ℕ):ℝ)):=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hn
        exact G j hj)
        (fun n _ _=>actual_split_physical_tail_nonneg P A _)
    _≤_:=actual_split_physical_lattice_tail_sum P A s0 m

theorem actual_split_physical_lattice_pair_upper(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){s:ℝ}(s0:0<s)(m:ℕ):
    (∑i:Fin m,∑j:Fin m,actualSplitPhysicalKernel a b α (s*(j.val:ℝ)-s*(i.val:ℝ)))≤
      (m:ℝ)*(actualSplitPhysicalKernel a b α 0+
        bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi*s)):=by
  let K(i j:Fin m):ℝ:=actualSplitPhysicalKernel a b α (s*(j.val:ℝ)-s*(i.val:ℝ))
  have Sym(i j:Fin m):K i j=K j i:=by
    unfold K actualSplitPhysicalKernel
    rw [abs_sub_comm]
  have diag(i:Fin m):K i i=actualSplitPhysicalKernel a b α 0:=by unfold K;rw [sub_self]
  have E(i j:Fin m):K i j=(if j=i then actualSplitPhysicalKernel a b α 0 else 0)+
      (if i < j then K i j else 0)+(if j < i then K i j else 0):=by
    rcases lt_trichotomy i j with H|H|H
    · simp [H,ne_of_gt H,not_lt_of_ge H.le]
    · subst j;simp [diag]
    · simp [H,ne_of_lt H,not_lt_of_ge H.le]
  have T:(∑i:Fin m,∑j:Fin m,if j < i then K i j else 0)=
      ∑i:Fin m,∑j:Fin m,if i < j then K i j else 0:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Sym i j]
  have F:(∑i:Fin m,∑j:Fin m,if i < j then K i j else 0)≤
      (m:ℝ)*(bethePoly (actualSplitCenteredCharges a b) α/(4*Real.pi*s)):=by
    calc
      _=∑i:Fin m,∑j∈univ.filter (fun j:Fin m=>i < j),K i j:=by simp_rw [Finset.sum_filter]
      _≤∑i:Fin m,bethePoly (actualSplitCenteredCharges a b) α/(4*Real.pi*s):=
        Finset.sum_le_sum fun i _=>actual_split_physical_lattice_forward_sum P A s0 i
      _=_:=by simp [nsmul_eq_mul]
  change (∑i:Fin m,∑j:Fin m,K i j)≤_
  have Z:(∑i:Fin m,∑j:Fin m,K i j)=
      ∑i:Fin m,∑j:Fin m,((if j=i then actualSplitPhysicalKernel a b α 0 else 0)+
        (if i < j then K i j else 0)+(if j < i then K i j else 0)):=by
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>E i j
  rw [Z]
  simp only [Finset.sum_add_distrib]
  have D(i:Fin m):(∑j:Fin m,if j=i then actualSplitPhysicalKernel a b α 0 else 0)=
      actualSplitPhysicalKernel a b α 0:=by simp
  simp only [D,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [T]
  have G:=add_le_add (add_le_add (show (m:ℝ)*actualSplitPhysicalKernel a b α 0≤(m:ℝ)*actualSplitPhysicalKernel a b α 0 from le_rfl) F) F
  convert G using 1 <;>ring

#print axioms actual_split_physical_lattice_pair_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
