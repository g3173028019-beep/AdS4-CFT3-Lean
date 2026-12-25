import AdS4CFT3.ThermalHairPolarAdjointCurrent
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A convergent ordered radial transfer without assuming an evolution operator

The actual even first-order matrix is continuous but not uniformly bounded
from horizon to infinity. Work on arbitrary compact interior slabs: the nth
time-ordered integral obeys the factorial bound Mⁿ|r−c|ⁿ/n!, for both radial
directions. A single series on the entire open exterior then yields the
Cauchy evolution without artificial numerical continuation data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
open Set Filter MeasureTheory
open scoped Topology Interval
abbrev Op := Vec→L[ℂ]Vec

def term (A : ℝ→Op) (c : ℝ) (v : Vec) : ℕ→ℝ→Vec
  | 0 => fun _=>v
  | n+1 => fun x=>∫ t in c..x,(A t) (term A c v n t)

lemma initial_terms (A : ℝ→Op) (c : ℝ) (v : Vec) (n : ℕ) :
    term A c v n c=if n=0 then v else 0 := by
  cases n <;> simp [term]

lemma primitive_at {A : ℝ→Op} {R c : ℝ} (ac : ContinuousOn A (Ioi R)) (hc : R<c)
    {v : ℝ→Vec} (cv : ContinuousOn v (Ioi R)) {x : ℝ} (hx : R<x) :
    HasDerivAt (fun y=>∫ t in c..y,(A t) (v t)) ((A x) (v x)) x := by
  have h:=ac.clm_apply cv
  apply intervalIntegral.integral_hasDerivAt_right _ _ (h.continuousAt (Ioi_mem_nhds hx))
  · apply (h.mono ?_).intervalIntegrable
    intro y e;exact (lt_min hc hx).trans_le e.1
  · exact ⟨Ioi R,Ioi_mem_nhds hx,h.aestronglyMeasurable measurableSet_Ioi⟩

lemma term_cont {A : ℝ→Op} {R c : ℝ} (ac : ContinuousOn A (Ioi R)) (hc : R<c)
    (v : Vec) (n : ℕ) : ContinuousOn (term A c v n) (Ioi R) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact fun x hx=>(primitive_at ac hc ih hx).continuousAt.continuousWithinAt

def slope (A : ℝ→Op) (c : ℝ) (v : Vec) : ℕ→ℝ→Vec
  | 0 => fun _=>0
  | n+1 => fun x=>(A x) (term A c v n x)

lemma term_jet {A : ℝ→Op} {R c : ℝ} (ac : ContinuousOn A (Ioi R)) (hc : R<c)
    (v : Vec) (n : ℕ) {x : ℝ} (hx : R<x) : HasDerivAt (term A c v n) (slope A c v n x) x := by
  cases n with
  | zero => exact hasDerivAt_const x v
  | succ n => exact primitive_at ac hc (term_cont ac hc v n) hx

lemma term_bound {A : ℝ→Op} {l h c M : ℝ} (hc : c∈Icc l h) (m0 : 0≤M)
    (bnd : ∀ t∈Icc l h,‖A t‖≤M) (v : Vec) (n : ℕ) :
    ∀ x∈Icc l h,‖term A c v n x‖≤‖v‖*M^n/(n.factorial:ℝ)*|x-c|^n := by
  induction n with
  | zero => intro x hx;simp [term]
  | succ n ih =>
    intro x hx
    calc
      ‖term A c v (n+1) x‖ ≤ ∫ t in Ι c x, (‖v‖*M^(n+1)/(n.factorial:ℝ))*|t-c|^n := by
        simp only [term,intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        apply (ae_restrict_mem measurableSet_Ioc).mono
        intro t ht
        have ts:=uIcc_subset_Icc hc hx (uIoc_subset_uIcc ht)
        calc
          ‖(A t) (term A c v n t)‖ ≤ ‖A t‖*‖term A c v n t‖:=(A t).le_opNorm _
          _ ≤ M*(‖v‖*M^n/(n.factorial:ℝ)*|t-c|^n) := mul_le_mul (bnd t ts) (ih t ts) (norm_nonneg _) m0
          _ = _ := by rw [pow_succ];ring
      _ = _ := by
        rw [MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        field_simp [show (n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity] <;> ring

lemma compact_norm_bound {A : ℝ→Op} {R l h : ℝ} (ac : ContinuousOn A (Ioi R)) (el : R<l) (lh : l≤h) :
    ∃ M : ℝ,0≤M ∧ ∀ x∈Icc l h,‖A x‖≤M := by
  obtain ⟨x,hx,m⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lh)
    (ac.norm.mono (show Icc l h⊆Ioi R from fun t p=>el.trans_le p.1))
  exact ⟨_,norm_nonneg _,fun t ht=>m ht⟩

#print axioms term_bound
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
