import AdS4CFT3.TwistedABJMActualEqualPhysicalWeakLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! # Any actual subsequential macroscopic radial limit is atomless

The verified microscopic unit-bin L² budget gives an interval
probability bound of order sqrt(length + 2/sqrt(rank)).
Passing an arbitrarily small open neighborhood of a putative
atom through Portmanteau excludes every positive singleton
mass. This is an actual continuum constraint, not a smooth
density hypothesis on the original interacting roots.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open MeasureTheory Set Filter
variable {k:ℕ}

theorem actual_equal_physical_limiting_rank_sqrt(hk:0<k)(φ:ℕ→ℕ)(M:StrictMono φ):
    Tendsto (fun n=>Real.sqrt ((φ n+1:ℕ):ℝ)) atTop atTop:=by
  exact Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp M.tendsto_atTop))

theorem actual_equal_physical_weak_limit_atomless(hk:0<k)
    (μ:ProbabilityMeasure ℝ)(φ:ℕ→ℕ)(M:StrictMono φ)
    (L:Tendsto (fun n=>actualEqualPhysicalProbFamily k hk (φ n)) atTop (𝓝 μ))(x:ℝ):
    (μ:Measure ℝ) {x}=0:=by
  let D:=actualEqualEnergyCapConstant k/actualEqualCentralPhaseDefect 2
  have d0:0<D:=div_pos (actual_equal_energy_cap_constant_pos k) (actual_equal_central_defect_positive 2)
  by_contra A
  let c:=((μ:Measure ℝ) {x}).toReal
  have c0:0<c:=ENNReal.toReal_pos A (measure_ne_top _ _)
  let r:=c^2/(16*D)
  have r0:0<r:=by positivity
  let G:=Ioo (x-r) (x+r)
  let H:=Icc (x-r) (x+r)
  have low:(μ:Measure ℝ) {x}≤(μ:Measure ℝ) G:=by
    apply measure_mono
    intro y hy
    have E:y=x:=hy
    subst y
    exact ⟨by linarith,by linarith⟩
  have U:Tendsto (fun n=>2/Real.sqrt ((φ n+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (actual_equal_physical_limiting_rank_sqrt hk φ M)
  have E:∀ᶠ n:ℕ in atTop,2/Real.sqrt ((φ n+1:ℕ):ℝ)<2*r:=
    U.eventually (Iio_mem_nhds (show (0:ℝ)<2*r by linarith))
  have upper:∀ᶠ n:ℕ in atTop,
      (actualEqualPhysicalProbFamily k hk (φ n):Measure ℝ) G≤ENNReal.ofReal (c/2):=by
    filter_upwards [E] with n hn
    let ν:=actualEqualPhysicalProbFamily k hk (φ n)
    have I:=actual_equal_empirical_probability_interval_bound (Nat.succ_pos (φ n))
      (actualEqualEmpiricalFamily k hk (φ n)) (show x-r≤x+r by linarith)
    change ((ν:Measure ℝ) H).toReal^2≤D*((x+r)-(x-r)+2/Real.sqrt ((φ n+1:ℕ):ℝ)) at I
    have J:((ν:Measure ℝ) H).toReal^2≤c^2/4:=calc
      _≤_:=I
      _≤D*(4*r):=mul_le_mul_of_nonneg_left (by linarith) d0.le
      _=_:=by unfold r;field_simp [d0.ne'];ring
    have K:((ν:Measure ℝ) H).toReal≤c/2:=by
      by_contra J'
      have F:c/2<((ν:Measure ℝ) H).toReal:=lt_of_not_ge J'
      nlinarith [mul_pos (sub_pos.mpr F) (show 0<((ν:Measure ℝ) H).toReal+c/2 by positivity)]
    have Q:((ν:Measure ℝ) G).toReal≤((ν:Measure ℝ) H).toReal:=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Ioo_subset_Icc_self)
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by positivity)]; exact Q.trans K)
  have W: (μ:Measure ℝ) G≤(atTop:Filter ℕ).liminf
      (fun n=>(actualEqualPhysicalProbFamily k hk (φ n):Measure ℝ) G):=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto L isOpen_Ioo
  have V:=Filter.liminf_le_of_frequently_le' upper.frequently
  have F:=low.trans (W.trans V)
  have K:=ENNReal.toReal_mono ENNReal.ofReal_ne_top F
  rw [ENNReal.toReal_ofReal (by positivity)] at K
  change c≤c/2 at K
  linarith

theorem actual_equal_physical_atomless_weak_subsequence(hk:0<k):
    ∃μ:ProbabilityMeasure ℝ,∃φ:ℕ→ℕ,StrictMono φ∧
      Tendsto (fun n=>actualEqualPhysicalProbFamily k hk (φ n)) atTop (𝓝 μ)∧
      (∀x:ℝ,(μ:Measure ℝ) {x}=0):=by
  obtain ⟨μ,φ,M,L⟩:=actual_equal_physical_weak_subsequence hk
  exact ⟨μ,φ,M,L,actual_equal_physical_weak_limit_atomless hk μ φ M L⟩

#print axioms actual_equal_physical_atomless_weak_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
