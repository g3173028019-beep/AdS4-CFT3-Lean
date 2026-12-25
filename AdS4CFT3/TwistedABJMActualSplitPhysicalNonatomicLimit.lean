import AdS4CFT3.TwistedABJMActualSplitPhysicalWeakLimit
/-! # Atomless continuum limit of genuine arbitrary split microscopic roots

An arbitrary weak subsequence of actual split physical roots
inherits the verified interval probability modulus. The open
interval Portmanteau estimate excludes an atom, with no smooth
density assumption, yielding true atomless continuum probability.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open MeasureTheory Set Filter Finset
variable {k:ℕ}
theorem actual_physical_generic_weak_limit_atomless
    (y:(n:ℕ)→ActualPairedRealPoint (n+1)){D:ℝ}(d0:0<D)
    (Ibound:∀n a b,a≤b→
      (((actualEqualPhysicalInterval (y n) (Real.sqrt ((n+1:ℕ):ℝ)*a)
        (Real.sqrt ((n+1:ℕ):ℝ)*b)).card:ℝ)/((n+1:ℕ):ℝ))^2≤
        D*(b-a+2/Real.sqrt ((n+1:ℕ):ℝ)))
    (μ:ProbabilityMeasure ℝ)(φ:ℕ→ℕ)(M:StrictMono φ)
    (L:Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (y (φ n))) atTop (𝓝 μ))(x:ℝ):
    (μ:Measure ℝ) {x}=0:=by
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
    tendsto_const_nhds.div_atTop (actual_equal_physical_limiting_rank_sqrt (k:=1) (by norm_num) φ M)
  have E:∀ᶠ n:ℕ in atTop,2/Real.sqrt ((φ n+1:ℕ):ℝ)<2*r:=
    U.eventually (Iio_mem_nhds (show (0:ℝ)<2*r by linarith))
  have upper:∀ᶠ n:ℕ in atTop,
      (actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (y (φ n)):Measure ℝ) G≤ENNReal.ofReal (c/2):=by
    filter_upwards [E] with n hn
    let ν:=actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (y (φ n))
    have I:=Ibound (φ n) (x-r) (x+r) (by linarith)
    rw [←actual_empirical_interval_from_count (Nat.succ_pos (φ n)) (y (φ n)) (x-r) (x+r)] at I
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
      (fun n=>(actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n)) (y (φ n)):Measure ℝ) G):=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto L isOpen_Ioo
  have V:=Filter.liminf_le_of_frequently_le' upper.frequently
  have F:=low.trans (W.trans V)
  have K:=ENNReal.toReal_mono ENNReal.ofReal_ne_top F
  rw [ENNReal.toReal_ofReal (by positivity)] at K
  change c≤c/2 at K
  linarith


def actualSplitPhysicalRadialFamily(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)(n:ℕ):ActualPairedRealPoint (n+1):=
  actualSplitPhysicalRadialPoint (Nat.succ_pos n) (actualSplitPhysicalFamily k hk θ P Bal n)

theorem actual_split_physical_any_weak_limit_atomless(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (μ:ProbabilityMeasure ℝ)(φ:ℕ→ℕ)(M:StrictMono φ)
    (L:Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n))
      (actualSplitPhysicalRadialFamily k hk θ P Bal (φ n))) atTop (𝓝 μ))(z:ℝ):
    (μ:Measure ℝ) {z}=0:=by
  let y:=actualSplitPhysicalRadialFamily k hk θ P Bal
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let D:=actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2
  have Par:=actual_split_centered_parameters θ P Bal
  have D0:0<D:=div_pos (actual_split_physical_cap_pos k) (actual_split_physical_defect_pos Par.1 Par.2 2)
  have H(n:ℕ)(a b:ℝ)(h:a≤b):
      (((actualEqualPhysicalInterval (y n) (Real.sqrt ((n+1:ℕ):ℝ)*a)
        (Real.sqrt ((n+1:ℕ):ℝ)*b)).card:ℝ)/((n+1:ℕ):ℝ))^2≤
        D*(b-a+2/Real.sqrt ((n+1:ℕ):ℝ)):=by
    let S:=actualSplitPhysicalFamily k hk θ P Bal n
    change _≤D*_
    exact actual_split_physical_histogram_scaled_interval (Nat.succ_pos n) Par.1 Par.2 S _ h
  exact actual_physical_generic_weak_limit_atomless y D0 H μ φ M L z

#print axioms actual_physical_generic_weak_limit_atomless
#print axioms actual_split_physical_any_weak_limit_atomless
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
