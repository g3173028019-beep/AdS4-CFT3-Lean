import AdS4CFT3.DiskQESCovariantRegulatedFamily

/-!
# Only an O(ε)-thin window can affect the physical null cutoff

A Lipschitz rim need not have uniformly quadratic pointwise trace.
Nevertheless, neither t<pm nor t>pM can change membership when
m≤f≤M. Replacing the off-window field by the boundary value leaves
the *exact retained set* unchanged. The smooth-cut bracket now gives
a uniform O(K) ray error if the local displacement is ≤Kt on that
window; at each differentiability point K can be made arbitrarily
small. This avoids any assumption of a unique cutoff intersection.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.RoughCutoff

def windowed (p m M b : ℝ) (f : ℝ→ℝ) (t : ℝ) := if t∈Icc (p*m) (p*M) then f t else b
def rayError (p b : ℝ) (f : ℝ→ℝ) := ray p f-1/(p*b)+1
def responseBound (m M : ℝ) := 2*M^2/m^3

theorem window_exact {m M b p : ℝ} {f : ℝ→ℝ} (P : 0<p) (B : b∈Icc m M)
    (F : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M) :
    retained p (windowed p m M b f)=retained p f := by
  ext t; simp only [retained,mem_setOf_eq]; by_cases T : t∈Ioc (0:ℝ) 1
  · simp only [T,true_and]; unfold windowed
    by_cases J : t∈Icc (p*m) (p*M)
    · rw [if_pos J]
    · rw [if_neg J]
      by_cases h : t<p*m
      · have a:=h.trans_le (mul_le_mul_of_nonneg_left B.1 P.le)
        have c:=h.trans_le (mul_le_mul_of_nonneg_left (F t T).1 P.le)
        exact iff_of_false (not_le.mpr a) (not_le.mpr c)
      · have u : p*M<t := lt_of_not_ge (fun U=>J ⟨le_of_not_gt h,U⟩)
        exact iff_of_true ((mul_le_mul_of_nonneg_left B.2 P.le).trans u.le) ((mul_le_mul_of_nonneg_left (F t T).2 P.le).trans u.le)
  · simp only [T,false_and]

theorem window_trace {m M b p K : ℝ} {f : ℝ→ℝ} (P : 0<p) (m0 : 0<m) (B : b∈Icc m M)
    (F : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M) (k : 0≤K)
    (A : ∀t∈Ioc (0:ℝ) 1,t∈Icc (p*m) (p*M)→|f t-b|≤K*t) :
    Trace (windowed p m M b f) b m M (K/(p*m)) where
  lower_pos:=m0
  rim:=B
  curvature:=div_nonneg k (mul_pos P m0).le
  val:=by intro t T; unfold windowed; split <;> first | exact F t T | exact B
  error:=by
    intro t T; unfold windowed; split
    · rename_i c
      refine (A t T c).trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos P m0)]
      nlinarith only [mul_le_mul_of_nonneg_left c.1 (mul_nonneg k T.1.le)]
    · rw [sub_self,abs_zero]; positivity

theorem window_band {K p m M : ℝ} (P : 0<p) (m0 : 0<m) :
    band (K/(p*m)) p M=(K*M^2/m)*p := by
  unfold band; field_simp [P.ne',m0.ne'] <;> ring

theorem window_eventual {m M K : ℝ} (m0 : 0<m) :
    ∀ᶠ p in 𝓝[>] (0:ℝ),(K*M^2/m)*p≤m/2 ∧ p*(M+(K*M^2/m)*p)≤1 := by
  let A:=K*M^2/m
  have C : Continuous (fun p:ℝ=>A*p) := continuous_const.mul continuous_id
  have D : Continuous (fun p:ℝ=>p*(M+A*p)) := continuous_id.mul (continuous_const.add C)
  have H:=C.continuousAt.eventually_lt continuousAt_const (show A*(0:ℝ)<m/2 by rw [mul_zero]; exact half_pos m0)
  have J:=D.continuousAt.eventually_lt continuousAt_const (show (0:ℝ)*(M+A*0)<1 by simp)
  exact ((H.and J).mono (fun _ h=>⟨h.1.le,h.2.le⟩)).filter_mono nhdsWithin_le_nhds

theorem window_error {m M b p K : ℝ} {f : ℝ→ℝ} (P : 0<p) (m0 : 0<m) (B : b∈Icc m M)
    (F : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M) (k : 0≤K)
    (A : ∀t∈Ioc (0:ℝ) 1,t∈Icc (p*m) (p*M)→|f t-b|≤K*t)
    (s : (K*M^2/m)*p≤m/2) (cap : p*(M+(K*M^2/m)*p)≤1) :
    |rayError p b f|≤responseBound m M*K := by
  have W:=window_trace P m0 B F k A
  have E:=window_band (K:=K) (M:=M) P m0
  have V : p*(b+band (K/(p*m)) p M)≤1 := by
    rw [E]; exact (mul_le_mul_of_nonneg_left (add_le_add B.2 le_rfl) P.le).trans cap
  have J:=uniform_error P W (E.trans_le s) V
  have R : ray p (windowed p m M b f)=ray p f := by unfold ray; rw [window_exact P B F]
  rw [R] at J
  refine J.trans_eq ?_
  unfold responseBound; field_simp [P.ne',m0.ne'] <;> ring

theorem scaled_ray_vanish {m M b : ℝ} {f : ℝ→ℝ} (m0 : 0<m) (B : b∈Icc m M)
    (F : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M)
    (flat : ∀k>0,∃δ>0,∀t∈Ioo (0:ℝ) δ,|f t-b|≤k*t) :
    Tendsto (fun p=>rayError p b f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have M0:=m0.trans_le (B.1.trans B.2)
  have r : 0<responseBound m M := by unfold responseBound; positivity
  apply Metric.tendsto_nhds.mpr; intro ε ep
  let k:=ε/(2*responseBound m M)
  have kp : 0<k := div_pos ep (mul_pos two_pos r)
  obtain ⟨δ,d,A⟩:=flat k kp
  filter_upwards [Ioo_mem_nhdsGT (div_pos d M0),window_eventual (K:=k) (M:=M) m0] with p P c
  rw [Real.dist_eq,sub_zero]
  have J:=window_error P.1 m0 B F kp.le (fun t T U=>A t ⟨T.1,U.2.trans_lt ((lt_div_iff₀ M0).mp P.2)⟩) c.1 c.2
  refine J.trans_lt ?_; unfold k
  field_simp [r.ne']; linarith only [ep]

#print axioms window_exact
#print axioms scaled_ray_vanish
end AdS4CFT3.DiskQES.RoughCutoff
