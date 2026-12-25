import AdS4CFT3.ThermalQuotientSource

/-! Critical isotherm for a prescribed (positive) symmetry-breaking source.
Inverting the actual branch and taking its physical-source limit produces
the mean-field exponent with its holographically normalized amplitude. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qAEnd (g:ℝ):ℝ:=sqrt (qWindow/g)
def qCriticalSource (g a:ℝ):ℝ:=a*qDeficit (g*a^2)
lemma qAEnd_pos {g:ℝ}(G:0<g):0<qAEnd g:=Real.sqrt_pos.mpr (div_pos qWindow_pos G)
lemma qAEnd_sq {g:ℝ}(G:0<g):g*qAEnd g^2=qWindow:=by unfold qAEnd;rw[Real.sq_sqrt (div_nonneg qWindow_pos.le G.le)];field_simp[G.ne']
lemma qAEnd_mem {g a:ℝ}(G:0<g)(A:a∈Icc 0 (qAEnd g)):g*a^2∈Icc 0 qWindow:=by
  refine ⟨mul_nonneg G.le (sq_nonneg _),?_⟩;rw[←qAEnd_sq G];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.1 A.2 2) G.le
lemma qCriticalSource_cont {g:ℝ}(G:0<g):ContinuousOn (qCriticalSource g) (Icc 0 (qAEnd g)):=continuousOn_id.mul (qDeficit_cont.comp (continuousOn_const.mul (continuousOn_id.pow 2)) (fun _ A=>qAEnd_mem G A))
lemma qCriticalSource_strict {g:ℝ}(G:0<g):StrictMonoOn (qCriticalSource g) (Icc 0 (qAEnd g)):=by
  intro a A b B X;let s:=g*a^2;let t:=g*b^2
  have U:s<t:=mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [A.1]) X) G
  have J:qDeficit s<qDeficit t:=qDeficit_strict (qAEnd_mem G A) (qAEnd_mem G B) U
  have N:0≤qDeficit s:=by rw[←qDeficit_zero];exact qDeficit_strict.monotoneOn (left_mem_Icc.mpr qWindow_pos.le) (qAEnd_mem G A) (qAEnd_mem G A).1
  calc
    a*qDeficit s≤b*qDeficit s:=mul_le_mul_of_nonneg_right X.le N
    _<b*qDeficit t:=mul_lt_mul_of_pos_left J (A.1.trans_lt X)
lemma qCriticalSource_zero (g:ℝ):qCriticalSource g 0=0:=by simp[qCriticalSource]
lemma qCriticalSource_positive {g a:ℝ}(G:0<g)(A:0<a)(B:a≤qAEnd g):0<qCriticalSource g a:=(qCriticalSource_zero g) ▸ qCriticalSource_strict G (left_mem_Icc.mpr (qAEnd_pos G).le) ⟨A.le,B⟩ A
lemma qCriticalSource_end {g:ℝ}(G:0<g):0<qCriticalSource g (qAEnd g):=qCriticalSource_positive G (qAEnd_pos G) le_rfl
lemma qIsotherm_inverse {g j:ℝ}(G:0<g)(J:j∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))):
    ∃!a:ℝ,a∈Ioo 0 (qAEnd g) ∧ qCriticalSource g a=j:=by
  obtain ⟨a,A,E⟩:=intermediate_value_Icc (qAEnd_pos G).le (qCriticalSource_cont G) (show j∈Icc (qCriticalSource g 0) (qCriticalSource g (qAEnd g)) from ⟨by rw[qCriticalSource_zero];exact J.1.le,J.2.le⟩)
  have P:0<a:=lt_of_le_of_ne A.1 (by rintro rfl;rw[qCriticalSource_zero] at E;linarith [J.1])
  have B:a<qAEnd g:=lt_of_le_of_ne A.2 (by rintro rfl;linarith [J.2])
  exact ⟨a,⟨⟨P,B⟩,E⟩,fun b H=>(qCriticalSource_strict G).injOn ⟨H.1.1.le,H.1.2.le⟩ A (H.2.trans E.symm)⟩
def qAtSource (g j:ℝ):ℝ:=if H:0<g ∧ j∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g)) then Classical.choose (qIsotherm_inverse H.1 H.2).exists else 0
lemma qAtSource_spec {g j:ℝ}(G:0<g)(J:j∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))):
    qAtSource g j∈Ioo 0 (qAEnd g) ∧ qCriticalSource g (qAtSource g j)=j:=by rw[qAtSource,dif_pos ⟨G,J⟩];exact Classical.choose_spec (qIsotherm_inverse G J).exists
lemma qSource_near {g:ℝ}(G:0<g):∀ᶠ j:ℝ in 𝓝[>]0,j∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g)):=by
  filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (qCriticalSource_end G))] with x X Y using ⟨X,Y⟩
lemma qAtSource_lim {g:ℝ}(G:0<g):Tendsto (qAtSource g) (𝓝[>]0) (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr;intro ε E
  let a:=min (ε/2) (qAEnd g/2);have A:0<a:=lt_min (by linarith) (by linarith [qAEnd_pos G])
  have X:a≤qAEnd g:=le_trans (min_le_right _ _) (by linarith [qAEnd_pos G])
  have L:a<ε:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  filter_upwards[qSource_near G,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (qCriticalSource_positive G A X))] with j J H
  obtain ⟨B,M⟩:=qAtSource_spec G J;rw[Real.dist_eq,sub_zero,abs_of_pos B.1]
  apply lt_trans _ L;by_contra! V
  have N:=(qCriticalSource_strict G).monotoneOn (show a∈Icc 0 (qAEnd g) from ⟨A.le,X⟩) (show qAtSource g j∈Icc 0 (qAEnd g) from ⟨B.1.le,B.2.le⟩) V
  rw[M] at N;exact (not_le_of_gt H) N
lemma qSource_scaled_lim {g:ℝ}(G:0<g):Tendsto (fun j:ℝ=>g*(qAtSource g j)^2) (𝓝[>]0) (𝓝 0):=by simpa using ((qAtSource_lim G).pow 2).const_mul g
lemma qCriticalSource_drive (μ g a:ℝ):qCriticalSource g a=qDrive μ (qCritical μ) g a:=by rw[qDrive_critical,qCriticalSource,qDeficit];ring
lemma qExtract_cube {a b j:ℝ}(A:0<a)(B:0<b)(E:b*a^3=j):a/j^(1/3:ℝ)=(b^(1/3:ℝ))⁻¹:=by
  have C:(a^3)^(1/3:ℝ)=a:=by rw[←Real.rpow_natCast a 3,←Real.rpow_mul A.le];norm_num
  rw[←E,Real.mul_rpow B.le (pow_nonneg A.le 3),C];field_simp[A.ne',(Real.rpow_pos_of_pos B (1/3:ℝ)).ne']
theorem critical_isotherm_amplitude {g:ℝ}(G:0<g):
    Tendsto (fun j:ℝ=>qAtSource g j/j^(1/3:ℝ)) (𝓝[>]0) (𝓝 (((g*qQuarticOverlap)^(1/3:ℝ))⁻¹)):=by
  have J:=qCoeff_critical.comp (qSource_scaled_lim G)
  have L:=((Real.continuousAt_rpow_const (g*qQuarticOverlap) (1/3) (Or.inr (by norm_num))).tendsto.comp (J.const_mul g)).inv₀ (Real.rpow_pos_of_pos (mul_pos G qQuartic_positive) (1/3:ℝ)).ne'
  apply L.congr';filter_upwards[qSource_near G] with j H
  obtain ⟨A,E⟩:=qAtSource_spec G H;have T:=qSmall_of_window (qAEnd_mem G (show qAtSource g j∈Icc 0 (qAEnd g) from ⟨A.1.le,A.2.le⟩))
  apply (qExtract_cube A.1 (mul_pos G (qCoeff_pos T)) ?_).symm
  unfold qCriticalSource qDeficit at E;linear_combination E
#print axioms qIsotherm_inverse
#print axioms critical_isotherm_amplitude
end
end AdS4CFT3.Scalar.Thermal
