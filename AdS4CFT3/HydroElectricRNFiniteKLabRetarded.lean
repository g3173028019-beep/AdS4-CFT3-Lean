import AdS4CFT3.HydroElectricRNFiniteKLabMatrix
/-!
# Retarded analyticity of the actual fixed laboratory-source axial CFT response

Both master curves are true full-exterior responses. Their common
real k eigenbasis is independent of s, while the metric invariant
has the exact Fourier source ω=s i. Thus the complete transverse
noncontact source-to-response matrix is analytic above the real
frequency axis and continuous on the closed causal domain. The
real-frequency boundary values are those of the reconstructed
physical solution, not just a continuation of a formal matrix.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def labPlus (a k:ℝ) (ha:0≤a) (hot:a<3):ℂ→ℂ:=greenCurve a (k^2) (rootP a (k^2)) ha hot
def labMinus (a k:ℝ) (ha:0≤a) (hot:a<3):ℂ→ℂ:=greenCurve a (k^2) (rootM a (k^2)) ha hot
def labTime (a k n:ℝ) (ha:0≤a) (hot:a<3) (J:LabSource) (s:ℂ):ℂ:=
  matrixTime a k n s (labPlus a k ha hot s) (labMinus a k ha hot s) J
def labSpace (a k n:ℝ) (ha:0≤a) (hot:a<3) (J:LabSource) (s:ℂ):ℂ:=
  matrixSpace a k n s (labPlus a k ha hot s) (labMinus a k ha hot s) J
def labElectric (a k n:ℝ) (ha:0≤a) (hot:a<3) (J:LabSource) (s:ℂ):ℂ:=
  matrixElectric a k n s (labPlus a k ha hot s) (labMinus a k ha hot s) J

theorem all_master_curves {a k:ℝ} (ha:0≤a) (hot:a<3) (hk:k≠0):
    DifferentiableOn ℂ (labPlus a k ha hot) openRight ∧ DifferentiableOn ℂ (labMinus a k ha hot) openRight ∧
    ContinuousOn (labPlus a k ha hot) closedRight ∧ ContinuousOn (labMinus a k ha hot) closedRight:=by
  have hK:=sq_pos_of_ne_zero hk
  obtain ⟨p,m⟩:=roots ha hK.le
  exact ⟨true_green_holomorphic ha hot hK p,true_green_holomorphic ha hot hK m,
    true_green_closed ha hot hK p,true_green_closed ha hot hK m⟩

theorem actual_lab_curves {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a) (S:s∈closedRight)
    (B:MixedEF a (k^2) (k*n) s Y DY A DA) (J:LabSource)
    (src:Y 0=invariantSource k s J) (el:A 0=J.ay):
    conjTime k n s Y DY A=labTime a k n ha hot J s ∧
    conjSpace s Y DY=labSpace a k n ha hot J s ∧
    canonical s A DA=labElectric a k n ha hot J s:=by
  have hK:=sq_pos_of_ne_zero hk
  obtain ⟨p,m⟩:=roots ha hK.le
  have P:labPlus a k ha hot s=plusResponse (K:=k^2) ha hot S:=actual_green ha hot hK p S
  have M:labMinus a k ha hot s=minusResponse (K:=k^2) ha hot S:=actual_green ha hot hK m S
  unfold labTime labSpace labElectric;rw [P,M]
  exact actual_lab_matrix ha hot hk charge S B J src el

theorem lab_holomorphic {a k n:ℝ} (ha:0≤a) (hot:a<3) (hk:k≠0) (J:LabSource):
    DifferentiableOn ℂ (labTime a k n ha hot J) openRight ∧
      DifferentiableOn ℂ (labSpace a k n ha hot J) openRight ∧
      DifferentiableOn ℂ (labElectric a k n ha hot J) openRight:=by
  obtain ⟨P,M,_,_⟩:=all_master_curves ha hot hk
  have d: (delta a (k^2):ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha (sq_nonneg k)).ne'
  have Y:DifferentiableOn ℂ (fun s=>YY a (k^2) (labPlus a k ha hot s) (labMinus a k ha hot s)) openRight:=
    ((P.const_mul (rootP a (k^2):ℂ)).sub (M.const_mul (rootM a (k^2):ℂ))).div_const _
  have A:DifferentiableOn ℂ (fun s=>AA a (k^2) (labPlus a k ha hot s) (labMinus a k ha hot s)) openRight:=
    ((M.const_mul (rootP a (k^2):ℂ)).sub (P.const_mul (rootM a (k^2):ℂ))).div_const _
  have C:DifferentiableOn ℂ (fun s=>YA a (k^2) (k*n) (labPlus a k ha hot s) (labMinus a k ha hot s)) openRight:=
    ((P.sub M).const_mul ((k*n:ℝ):ℂ)).div_const _
  have W:DifferentiableOn ℂ ω openRight:=differentiableOn_id.const_mul I
  constructor
  · exact (((Y.const_mul (k^2:ℝ)).mul_const J.ty).add (((W.const_mul (k:ℂ)).mul Y).mul_const J.xy)).add
      ((C.const_mul (k:ℂ)).mul_const J.ay)
  · constructor
    · exact ((((W.const_mul (k:ℂ)).mul Y).mul_const J.ty).add (((W.pow 2).mul Y).mul_const J.xy)).add
        ((W.mul C).mul_const J.ay)
    · exact (((C.const_mul (k:ℂ)).mul_const J.ty).add ((W.mul C).mul_const J.xy)).add
        (A.mul_const J.ay)

theorem lab_closed {a k n:ℝ} (ha:0≤a) (hot:a<3) (hk:k≠0) (J:LabSource):
    ContinuousOn (labTime a k n ha hot J) closedRight ∧
      ContinuousOn (labSpace a k n ha hot J) closedRight ∧
      ContinuousOn (labElectric a k n ha hot J) closedRight:=by
  obtain ⟨_,_,P,M⟩:=all_master_curves ha hot hk
  have Y:ContinuousOn (fun s=>YY a (k^2) (labPlus a k ha hot s) (labMinus a k ha hot s)) closedRight:=
    ((continuousOn_const.mul P).sub (continuousOn_const.mul M)).div_const _
  have A:ContinuousOn (fun s=>AA a (k^2) (labPlus a k ha hot s) (labMinus a k ha hot s)) closedRight:=
    ((continuousOn_const.mul M).sub (continuousOn_const.mul P)).div_const _
  have C:ContinuousOn (fun s=>YA a (k^2) (k*n) (labPlus a k ha hot s) (labMinus a k ha hot s)) closedRight:=
    (continuousOn_const.mul (P.sub M)).div_const _
  have W:ContinuousOn ω closedRight:= (continuous_const.mul continuous_id).continuousOn
  constructor
  · exact (((continuousOn_const.mul Y).mul continuousOn_const).add (((continuousOn_const.mul W).mul Y).mul continuousOn_const)).add
      ((continuousOn_const.mul C).mul continuousOn_const)
  · constructor
    · exact ((((continuousOn_const.mul W).mul Y).mul continuousOn_const).add (((W.pow 2).mul Y).mul continuousOn_const)).add
        ((W.mul C).mul continuousOn_const)
    · exact (((continuousOn_const.mul C).mul continuousOn_const).add ((W.mul C).mul continuousOn_const)).add
        (A.mul continuousOn_const)

lemma absorb_path (w:ℝ):
    Tendsto (fun ε:ℝ=>realAxis w+(ε:ℂ)) (𝓝[>](0:ℝ)) (𝓝[closedRight] (realAxis w)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q:Tendsto Complex.ofReal (𝓝[>](0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis w)
  · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
    show 0≤(realAxis w+(ε:ℂ)).re
    simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le

theorem laboratory_limiting_absorption {a k n w:ℝ} (ha:0≤a) (hot:a<3) (hk:k≠0)
    (J:LabSource):
    Tendsto (fun ε:ℝ=>labTime a k n ha hot J (realAxis w+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (labTime a k n ha hot J (realAxis w))) ∧
    Tendsto (fun ε:ℝ=>labSpace a k n ha hot J (realAxis w+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (labSpace a k n ha hot J (realAxis w))) ∧
    Tendsto (fun ε:ℝ=>labElectric a k n ha hot J (realAxis w+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (labElectric a k n ha hot J (realAxis w))):=by
  obtain ⟨A,B,C⟩:=lab_closed ha hot hk J
  exact ⟨(A _ (realAxis_mem w)).tendsto.comp (absorb_path w),
    (B _ (realAxis_mem w)).tendsto.comp (absorb_path w),
    (C _ (realAxis_mem w)).tendsto.comp (absorb_path w)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
