import AdS4CFT3.ThermalPacketChart
import AdS4CFT3.ThermalPacketSampler

/-! Actual time, depth and zonal-radius derivatives of the physical
synthesis, locally through second order. The proof differentiates a
finite-measure integral over genuine bounded spectral data. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def depthJet (s:ℝ):ℕ→ℝ→ℝ→ℝ→ℂ
  | 0=>growField s
  | 1=>fieldDu s
  | _+2=>fieldDuu s
def angleJet :ℕ→ℝ→ℝ→ℂ
  | 0=>sphericalMode
  | 1=>sphericalT
  | _+2=>sphericalTT
def timeJet (n:ℕ)(g t:ℝ):ℂ:=(g:ℂ)^n*(Real.exp (g*t):ℂ)
def modal (s:ℝ)(n j i:ℕ)(p:ModePoint)(t u r:ℝ):ℂ:=(plWeight p.1:ℂ)*(timeJet n p.2 t*depthJet s j p.1 p.2 u)*angleJet i p.1 r
def summed (s κ b:ℝ)(n j i:ℕ)(t u r:ℝ):ℂ:=∫k in Ioo (0:ℝ) b,modal s n j i (label s κ k) t u r
lemma summed_field (s κ b:ℝ):summed s κ b 0 0 0=physicalPacket s κ b:=by
  funext t u r;unfold summed physicalPacket hSynthesis;apply setIntegral_congr_fun measurableSet_Ioo;intro k _
  simp only[modal,label,timeJet,pow_zero,one_mul,depthJet,angleJet,packSpec]
lemma timeJet_deriv (n:ℕ)(g t:ℝ):HasDerivAt (timeJet n g) (timeJet (n+1) g t) t:=by
  have E:HasDerivAt (fun v:ℝ=>Real.exp (g*v)) (Real.exp (g*t)*g) t:=by
    convert (((hasDerivAt_id t).const_mul g).exp) using 1 <;> simp [mul_comm]
  apply (E.ofReal_comp.const_mul ((g:ℂ)^n)).congr_deriv;unfold timeJet;push_cast;ring
lemma modal_t (s:ℝ)(n j i:ℕ)(p:ModePoint)(t u r:ℝ):
    HasDerivAt (fun v=>modal s n j i p v u r) (modal s (n+1) j i p t u r) t:=
  ((((timeJet_deriv n p.2 t).mul_const _).const_mul _).mul_const _)
lemma modal_u {s g:ℝ}(S:0<s)(U:s<1)(G:0<g)(k t r:ℝ)(n i:ℕ){u:ℝ}(V:u∈Ioo 0 1):
    HasDerivAt (fun v=>modal s n 0 i (k,g) t v r) (modal s n 1 i (k,g) t u r) u ∧
    HasDerivAt (fun v=>modal s n 1 i (k,g) t v r) (modal s n 2 i (k,g) t u r) u:=
  ⟨((((field_du S U k G.le V).const_mul _).const_mul _).mul_const _),((((field_duu S U k G V).const_mul _).const_mul _).mul_const _)⟩
lemma modal_r (s:ℝ)(n j:ℕ)(p:ModePoint)(t u r:ℝ):
    HasDerivAt (fun v=>modal s n j 0 p t u v) (modal s n j 1 p t u r) r ∧
    HasDerivAt (fun v=>modal s n j 1 p t u v) (modal s n j 2 p t u r) r:=
  ⟨(spherical_dt p.1 r).const_mul _,(spherical_dtt p.1 r).const_mul _⟩

lemma modal_box_cont {s κ b l h e:ℝ}(S:0<s)(U:s<1)(E:0<e)(n j i:ℕ)
    {t u r:ModePoint×ℝ→ℝ}(T:ContinuousOn t (sampleBox s κ b l h))(Z:ContinuousOn u (sampleBox s κ b l h))(R:ContinuousOn r (sampleBox s κ b l h))
    (L:∀z∈sampleBox s κ b l h,e≤u z)(H:∀z∈sampleBox s κ b l h,u z<1):
    ContinuousOn (fun z=>modal s n j i z.1 (t z) (u z) (r z)) (sampleBox s κ b l h):=by
  let B:=sampleBox s κ b l h
  have K:ContinuousOn (fun z:ModePoint×ℝ=>z.1.1) B:=(continuous_fst.comp continuous_fst).continuousOn
  have G:ContinuousOn (fun z:ModePoint×ℝ=>z.1.2) B:=(continuous_snd.comp continuous_fst).continuousOn
  have G0(z:ModePoint×ℝ)(J:z∈B):0≤z.1.2:=J.1.2.1
  have Q:=bulk_jet_cont S U E K G Z G0 L H
  have D:ContinuousOn (fun z:ModePoint×ℝ=>depthJet s j z.1.1 z.1.2 (u z)) B:=by
    rcases j with _|j;exact Q.1;rcases j with _|j;exact Q.2.1;exact Q.2.2
  have C:Continuous (fun p:ℝ×ℝ=>angleJet i p.1 p.2):=by
    rcases i with _|i;exact sphereJet_cont.1;rcases i with _|i;exact sphereJet_cont.2.1;exact sphereJet_cont.2.2
  have M:ContinuousOn (fun z:ModePoint×ℝ=>angleJet i z.1.1 (r z)) B:=C.comp_continuousOn (K.prodMk R)
  have T0:ContinuousOn (fun z:ModePoint×ℝ=>timeJet n z.1.2 (t z)) B:=by unfold timeJet;fun_prop
  have W:ContinuousOn (fun z:ModePoint×ℝ=>(plWeight z.1.1:ℂ)) B:=Complex.continuous_ofReal.comp_continuousOn (plWeight_cont.comp_continuousOn K)
  exact (W.mul (T0.mul D)).mul M

lemma modal_integrable {s κ b u:ℝ}(S:0<s)(U:s<1)(V:u∈Ioo 0 1)(t r:ℝ)(n j i:ℕ):
    IntegrableOn (fun k=>modal s n j i (label s κ k) t u r) (Ioo 0 b):=by
  let Q:=fun p:ModePoint×ℝ=>modal s n j i p.1 t u r
  have F:ContinuousOn Q (sampleBox s κ b 0 1):=modal_box_cont S U V.1 n j i continuousOn_const continuousOn_const continuousOn_const (fun _ _=>le_rfl) (fun _ _=>V.2)
  exact sample_integrable S U (x:=0) (show (0:ℝ)∈Icc 0 1 from ⟨le_refl _,zero_le_one⟩) F
lemma summed_dt {s κ b u:ℝ}(S:0<s)(U:s<1)(V:u∈Ioo 0 1)(t r:ℝ):
    deriv (fun v=>physicalPacket s κ b v u r) t=summed s κ b 1 0 0 t u r ∧
    deriv (deriv (fun v=>physicalPacket s κ b v u r)) t=summed s κ b 2 0 0 t u r:=by
  let f:=fun n:ℕ=>fun z:ModePoint×ℝ=>modal s n 0 0 z.1 z.2 u r
  have C (n:ℕ):ContinuousOn (f n) (sampleBox s κ b (t-1) (t+1)):=modal_box_cont S U V.1 n 0 0 continuous_snd.continuousOn continuousOn_const continuousOn_const (fun _ _=>le_rfl) (fun _ _=>V.2)
  rw[←summed_field];exact sample_jets S U (show t∈Ioo (t-1) (t+1) by constructor <;> linarith) (C 0) (C 1) (C 2)
    (fun k _ y _=>modal_t s 0 0 0 (label s κ k) y u r) (fun k _ y _=>modal_t s 1 0 0 (label s κ k) y u r)
lemma summed_dr {s κ b u:ℝ}(S:0<s)(U:s<1)(V:u∈Ioo 0 1)(t r:ℝ):
    deriv (physicalPacket s κ b t u) r=summed s κ b 0 0 1 t u r ∧
    deriv (deriv (physicalPacket s κ b t u)) r=summed s κ b 0 0 2 t u r:=by
  let f:=fun n:ℕ=>fun z:ModePoint×ℝ=>modal s 0 0 n z.1 t u z.2
  have C (n:ℕ):ContinuousOn (f n) (sampleBox s κ b (r-1) (r+1)):=modal_box_cont S U V.1 0 0 n continuousOn_const continuousOn_const continuous_snd.continuousOn (fun _ _=>le_rfl) (fun _ _=>V.2)
  rw[←summed_field];exact sample_jets S U (show r∈Ioo (r-1) (r+1) by constructor <;> linarith) (C 0) (C 1) (C 2)
    (fun k _ y _=>(modal_r s 0 0 (label s κ k) t u y).1) (fun k _ y _=>(modal_r s 0 0 (label s κ k) t u y).2)
lemma summed_du {s κ a b u:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(V:u∈Ioo 0 1)(t r:ℝ):
    deriv (fun v=>physicalPacket s κ b t v r) u=summed s κ b 0 1 0 t u r ∧
    deriv (deriv (fun v=>physicalPacket s κ b t v r)) u=summed s κ b 0 2 0 t u r:=by
  let l:=u/2;let h:=(1+u)/2;have L:0<l:=half_pos V.1;have H:h<1:=by unfold h;linarith [V.2]
  have X:u∈Ioo l h:=⟨half_lt_self V.1,by unfold h;linarith [V.2]⟩
  let f:=fun n:ℕ=>fun z:ModePoint×ℝ=>modal s 0 n 0 z.1 t z.2 r
  have C (n:ℕ):ContinuousOn (f n) (sampleBox s κ b l h):=modal_box_cont S U L 0 n 0 continuousOn_const continuous_snd.continuousOn continuousOn_const (fun _ Z=>Z.2.1) (fun _ Z=>Z.2.2.trans_lt H)
  have P(k:ℝ)(K:k∈Ioo 0 b)(y:ℝ)(Y:y∈Icc l h):=modal_u S U (W.1.trans_le (W.2.2 _ K).1) k t r 0 0 (u:=y) ⟨L.trans_le Y.1,Y.2.trans_lt H⟩
  rw[←summed_field];exact sample_jets S U X (C 0) (C 1) (C 2) (fun _ K _ Y=>(P _ K _ Y).1) (fun _ K _ Y=>(P _ K _ Y).2)

#print axioms summed_du
end
end AdS4CFT3.Scalar.Thermal
