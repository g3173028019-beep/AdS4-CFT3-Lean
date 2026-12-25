import AdS4CFT3.MellinWardCertificate
import AdS4CFT3.MellinWardContinuation
/-! # Global sufficiency and uniqueness of the N=8 Ward bootstrap
The two root coefficients are related by s↔t crossing. Deriving that
transformation avoids a second independent giant polynomial certificate.
The exceptional projective R coordinate b=1 follows by continuity. -/
namespace AdS4CFT3.MellinWardCertificate
open MellinWard MellinWardAlgebra MellinWardAnsatz MellinGrid Filter
open scoped Topology
noncomputable section
def flip (P:Quad ℂ):Quad ℂ:=⟨P.zz,P.yz,P.xz,P.yy,P.xy,P.xx⟩
def crosses (M:ℂ→ℂ→Quad ℂ):=∀s t,M t s=flip (M s t)
theorem shape_cross (q:Par ℂ) (f:ℂ→ℂ) : crosses (shape q f):=by
  intro s t;unfold shape flip
  rw [show 4-t-s=4-s-t by ring];congr 1 <;>unfold vbar gbar <;>ring

theorem trans00 (s t b:ℂ) (P:Quad ℂ) (hb:b-1≠0) :
    a00 s t b P+b00 s t b P= -(b-1)^2*a00 t s (b/(b-1)) (flip P):=by
  unfold a00 b00 flip;field_simp [hb];ring
theorem trans01 (s t b:ℂ) (P:Quad ℂ) (hb:b-1≠0) :
    b01 s t b P= -(b-1)^2*a10 t s (b/(b-1)) (flip P):=by
  unfold b01 a10 flip;field_simp [hb];ring
theorem trans02 (s t b:ℂ) (P:Quad ℂ) (hb:b-1≠0) :
    b02 s t b P= -(b-1)^2*a20 t s (b/(b-1)) (flip P):=by
  unfold b02 a20 flip;field_simp [hb];ring
theorem trans11 (s t b:ℂ) (P:Quad ℂ) (hb:b-1≠0) :
    -a11 s t b P= -(b-1)^2*a11 t s (b/(b-1)) (flip P):=by
  unfold a11 flip;field_simp [hb];ring

theorem swap_ward (M:ℂ→ℂ→Quad ℂ) (h:crosses M) (s t b:ℂ) (hb:b≠1) :
    ward₀ M s t b+ward₁ M s t b= -(b-1)^2*ward₀ M t s (b/(b-1)) :=by
  let u:=4-s-t
  have h':4-t-s=u:=by dsimp only [u];ring
  have hs:r11 t s u=r11 s t u:=by unfold r11;ring
  have hn:=sub_ne_zero.mpr hb
  simp only [ward₀,ward₁]
  rw [h',hs,h s t,h s (t-2),h s (t-4),h (s-2) (t-2)]
  linear_combination trans00 s t b (M s t) hn + r10 t u*trans01 s t b (M s (t-2)) hn +
    r20 t u*trans02 s t b (M s (t-4)) hn+r11 s t u*trans11 s t b (M (s-2) (t-2)) hn

theorem ward₀_phys (l s t u b:ℂ) (h:s+t+u=4) (hs:good s) (ht:good t) (hu:good u) :
    ward₀ (shape (phys l) fn) s t b=0 :=
  (reduce l s t u b h hs ht hu).1.trans (branch0 _ _ _ _ _ _ _ _ (chart h hs ht hu))

/-- Both Ward coefficients vanish identically on the generic meromorphic
sheet, for every R coordinate, using the actual infinite exchange sums. -/
theorem satisfies (l s t u b:ℂ) (h:s+t+u=4) (hs:good s) (ht:good t) (hu:good u) :
    ward₀ (shape (phys l) fn) s t b=0 ∧ ward₁ (shape (phys l) fn) s t b=0 :=by
  refine ⟨ward₀_phys l s t u b h hs ht hu,?_⟩
  let M:=shape (phys l) fn
  have away (a:ℂ) (ha:a≠1):ward₁ M s t a=0:=by
    have hv:=swap_ward M (shape_cross _ _) s t a ha
    change ward₀ (shape (phys l) fn) s t a+_= -_ * ward₀ (shape (phys l) fn) t s _ at hv
    rw [ward₀_phys l s t u a h hs ht hu,ward₀_phys l t s u _ (by linear_combination h) ht hs hu,zero_add,mul_zero] at hv
    exact hv
  by_cases hb:b=1
  · subst b
    have hc:ContinuousAt (fun v=>ward₁ M s t v) 1:=by unfold ward₁ b00 b01 b02 a10 a11 a20;fun_prop
    have hz:Tendsto (fun v=>ward₁ M s t v) (𝓝[≠] (1:ℂ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (away v hv).symm
    exact tendsto_nhds_unique (hc.continuousWithinAt.tendsto (s:={(1:ℂ)}ᶜ)) hz
  · exact away b hb
def Ward (q:Par ℂ):Prop:=∀s t b:ℂ,good s→good t→good (4-s-t)→
  ward₀ (shape q fn) s t b=0 ∧ ward₁ (shape q fn) s t b=0

theorem bootstrap (q:Par ℂ):Ward q ↔ q=phys q.sc :=by
  constructor
  · intro h;exact MellinWardContinuation.global_unique q (fun s t b hs ht hu=>(h s t b hs ht hu).1)
  · intro eqn s t b hs ht hu;rw [eqn];exact satisfies _ _ _ _ _ (by ring) hs ht hu

/-- Uniquely normalized interacting four-point, inside the classical
two-derivative ansatz. The external normalization is the previously
integrated separated stress OPE, not a value supplied for λ. -/
theorem normalized (q:Par ℂ) (ct:ℝ) :
    Ward q ∧ (∀σ τ:ℂ,MellinNormalization.coeff q.sc 1 σ τ=(64/ct:ℝ)*StressGlue.Y₁₁ σ τ)
      ↔ q=phys (MellinNormalization.coupling ct:ℂ) :=by
  rw [bootstrap,MellinNormalization.unique];constructor
  · rintro ⟨hq,hs⟩;rw [hq,hs]
  · intro h;rw [h];exact ⟨rfl,rfl⟩
#print axioms satisfies
#print axioms normalized
end
end AdS4CFT3.MellinWardCertificate
