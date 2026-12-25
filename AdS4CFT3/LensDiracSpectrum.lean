import AdS4CFT3.LensDiracBasis
import AdS4CFT3.RPSevenEta
/-! The eigenspaces of the full self-adjoint closed graph are exactly
the computed smooth blocks, not just independent embedded modes.
For the two spin structures on RP⁷ this identifies their full spectral
eta Dirichlet series with the verified continuation. -/
noncomputable section
namespace AdS4CFT3.LensDiracSpectrum
open LensSpinorBlocks LensDiracBasis LensSpinorL2 SpinorEigenDensity HilbertDiagonal
open scoped InnerProductSpace

def eigenSpace (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (z:ℂ):Submodule ℂ (E k t):=
  (op k t R).graph.comap (LinearMap.id.prod (z • LinearMap.id))

theorem basis_eigen (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (i:Index k t):basis k t i∈eigenSpace k t R (frequency R i.1):=by
  change (basis k t i,(frequency R i.1:ℂ) • basis k t i)∈(op k t R).graph
  apply (LinearPMap.mem_graph_iff _).mpr
  exact ⟨⟨basis k t i,vector_mem (basis k t) (fun j=>frequency R j.1) i⟩,rfl,vector_eigen (basis k t) (fun j=>frequency R j.1) i⟩

theorem contains (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (l:Label):block k t l≤eigenSpace k t R (frequency R l):=by
  let S:=eigenSpace k t R (frequency R l)
  have h:(⊤:Submodule ℂ (block k t l))≤S.comap (block k t l).subtype:=by
    rw [←(orthobasis k t l).toBasis.span_eq,Submodule.span_le];rintro _ ⟨a,rfl⟩
    have h':=basis_eigen k t R (⟨l,a⟩:Index k t);rw [basis_at] at h';exact h'
  intro v hv;exact h (show (⟨v,hv⟩:block k t l)∈(⊤:Submodule ℂ (block k t l)) from trivial)

theorem freq_unique {R:ℝ} (hr:R≠0):Function.Injective (frequency R):=by
  have eq (l:Label):2*R*frequency R l+7=rawFreq l:=by
    rcases l with ⟨d,b⟩;cases b <;> simp only [frequency,rawFreq,Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring
  intro l m h;apply freq_inj;rw [←eq,←eq,h]

theorem coordinate_support {k:ℕ} [NeZero k] {t:ℤ} {R:ℝ} {z:ℂ} {x:E k t} (hx:x∈eigenSpace k t R z)
    (i:Index k t) (hne:(frequency R i.1:ℂ)≠z):(basis k t).repr x i=0:=by
  change (x,z • x)∈(op k t R).graph at hx
  obtain ⟨y,hy,he⟩:=(LinearPMap.mem_graph_iff _).mp hx
  change (y.val:E k t)=x at hy;change op k t R y=z • x at he
  have h:=repr_operator (basis k t) (fun j=>frequency R j.1) y i
  change (basis k t).repr (op k t R y) i=(frequency R i.1:ℂ)*(basis k t).repr y.val i at h
  rw [he,hy,map_smul] at h;change z*(basis k t).repr x i=_ at h
  have v:((frequency R i.1:ℂ)-z)*(basis k t).repr x i=0:=by linear_combination -h
  exact (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr hne)

theorem exact_space (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (hr:R≠0) (l:Label):eigenSpace k t R (frequency R l)=block k t l:=by
  apply le_antisymm _ (contains k t R l);intro x hx
  apply ((basis k t).hasSum_repr x).mem (block k t l).isClosed_of_finiteDimensional
  intro i;by_cases e:i.1=l
  · apply (block k t l).smul_mem;rw [basis_at,←e];exact (orthobasis k t i.1 i.2).property
  · have ne:(frequency R i.1:ℂ)≠(frequency R l:ℂ):=by exact_mod_cast (fun h=>e (freq_unique hr h))
    rw [coordinate_support hx i ne,zero_smul];exact (block k t l).zero_mem

theorem no_other_eigenvalues (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (z:ℂ)
    (hn:∀i:Index k t,(frequency R i.1:ℂ)≠z):eigenSpace k t R z=⊥:=by
  apply le_antisymm _ bot_le;intro x hx;change x=0;apply (basis k t).repr.injective
  ext i;rw [coordinate_support hx i (hn i),map_zero];rfl

theorem multiplicity (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (hr:R≠0) (l:Label):
    Module.finrank ℂ (eigenSpace k t R (frequency R l))=count k t l:=by rw [exact_space k t R hr];exact rank k t l

def fullSigned (t:ℤ) (R:ℝ) (d:ℕ):ℤ:=
  (Module.finrank ℂ (eigenSpace 2 t R (frequency R (d,false))):ℤ)-Module.finrank ℂ (eigenSpace 2 t R (frequency R (d,true)))
theorem full_signed (t:ℤ) {R:ℝ} (hr:R≠0) (d:ℕ):fullSigned t R d=RPSevenDirac.signed t d:=by
  rw [fullSigned,multiplicity 2 t R hr,multiplicity 2 t R hr];rfl

theorem eta_full {R:ℝ} (hR:0<R) (alt:Bool):
    (∀s:ℂ,7<s.re→HasSum (fun d:ℕ=>(fullSigned (if alt then 1 else 0) R d:ℂ)*
      ((R:ℂ)/(RPSevenMellinSum.mass d:ℂ))^s) (RPSevenEta.spectral alt R s)) ∧
    (∀s:ℂ,-1<s.re→DifferentiableAt ℂ (RPSevenEta.spectral alt R) s) ∧
    RPSevenEta.spectral alt R 0=(if alt then (1/16:ℂ) else -1/16):=by
  refine ⟨?_,fun _ hs=>RPSevenEta.analytic hR alt hs,?_⟩
  · intro s hs;simp only [full_signed _ hR.ne'];exact RPSevenEta.series_at_radius hR alt hs
  · cases alt;exact (RPSevenEta.spin_eta _).1;exact (RPSevenEta.spin_eta _).2

end AdS4CFT3.LensDiracSpectrum
#print axioms AdS4CFT3.LensDiracSpectrum.exact_space
#print axioms AdS4CFT3.LensDiracSpectrum.eta_full
