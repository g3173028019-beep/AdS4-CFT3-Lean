import AdS4CFT3.LensFlatLine
/-! Coherent unitary local systems and their actual continuous
sections. A section is continuous exactly when every local flat
covering frame has continuous coefficient. The pullback realizes these
sections as the previously defined isotypic subspace upstairs. -/
noncomputable section
namespace AdS4CFT3.LensFlatSections
open Gravity LensCover LensWinding LensFlatLine HopfWeightedDensity
open scoped Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
theorem identity {k:ℕ} [NeZero k] (t:ℤ) {x:Lens k} (f:line k t x):carry t (.refl x) f=f:=by
  apply Subtype.ext;funext e
  have h:=carry_parallel t (.refl x) e f
  change frame t e (carry t (.refl x) f)=frame t e f
  simpa only [shuttle,IsCoveringMap.monodromy_refl,id_eq] using h
theorem compose {k:ℕ} [NeZero k] (t:ℤ) {x y z:Lens k} (γ:Path.Homotopic.Quotient x y) (δ:Path.Homotopic.Quotient y z)
    (f:line k t x):carry t (γ.trans δ) f=carry t δ (carry t γ f):=by
  obtain ⟨p,h⟩:=Quotient.exists_rep x
  let e:Fiber k x:=⟨p,h⟩
  apply (frame t (shuttle (γ.trans δ) e)).injective;rw [carry_parallel]
  rw [show shuttle (γ.trans δ) e=shuttle δ (shuttle γ e) from (lens_cover k).monodromy_trans_apply γ δ e,carry_parallel,carry_parallel]

abbrev Field (k:ℕ) [NeZero k] (t:ℤ):=∀x:Lens k,line k t x
def pull {k:ℕ} [NeZero k] {t:ℤ} (s:Field k t) (u:SevenSphere):ℂ:= (s (projection k u)).val ⟨u,rfl⟩
theorem pull_at {k:ℕ} [NeZero k] {t:ℤ} (s:Field k t) {x:Lens k} (e:Fiber k x):pull s e.val=(s x).val e:=by
  rcases e with ⟨p,h⟩;change projection k p=x at h;subst x;rfl
theorem pull_weight {k:ℕ} [NeZero k] {t:ℤ} (s:Field k t) (g:HopfGroup k) (u:SevenSphere):
    pull s (g • u)=weight t g*pull s u:=by
  let e:Fiber k (projection k u):=⟨u,rfl⟩
  change pull s (act g e).val=weight t g*pull s e.val
  rw [pull_at,pull_at,(s (projection k u)).property]
def sections (k:ℕ) [NeZero k] (t:ℤ):Submodule ℂ (Field k t) where
  carrier:={s | Continuous (pull s)}
  zero_mem':=continuous_const
  add_mem' {a b} A B:=by change Continuous (fun u=>pull a u+pull b u);exact A.add B
  smul_mem' c f A:=by change Continuous (fun u=>c*pull f u);exact A.const_mul c

theorem local_frames {k:ℕ} [NeZero k] {t:ℤ} (s:Field k t):
    s∈sections k t ↔ ∀E:OpenPartialHomeomorph SevenSphere (Lens k),projection k=E →
      ContinuousOn (pull s ∘ E.symm) E.target:=by
  constructor
  · intro h E _;exact (show Continuous (pull s) from h).comp_continuousOn E.symm.continuousOn
  · intro h;change Continuous (pull s);rw [continuous_iff_continuousAt];intro p
    obtain ⟨E,hp,he⟩:=(lens_cover k).isLocalHomeomorph p
    have ht:=E.map_source hp
    have A:ContinuousAt (pull s ∘ E.symm) (E p):=(h E he).continuousAt (E.open_target.mem_nhds ht)
    have B:=A.comp (E.continuousAt hp)
    apply B.congr_of_eventuallyEq
    filter_upwards [E.open_source.mem_nhds hp] with q hq
    change pull s q=pull s (E.symm (E q));rw [E.left_inv hq]

def descending {k:ℕ} [NeZero k] {t:ℤ} (f:sector k t):Field k t:=fun x=>
  ⟨fun e=>f.val e.val,fun g e=>f.property g e.val⟩
def sectionEquiv (k:ℕ) [NeZero k] (t:ℤ):sections k t≃ₗ[ℂ]sector k t where
  toFun s:=⟨⟨pull s.val,s.property⟩,pull_weight s.val⟩
  invFun f:=⟨descending f,f.val.continuous⟩
  left_inv s:=by apply Subtype.ext;funext x;apply Subtype.ext;funext e;exact pull_at s.val e
  right_inv f:=by apply Subtype.ext;ext e;rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

end AdS4CFT3.LensFlatSections
#print axioms AdS4CFT3.LensFlatSections.compose
#print axioms AdS4CFT3.LensFlatSections.local_frames
#print axioms AdS4CFT3.LensFlatSections.sectionEquiv
