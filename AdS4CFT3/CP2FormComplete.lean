import AdS4CFT3.CP2FormSplit
import AdS4CFT3.CP2FormCount
import AdS4CFT3.CP2FormL2
/-! Exhaustion, first algebraically and then in the intrinsic L²
horizontal equivariant space.  There is no residual harmonic one-form
block or unconstrained degree-zero gradient. -/
noncomputable section
namespace AdS4CFT3.CP2FormComplete
open CP2OneForm CP2FormBand CP2FormSplit CP2FormL2 ProjectiveSectionL2
theorem onto (m:ℕ):Function.Surjective (step m):=by
 letI (j:ℕ):Module.Finite ℂ (Bi j (j+1)):=ProjectiveBiform.biSpace_finite 2 j (j+1)
 letI (j:ℕ):Module.Finite ℂ (Raw j):=inferInstanceAs (Module.Finite ℂ (Fin 3→Bi j (j+1)))
 letI (j:ℕ):Module.Finite ℂ (Level j):=inferInstanceAs (Module.Finite ℂ ↥(LinearMap.ker (radMap j)))
 letI (a b:ℕ):Module.Free ℂ (CP2FormBand.H a b):=by
   letI:AddCommGroup (CP2FormBand.H a b):=Module.addCommMonoidToAddCommGroup ℂ
   exact Module.Free.of_divisionRing ℂ _
 letI (j:ℕ):Module.Free ℂ (Level j):=by
   letI:AddCommGroup (Level j):=Module.addCommMonoidToAddCommGroup ℂ
   exact Module.Free.of_divisionRing ℂ _
 letI:AddCommGroup (CP2FormBand.H (m+1) (m+1) × CP2FormBand.H m (m+3)):=Module.addCommMonoidToAddCommGroup ℂ
 letI (a b:ℕ):Module.Finite ℂ (CP2FormBand.H a b):=by
   letI:Module.Finite ℂ (Bi a b):=ProjectiveBiform.biSpace_finite 2 a b
   exact inferInstanceAs (Module.Finite ℂ ↥(ProjectiveBiform.harmonicBiforms 2 a b))
 letI:Module.Finite ℂ (Triple m):=inferInstanceAs (Module.Finite ℂ (Level m × CP2FormBand.H (m+1) (m+1) × CP2FormBand.H m (m+3)))
 have r:Module.finrank ℂ (Triple m)=Module.finrank ℂ (Level (m+1)):=by
  rw [show Module.finrank ℂ (Triple m)=Module.finrank ℂ (Level m)+
     (Module.finrank ℂ (CP2FormBand.H (m+1) (m+1))+Module.finrank ℂ (CP2FormBand.H m (m+3))) by
        change Module.finrank ℂ (_×(_×_))=_;rw [Module.finrank_prod,Module.finrank_prod]]
  exact CP2FormCount.increment m
 letI:AddCommGroup (Triple m):=Module.addCommMonoidToAddCommGroup ℂ
 letI:AddCommGroup (Level (m+1)):=Module.addCommMonoidToAddCommGroup ℂ
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℂ) (V:=Triple m) (V₂:=Level (m+1)) (f:=step m) r).mp (step_inj m)
def evaluateVec (v:V):VecL:=fun i=>poly 2 (v i)
def G (m:ℕ) (f:CP2FormBand.H (m+1) (m+1)):VecL:=evaluateVec (grad (m+1) f.val.val)
def C (m:ℕ) (g:CP2FormBand.H m (m+3)):VecL:=evaluateVec (curl g.val.val)
theorem modes (m:ℕ) (v:Level m) (f:CP2FormBand.H (m+1) (m+1)) (g:CP2FormBand.H m (m+3)):
 realize (step m (v,f,g))=realize v+G m f+C m g:=by
 funext i;change poly 2 (rho*val v i+grad (m+1) f.val.val i+curl g.val.val i)=_
 rw [map_add,map_add,radius_one];rfl
theorem complete (W:Submodule ℂ VecL) (hw:IsClosed (W:Set VecL))
 (hG:∀m f,G m f∈W) (hC:∀m g,C m g∈W) (u:VecL) (he:Equivariant u) (hh:Horizontal u):u∈W:=by
 apply dense W hw _ u he hh
 intro m;induction m with
 | zero=>intro v;rw [no_prior_zero v];exact W.zero_mem
 | succ m ih=>
   intro y;obtain ⟨⟨v,f,g⟩,rfl⟩:=onto m y
   rw [modes];exact W.add_mem (W.add_mem (ih v) (hG m f)) (hC m g)
end AdS4CFT3.CP2FormComplete
#print axioms AdS4CFT3.CP2FormComplete.complete
