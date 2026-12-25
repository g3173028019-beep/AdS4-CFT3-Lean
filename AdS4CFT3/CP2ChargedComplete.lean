import AdS4CFT3.CP2ChargedSplit
import AdS4CFT3.CP2FormL2
/-! Exhaustion of the intermediate form grade for the charged CP² spinors
in the genuine horizontal Hopf L² space. The charge-one part has a small
nonempty lowest curl block; losing this block would lose the lowest D4
fermion modes. No elliptic completeness assumption is used. -/
noncomputable section
namespace AdS4CFT3.CP2ChargedComplete
open CP2OneForm CP2ChargedBand CP2ChargedSplit ProjectiveSectionL2 ProjectiveBiform
open CP2FormBand (Bi H)
open CP2FormL2 (VecL Horizontal projOne M projP U)
def equivariant (r:ℕ) (v:VecL):Prop:=∀i,v i∈sector 2 (r:ℤ)
def evalV (v:V):VecL:=fun i=>poly 2 (v i)
def realize {a b:ℕ} (v:Level a b):VecL:=evalV (val v)
def G {a b:ℕ} (f:H a b):VecL:=evalV (grad a f.val.val)
def C {a b:ℕ} (f:H a b):VecL:=evalV (curl f.val.val)
def test {a b:ℕ} (i:Fin 3) (f:Bi a b):Level (a+1) (b+1):=
 ⟨fun j=>⟨projP i f.val j,(Bi (a+1) (b+1)).sub_mem (mixed_raise_mem 2 (by split_ifs <;> simp [f.property]))
   (CP2FormBand.mulW (CP2FormBand.mulZ f.property i) j)⟩,Subtype.ext (CP2FormL2.proj_horizontal i f.val)⟩
theorem projected {a b:ℕ} (i:Fin 3) (f:Bi a b):projOne i (poly 2 f.val)=realize (test i f):=by
 funext j;change _=poly 2 (projP i f.val j)
 rw [CP2FormL2.proj_apply,CP2FormL2.mul_poly,CP2FormL2.mul_poly,projP,map_sub,CP2FormL2.radius_one];split_ifs <;> simp
theorem dense (r:ℕ) (W:Submodule ℂ VecL) (hc:IsClosed (W:Set VecL))
 (hw:∀m (v:Level (r+m) m),realize v∈W) (u:VecL) (he:equivariant r u) (hh:Horizontal u):u∈W:=by
 have all (i:Fin 3) (x:sector 2 (r:ℤ)):projOne i x.val∈W:=by
  let L:sector 2 (r:ℤ)→L[ℂ]VecL:=(projOne i).comp (sector 2 (r:ℤ)).subtypeL
  let N:=W.comap L.toLinearMap
  have nc:IsClosed (N:Set (sector 2 (r:ℤ))):=hc.preimage L.continuous
  letI:CompleteSpace N:=nc.completeSpace_coe
  have full:N=⊤:=by
   apply Submodule.orthogonal_eq_bot_iff.mp
   apply eq_bot_iff.mpr;intro q hq;change q=0;apply Subtype.ext
   apply all_tests 2 q.val
   intro a b v;by_cases h:(r:ℤ)=(a:ℤ)-b
   · have A:a=r+b:=by omega
     subst a
     have ch:=charged 2 v.val.property;rw [←h] at ch
     let v':sector 2 (r:ℤ):=⟨poly 2 v.val.val,ch⟩
     have inN:v'∈N:=by change projOne i (poly 2 v.val.val)∈W;rw [projected];apply hw
     exact (Submodule.mem_orthogonal' _ _).mp hq v' inN
   · exact charge_orthogonal 2 h q.property (charged 2 v.val.property)
  have t:x∈N:=by rw [full];trivial
  exact t
 rw [←CP2FormL2.sum_projection u hh];exact W.sum_mem fun i _=>all i ⟨u i,he i⟩
theorem modes {a b:ℕ} (v:Level a b) (f:H (a+1) b) (g:H a (b+2)):
 realize (step a b (v,f,g))=realize v+G f+C g:=by
 funext i;change poly 2 (rho*val v i+grad (a+1) f.val.val i+curl g.val.val i)=_
 rw [map_add,map_add,CP2FormL2.radius_one];rfl
theorem exhaust (r:ℕ) (W:Submodule ℂ VecL) (hc:IsClosed (W:Set VecL))
  (base:∀v:Level r 0,realize v∈W)
  (hG:∀j (f:H (r+j+1) j),G f∈W) (hC:∀j (g:H (r+j) (j+2)),C g∈W)
  (u:VecL) (he:equivariant r u) (hh:Horizontal u):u∈W:=by
 apply dense r W hc _ u he hh
 intro m;induction m with
 | zero=>exact base
 | succ m ih=>
   intro v;obtain ⟨⟨u,f,g⟩,rfl⟩:=(bijective (r+m) m).2 v
   rw [modes];exact W.add_mem (W.add_mem (ih u) (hG m f)) (hC m g)
def bottom : H 0 1 →ₗ[ℂ]Level 1 0 where
 toFun f:=⟨fun i=>⟨curl f.val.val i,cmem 0 0 f.val i⟩,Subtype.ext (curl_horizontal _)⟩
 map_add' f g:=by apply Subtype.ext;funext i;apply Subtype.ext;fin_cases i <;> simp [curl,mul_add] <;> ring
 map_smul' c f:=by apply Subtype.ext;funext i;apply Subtype.ext;fin_cases i <;> simp [curl,MvPolynomial.smul_eq_C_mul,MvPolynomial.pderiv_C_mul] <;> ring
theorem bottom_bijection:Function.Bijective bottom:=by
 have inj:Function.Injective bottom:=by
  intro f g h
  have E:=congrArg (fun v:Level 1 0=>S (val v)) h
  change S (curl f.val.val)=S (curl g.val.val) at E
  rw [csing,csing] at E
  apply Subtype.ext;apply Subtype.ext
  have a:(-(((0:ℕ):P)+2)*((1:ℕ):P))≠0:=by norm_num
  exact mul_left_cancel₀ a (by simpa [mul_assoc] using E)
 have eq:Module.finrank ℂ (H 0 1)=Module.finrank ℂ (Level 1 0):=by
  have A:=rank 1 0;have B:=harmonic 0 1;omega
 letI:AddCommGroup (H 0 1):=Module.addCommMonoidToAddCommGroup ℂ
 letI:AddCommGroup (Level 1 0):=Module.addCommMonoidToAddCommGroup ℂ
 exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℂ) (f:=bottom) eq).mp inj⟩
theorem realize_zero (a b:ℕ):realize (0:Level a b)=0:=by
 funext i;change poly 2 0=0;exact map_zero _
set_option backward.isDefEq.respectTransparency.types false in
theorem twist_minus_one (W:Submodule ℂ VecL) (hw:IsClosed (W:Set VecL))
   (hG:∀j (f:H (j+1) j),G f∈W) (hC:∀j (g:H j (j+2)),C g∈W)
   (u:VecL) (he:equivariant 0 u) (hh:Horizontal u):u∈W:=by
 apply exhaust 0 W hw _ _ _ u he hh
 · intro v;rw [vanish0 0 v,realize_zero];exact W.zero_mem
 · intro j;rw [Nat.zero_add];exact hG j
 · intro j;rw [Nat.zero_add];exact hC j
set_option backward.isDefEq.respectTransparency.types false in
theorem twist_minus_two (W:Submodule ℂ VecL) (hw:IsClosed (W:Set VecL))
   (hG:∀j (f:H (j+2) j),G f∈W) (hC:∀j (g:H j (j+1)),C g∈W)
   (u:VecL) (he:equivariant 1 u) (hh:Horizontal u):u∈W:=by
 apply exhaust 1 W hw _ _ _ u he hh
 · intro v;obtain ⟨f,rfl⟩:=bottom_bijection.2 v;exact hC 0 f
 · intro j;rw [Nat.add_comm 1 j];exact hG j
 · intro j;rw [Nat.add_comm 1 j];exact hC (j+1)
end AdS4CFT3.CP2ChargedComplete
#print axioms AdS4CFT3.CP2ChargedComplete.twist_minus_one
#print axioms AdS4CFT3.CP2ChargedComplete.twist_minus_two
