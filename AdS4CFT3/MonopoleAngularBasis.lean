import AdS4CFT3.MonopoleAngularRotation
import AdS4CFT3.MonopoleDiracSpectrum
/-! Charge-resolved **bases** of the angular eigenspaces.  Left rotation
weights are simultaneous for both members of every nonzero doublet;
each of the surviving |p| chiral modes has weight 2j−(|p|−1). -/
noncomputable section
namespace AdS4CFT3.MonopoleAngularBasis
open OneLoop.MatrixModes MonopoleWeakCharge MonopoleEdgeSpan MonopoleAngularRotation MonopoleDiracSpectrum
open scoped BigOperators
def v (l:ℕ) (r j:Fin (l+1)):Hilb:=embed (Y l (r,j))
theorem independent (l:ℕ) (r:Fin (l+1)):LinearIndependent ℂ (v l r):=by
  have h:LinearIndependent ℂ (fun j:Fin (l+1)=>Y l (r,j)):=(shell_independent l).comp (fun j=>(r,j)) (by intro a b e;exact congrArg Prod.snd e)
  exact h.map' embed.toLinearMap (LinearMap.ker_eq_bot.mpr faithful)
def basis (l:ℕ) (r:Fin (l+1)):Module.Basis (Fin (l+1)) ℂ (block l r):=Module.Basis.span (independent l r)
theorem basis_val (l:ℕ) (r j:Fin (l+1)):(basis l r j).val=v l r j:=Module.Basis.coe_span_apply (independent l r) j
theorem genuine_basis (g:Circle) (l:ℕ) (r j:Fin (l+1)):
    MonopoleAngularRotation.U g (basis l r j).val=(g:ℂ)^(angular l j.val) • (basis l r j).val:=by
  rw [basis_val];exact U_mode g l r j
theorem edge_spaces (n:ℕ):MonopoleWeakDirac.kernel true ((n+1:ℕ)-1:ℤ)=block n (Fin.last n) ∧
    MonopoleWeakDirac.kernel false (-((n+1:ℕ):ℤ)+1)=block n 0:=by
  constructor
  · simpa using MonopoleIndex.up_nonnegative n
  · rw [show -((n+1:ℕ):ℤ)+1= -(n:ℤ) by push_cast;ring,MonopoleIndex.down_nonpositive]
def l (r s:ℕ):ℕ:=r+(s+1)
def aRow (r s:ℕ):Fin (l r s+1):=⟨r,by unfold l;omega⟩
def bRow (r s:ℕ):Fin (l r s+1):=⟨r+1,by unfold l;omega⟩
def pairV (r s:ℕ) (e:ℝ) (j:Fin (l r s+1)):Hilb×Hilb:=
  (v _ (aRow r s) j,coeff r e • v _ (bRow r s) j)
private theorem expandRow (d:ℕ) (r:Fin (d+1)) (j:Fin (d+1)):
    v d r j=∑i:Fin (d+1),weight d j.val i • embed (actual (node i) r.val (d-r.val)):=by
  change embed ((OneLoop.MatrixModes.p qa qb qc qd r.val (d-r.val)).coeff j.val)=_
  rw [interpolation_le d _ _ _ (by have:=r.isLt;omega),map_sum];simp only [map_smul,weight]
theorem pair_mem (r s:ℕ) {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)) (j:Fin (l r s+1)):
    pairV r s e j∈eig ((r:ℤ)-s) e:=by
  have ea:l r s-(aRow r s).val=s+1:=by change r+(s+1)-r=s+1;omega
  have eb:l r s-(bRow r s).val=s:=by change r+(s+1)-(r+1)=s;omega
  have val:pairV r s e j=∑i:Fin (l r s+1),weight _ j.val i •
      (embed (actual (node i) r (s+1)),coeff r e • embed (actual (node i) (r+1) s)):=by
    apply Prod.ext
    · change v _ (aRow r s) j=_;rw [expandRow,ea,Prod.fst_sum];rfl
    · change coeff r e • v _ (bRow r s) j=_;rw [expandRow,eb,Finset.smul_sum];simp only [Prod.snd_sum,Prod.smul_snd]
      apply Finset.sum_congr rfl;intro i _;exact smul_comm _ _ _
  rw [val];apply Submodule.sum_mem;intro i _;exact (eig _ _).smul_mem _ (actual_pair _ r s he)
def Evec {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)) (j:Fin (l r s+1)):eig ((r:ℤ)-s) e:=⟨pairV r s e j,pair_mem r s he j⟩
theorem eval_first {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)) (j):
    first _ _ (Evec he j)=v _ (aRow r s) j:=rfl
theorem eind {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):LinearIndependent ℂ (Evec he):=by
  apply Fintype.linearIndependent_iff.mpr;intro c hc j
  have eq:=congrArg (first ((r:ℤ)-s) e) hc
  simp only [map_sum,map_smul,map_zero,eval_first] at eq
  exact Fintype.linearIndependent_iff.mp (independent _ (aRow r s)) c eq j
theorem espan {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    ⊤≤Submodule.span ℂ (Set.range (Evec he)):=by
  intro x _
  have hn:e≠0:=by intro h;rw [h,zero_pow (by decide)] at he;exact (ne_of_gt (by positivity : 0<((r:ℝ)+1)*((s:ℝ)+1))) he.symm
  have fmem:first _ _ x∈block (l r s) (aRow r s):=by
    change first ((r:ℤ)-s) e x∈block (r+(s+1)) (MonopoleSquare.row r (s+1))
    rw [←range_block r s he];exact ⟨x,rfl⟩
  let x0:block (l r s) (aRow r s):=⟨first _ _ x,fmem⟩
  let B:=basis (l r s) (aRow r s)
  have Z:∑j,B.repr x0 j • v (l r s) (aRow r s) j=first _ _ x:=by
    have H:=congrArg Subtype.val (B.sum_repr x0)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,B,basis_val,x0] using H
  have eq:∑j,B.repr x0 j • Evec he j=x:=by
    apply inject hn;rw [map_sum];simp only [map_smul,eval_first];exact Z
  rw [←eq];apply Submodule.sum_mem;intro j _;exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
def pairBasis {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    Module.Basis (Fin (l r s+1)) ℂ (eig ((r:ℤ)-s) e):=Module.Basis.mk (eind he) (espan he)
theorem pairBasis_val {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)) (j:Fin (l r s+1)):
    (pairBasis he j).val=pairV r s e j:=by rw [pairBasis,Module.Basis.mk_apply];rfl
theorem pair_character (g:Circle) {r s:ℕ} {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)) (j:Fin (l r s+1)):
    (MonopoleAngularRotation.U g (pairBasis he j).val.1,MonopoleAngularRotation.U g (pairBasis he j).val.2)=
      (g:ℂ)^(angular (l r s) j.val) • (pairBasis he j).val:=by
  rw [pairBasis_val];unfold pairV v;rw [map_smul,U_mode,U_mode];apply Prod.ext
  · rfl
  · exact smul_comm _ _ _
end AdS4CFT3.MonopoleAngularBasis
#print axioms AdS4CFT3.MonopoleAngularBasis.pair_character
