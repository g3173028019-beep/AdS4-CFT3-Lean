import AdS4CFT3.MonopoleSquare
/-! Exact weak first-order Dirac eigenspaces of the round magnetic two-sphere.
Nonzero energies are dimensionless λR. The upper component is an isomorphism
onto its entire scalar angular block, not merely a count of formally found roots. -/
noncomputable section
namespace AdS4CFT3.MonopoleDiracSpectrum
open OneLoop.MatrixModes OneLoop.BPS MonopoleWeakCharge MonopoleWeakDirac MonopoleEdgeSpan MonopoleSquare
open scoped InnerProductSpace ComplexConjugate
def eig (p:ℤ) (e:ℝ):Submodule ℂ (Hilb×Hilb) where
  carrier:={x|x.1∈sector (p-1) ∧ x.2∈sector (p+1) ∧
    (∀g:Sm,inner ℂ x.1 (lift (down g))=(e:ℂ)*inner ℂ x.2 (lift g)) ∧
    (∀g:Sm,inner ℂ x.2 (lift (up g))=(e:ℂ)*inner ℂ x.1 (lift g))}
  zero_mem':=⟨(sector _).zero_mem,(sector _).zero_mem,by simp,by simp⟩
  add_mem':=by rintro x y ⟨xu,xd,x1,x2⟩ ⟨yu,yd,y1,y2⟩
               exact ⟨(sector _).add_mem xu yu,(sector _).add_mem xd yd,
                 fun g=>by simp only [Prod.fst_add,Prod.snd_add,inner_add_left,x1 g,y1 g,mul_add],
                 fun g=>by simp only [Prod.fst_add,Prod.snd_add,inner_add_left,x2 g,y2 g,mul_add]⟩
  smul_mem':=by rintro c x ⟨xu,xd,x1,x2⟩
                exact ⟨(sector _).smul_mem c xu,(sector _).smul_mem c xd,
                  fun g=>by simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,x1 g];ring,
                  fun g=>by simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,x2 g];ring⟩
def first (p:ℤ) (e:ℝ):eig p e→ₗ[ℂ]Hilb:=(LinearMap.fst ℂ Hilb Hilb).comp (eig p e).subtype
theorem inject {p:ℤ} {e:ℝ} (hn:e≠0):Function.Injective (first p e):=by
  apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr;intro x hx
  have hfg:x.val.1=0:=hx
  have nd:(e:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hn
  have hd:x.val.2=0:=by
    apply testing_zero;intro z r s
    have h:=x.property.2.2.1 (modeSm z r s)
    rw [hfg,inner_zero_left,lift_mode] at h;exact (mul_eq_zero.mp h.symm).resolve_left nd
  apply Subtype.ext;exact Prod.ext hfg hd
theorem square_on {p:ℤ} {e:ℝ} (v:eig p e):first p e v∈MonopoleSquare.eig (p-1) (e^2):=by
  refine ⟨v.property.1,?_⟩;intro g
  change inner ℂ v.val.1 (lift (down (up g)))=_
  rw [v.property.2.2.1 (up g),v.property.2.2.2 g];push_cast;change _ = (e:ℂ)^2*inner ℂ v.val.1 (lift g);ring
def coeff (r:ℕ) (e:ℝ):ℂ:=(e/((r:ℝ)+1):ℝ)
private theorem c_right (r:ℕ) (e:ℝ):conj (coeff r e)*((r:ℂ)+1)=e:=by
  unfold coeff;rw [Complex.conj_ofReal];push_cast
  have n:(r:ℂ)+1≠0:=by exact_mod_cast (by positivity : (r:ℝ)+1≠0)
  field_simp
private theorem c_left (r s:ℕ) {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    (e:ℂ)*conj (coeff r e)=(s:ℂ)+1:=by
  have hh:(e:ℂ)^2=((r:ℂ)+1)*((s:ℂ)+1):=by exact_mod_cast he
  unfold coeff;rw [Complex.conj_ofReal];push_cast
  have n:(r:ℂ)+1≠0:=by exact_mod_cast (by positivity : (r:ℝ)+1≠0)
  field_simp;linear_combination hh
theorem actual_pair (z:ℂ) (r s:ℕ) {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    (embed (actual z r (s+1)),coeff r e • embed (actual z (r+1) s))∈eig ((r:ℤ)-s) e:=by
  refine ⟨?_,?_,?_,?_⟩
  · convert actual_charge z r (s+1) using 2 <;>push_cast <;>ring
  · apply Submodule.smul_mem;convert actual_charge z (r+1) s using 2 <;>push_cast <;>ring
  · intro g
    change inner ℂ (lift (modeSm z r (s+1))) (lift (down g))=(e:ℂ)*inner ℂ (coeff r e • lift (modeSm z (r+1) s)) (lift g)
    rw [←(adjoints _ _).1,mode_up,Nat.add_one_sub_one,map_smul,inner_smul_left,inner_smul_left,←mul_assoc,c_left r s he];simp
  · intro g
    change inner ℂ (coeff r e • lift (modeSm z (r+1) s)) (lift (up g))=(e:ℂ)*inner ℂ (lift (modeSm z r (s+1))) (lift g)
    rw [inner_smul_left,←(adjoints _ _).2,mode_down,Nat.add_one_sub_one,map_smul,inner_smul_left]
    simp only [Nat.cast_add_one,map_add,map_natCast,map_one,←mul_assoc,c_right]

theorem range_block (r s:ℕ) {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    (first ((r:ℤ)-s) e).range=block (r+(s+1)) (row r (s+1)):=by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have sv:=square_on v
    rw [show (r:ℤ)-s-1=(r:ℤ)-(s+1:ℕ) by push_cast;ring,
        show e^2=(num r (s+1):ℝ) by simpa [num] using he,exact_block] at sv
    exact sv
  · apply block_le;intro z
    have ha:=actual_pair z r s he
    refine ⟨⟨_,ha⟩,?_⟩;simp [first,row]
theorem shell_rank (r s:ℕ) {e:ℝ} (he:e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    Module.finrank ℂ (eig ((r:ℤ)-s) e)=r+s+2:=by
  have nd:e≠0:=by
    intro h;rw [h,zero_pow (by decide)] at he
    have pos:0<((r:ℝ)+1)*((s:ℝ)+1):=by positivity
    exact (ne_of_gt pos) he.symm
  have rankE:=(LinearEquiv.ofInjective _ (inject (p:=(r:ℤ)-s) nd)).finrank_eq
  rw [range_block r s he,rank] at rankE;convert rankE using 1 <;> omega
theorem no_other {p:ℤ} {e:ℝ} (he:e≠0) (hn:¬∃r s:ℕ,p=(r:ℤ)-s ∧ e^2=((r:ℝ)+1)*((s:ℝ)+1)):
    eig p e=⊥:=by
  have ns:MonopoleSquare.eig (p-1) (e^2)=⊥:=MonopoleSquare.no_other (by
    rintro ⟨r,s,hp,ha⟩;cases s with
    | zero=>simp [num] at ha;exact he ha
    | succ s=>exact hn ⟨r,s,by omega,by simpa [num] using ha⟩)
  apply eq_bot_iff.mpr;intro v hv;let u:eig p e:=⟨v,hv⟩
  have h:=square_on u;rw [ns] at h
  have ez:first p e u=first p e 0:=by simpa using h
  exact congrArg Subtype.val (inject he ez)

theorem zero_eig (p:ℤ):eig p 0=(kernel true (p-1)).prod (kernel false (p+1)):=by
  ext x;change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  simp only [Complex.ofReal_zero,zero_mul]
  tauto
end AdS4CFT3.MonopoleDiracSpectrum
#print axioms AdS4CFT3.MonopoleDiracSpectrum.shell_rank
#print axioms AdS4CFT3.MonopoleDiracSpectrum.no_other
