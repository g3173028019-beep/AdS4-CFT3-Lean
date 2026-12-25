import AdS4CFT3.MonopoleDiracSpectrum
/-! Signed Landau levels, including density in the entire charged Hilbert
space. In particular there is no undetected continuous spectral sector. -/
noncomputable section
namespace AdS4CFT3.MonopoleLandau
open OneLoop.MatrixModes MonopoleWeakCharge MonopoleWeakDirac MonopoleEdgeSpan MonopoleDiracSpectrum
open scoped InnerProductSpace
def overlap (x y:Hilb×Hilb):ℂ:=inner ℂ x.1 y.1+inner ℂ x.2 y.2
private theorem orth_doublet {p:ℤ} (x:Hilb×Hilb)
    (ho:∀e:ℝ,∀y∈eig p e,overlap x y=0) (z:ℂ) (r s:ℕ) (hp:p=(r:ℤ)-s):
    inner ℂ x.1 (embed (actual z r (s+1)))=0 ∧ inner ℂ x.2 (embed (actual z (r+1) s))=0:=by
  subst p
  let e:=Real.sqrt (((r:ℝ)+1)*((s:ℝ)+1))
  have ep:0<e:=Real.sqrt_pos.mpr (by positivity)
  have he:e^2=((r:ℝ)+1)*((s:ℝ)+1):=Real.sq_sqrt (by positivity)
  have h:=ho e _ (actual_pair z r s he)
  have k:=ho (-e) _ (actual_pair z r s (by simpa only [neg_sq] using he))
  have neg:coeff r (-e)= -(coeff r e):=by simp [coeff];ring
  change inner ℂ x.1 _+inner ℂ x.2 (coeff r e • _)=0 at h
  change inner ℂ x.1 _+inner ℂ x.2 (coeff r (-e) • _)=0 at k
  rw [inner_smul_right] at h
  rw [inner_smul_right,neg,neg_mul] at k
  have nz:coeff r e≠0:=Complex.ofReal_ne_zero.mpr (div_ne_zero ep.ne' (by positivity))
  constructor
  · linear_combination (h+k)/2
  · apply (mul_eq_zero.mp (show coeff r e*inner ℂ x.2 (embed (actual z (r+1) s))=0 by linear_combination (h-k)/2)).resolve_left nz

theorem complete (p:ℤ) (x:Hilb×Hilb) (xu:x.1∈sector (p-1)) (xd:x.2∈sector (p+1))
    (ho:∀e:ℝ,∀y∈eig p e,overlap x y=0):x=0:=by
  apply Prod.ext
  · apply testing_zero;intro z r s
    by_cases hc:p-1=(r:ℤ)-s
    · cases s with
      | succ s=>exact (orth_doublet x ho z r s (by omega)).1
      | zero=>
        have mem:(embed (actual z r 0),0)∈eig p 0:=by
          rw [zero_eig];constructor
          · rw [show p-1=(r:ℤ) by omega];exact up_edge z r
          · exact (kernel false _).zero_mem
        simpa [overlap] using ho 0 _ mem
    · exact MonopoleWeakCharge.orthogonal hc xu (actual_charge z r s)
  · apply testing_zero;intro z r s
    by_cases hc:p+1=(r:ℤ)-s
    · cases r with
      | succ r=>exact (orth_doublet x ho z r s (by omega)).2
      | zero=>
        have mem:(0,embed (actual z 0 s))∈eig p 0:=by
          rw [zero_eig];constructor
          · exact (kernel true _).zero_mem
          · rw [show p+1= -(s:ℤ) by omega];exact down_edge z s
        simpa [overlap] using ho 0 _ mem
    · exact MonopoleWeakCharge.orthogonal hc xd (actual_charge z r s)

def rise (p:ℤ) (n:ℕ):ℕ:=n+p.toNat
def fall (p:ℤ) (n:ℕ):ℕ:=n+(-p).toNat
def level (p:ℤ) (n:ℕ):ℝ:=Real.sqrt (((n:ℝ)+1)*((n:ℝ)+1+p.natAbs))
def copies (p:ℤ) (n:ℕ):ℕ:=2*(n+1)+p.natAbs
theorem level_pos (p:ℤ) (n:ℕ):0<level p n:=Real.sqrt_pos.mpr (by positivity)
theorem level_sq (p:ℤ) (n:ℕ):(level p n)^2=((n:ℝ)+1)*((n:ℝ)+1+p.natAbs):=Real.sq_sqrt (by positivity)
theorem weight (p:ℤ) (n:ℕ):(rise p n:ℤ)-fall p n=p:=by unfold rise fall;omega
theorem param {r s:ℕ} {p:ℤ} (hp:p=(r:ℤ)-s):∃n,r=rise p n ∧ s=fall p n:=by
  refine ⟨min r s,?_⟩;unfold rise fall;omega
theorem square (p:ℤ) (n:ℕ):(level p n)^2=((rise p n:ℝ)+1)*((fall p n:ℝ)+1):=by
  rw [level_sq];cases p <;>simp [rise,fall] <;>ring_nf <;>simp
theorem degree (p:ℤ) (n:ℕ):rise p n+fall p n+2=copies p n:=by cases p <;>simp [rise,fall,copies] <;>omega
theorem signed_rank (p:ℤ) (n:ℕ):Module.finrank ℂ (eig p (level p n))=copies p n ∧
    Module.finrank ℂ (eig p (-(level p n)))=copies p n:=by
  have a:=shell_rank _ _ (square p n);have b:=shell_rank _ _ (e:=-(level p n)) (by rw [neg_sq,square])
  rw [weight,degree] at a b;exact ⟨a,b⟩
theorem nonzero_spectrum {e:ℝ} (p:ℤ) (he:e≠0):eig p e≠⊥ ↔ ∃n,e=level p n ∨ e= -(level p n):=by
  constructor
  · intro hn
    by_contra! h
    apply hn;apply no_other he
    rintro ⟨r,s,hp,hu⟩
    obtain ⟨n,rfl,rfl⟩:=param hp
    rw [←square] at hu
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hu).elim (h n).1 (h n).2
  · rintro ⟨n,h|h⟩
    · rw [h];intro hb;have a:=(signed_rank p n).1;rw [hb] at a;simp [copies] at a;omega
    · rw [h];intro hb;have a:=(signed_rank p n).2;rw [hb] at a;simp [copies] at a;omega
end AdS4CFT3.MonopoleLandau
#print axioms AdS4CFT3.MonopoleLandau.complete
#print axioms AdS4CFT3.MonopoleLandau.nonzero_spectrum
