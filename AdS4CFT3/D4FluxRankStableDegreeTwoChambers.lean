import AdS4CFT3.D4FluxMagneticColorCompression
import AdS4CFT3.D4FluxLevelOneWeightOneSupport

/-! # Stable six-chamber support of the ordinary level-one weight-one index

For N≥2, the magnetic bound compresses an allowed cocharacter to
two colors. Its ordered representative is characterized by the
same six possibilities as at N=2, with exactly N−2 zeros added.
The total signed charge and second magnetic moment distinguish
all six even after padding and independent Weyl relabels. Thus
there is no orbit multiplicity from choices of which colors
carry the monopole; the centralizer of each orbit is already in
the fixed-sector trace. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankStableDegreeTwoChambers
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxCompleteIndexFiniteSum (summand full Sector)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxDisjointResidualColorBlocks (join l r left_flux right_flux)
open D4FluxIndexPerturbativeWindow (high_cost matched_cost diagonal)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxIndexWeylChamberIntegral (canonical chamber ordered)
open D4FluxIndexWeylRelabel (Weyl)
open D4FluxLevelOneWeightOneSupport (six pair)
def lift {n:ℕ} (t:ℕ) (p:Weyl n):Weyl (n+t):=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p (Equiv.refl (Fin t))).trans finSumFinEquiv)
theorem conjugate_join {n t:ℕ} (u:Flux n) (v:Flux t) (p:Weyl n):
    join (u ∘ p) v=(join u v) ∘ lift t p := by
  funext i;obtain ⟨a,rfl⟩:=finSumFinEquiv.surjective i;cases a <;>simp [lift,join]
theorem already {n:ℕ} (u:Flux n) (U:Antitone u):chamber u=u:=
  Tuple.unique_antitone (σ:=Tuple.sortDesc u) (τ:=1) (ordered u) U
def moment {n:ℕ} (f:ℤ→ℤ) (m:Flux n):ℤ:=∑i,f (m i)
theorem relabel {n:ℕ} (f:ℤ→ℤ) (m:Flux n) (p:Weyl n):moment f (m ∘ p)=moment f m:=
  Equiv.sum_comp p (fun i=>f (m i))
theorem moment_chamber {n:ℕ} (f:ℤ→ℤ) (m:Flux n):moment f (chamber m)=moment f m:=relabel _ _ _
theorem padded {n:ℕ} (t:ℕ) (f:ℤ→ℤ) (F:f 0=0) (m:Flux n):moment f (join m (0:Flux t))=moment f m:=by
  unfold moment;rw [D4FluxDisjointResidualColorBlocks.sum];simp only [left_flux,right_flux,Pi.zero_apply,F,Finset.sum_const_zero,add_zero]
def cochar (t:ℕ) (i:Fin 6):Flux (2+t):=chamber (join (six i) (0:Flux t))
def image (t:ℕ) (i:Fin 6):Sector (2+t):=(cochar t i,cochar t i)
theorem distinguish (i j:Fin 6) (H:moment id (six i)=moment id (six j))
    (S:moment (fun z=>z^2) (six i)=moment (fun z=>z^2) (six j)):i=j:=by
  fin_cases i <;>fin_cases j <;>first |rfl |(norm_num [moment,Fin.sum_univ_two,six,pair] at H <;>norm_num [moment,Fin.sum_univ_two,six,pair] at S)
theorem injective (t:ℕ):Function.Injective (image t) := by
  intro i j e;have q:=congrArg (fun z:Sector (2+t)=>z.1) e
  change cochar t i=cochar t j at q
  have invariant (f:ℤ→ℤ) (F:f 0=0):moment f (six i)=moment f (six j):=by
    have v:=congrArg (moment f) q;simpa only [cochar,moment_chamber,padded t f F] using v
  exact distinguish i j (invariant id rfl) (invariant (fun z=>z^2) (by norm_num))
theorem allowed (t:ℕ) (m:Flux (2+t)) (M:Antitone m) (a b:ℂ)
    (H:D4FluxCompleteIndexFiniteSum.atDegree 2 1 m m a b≠0):∃i:Fin 6,m=cochar t i := by
  obtain ⟨p,u,E⟩:=D4FluxMagneticColorCompression.two_colors m a b H
  let v:=chamber u
  have O:Antitone v:=ordered u
  have moment_eq (f:ℤ→ℤ) (F:f 0=0):moment f v=moment f m:=by
    rw [←relabel f m p,E,padded t f F];exact moment_chamber f u
  have L:|v 0|+|v 1|≤2:=by
    have B:=matched_cost 2 1 m a b H;have Q:=moment_eq abs (by simp)
    change (∑i,|v i|)=size m at Q;rw [Fin.sum_univ_two] at Q;rw [Q];exact_mod_cast (by simpa using B : size m≤2)
  have P:(2:ℤ)∣2-(v 0+v 1):=by
    have Q:=moment_eq id rfl;change (∑i,v i)=∑i,m i at Q;rw [Fin.sum_univ_two] at Q;rw [Q]
    by_contra N;apply H;rw [diagonal];apply D4FluxArbitraryGNOSectorParity.vanishes;simpa using N
  have A:=D4FluxLevelOneWeightOneSupport.arithmetic (v 0) (v 1) (O (by decide:(0:Fin 2)≤1)) L P
  have V:∃i:Fin 6,v=six i:=by
    have ext:=D4FluxLevelOneWeightOneSupport.extra v
    rcases A with h|h|h|h|h|h
    all_goals rw [h.1,h.2] at ext
    · exact ⟨0,ext⟩
    · exact ⟨1,ext⟩
    · exact ⟨2,ext⟩
    · exact ⟨3,ext⟩
    · exact ⟨4,ext⟩
    · exact ⟨5,ext⟩
  obtain ⟨i,h⟩:=V;refine ⟨i,?_⟩
  calc m=chamber m:=(already m M).symm
       _=chamber (join u (0:Flux t)):=by rw [←E,canonical]
       _=chamber (join v 0):=by rw [show v=u ∘ Tuple.sortDesc u from rfl,conjugate_join,canonical]
       _=cochar t i:=by rw [h];rfl
theorem finite_trace (t:ℕ) (a b:ℂ):full (2+t) 1 2 a b=∑i:Fin 6,projected 2 1 (cochar t i) (cochar t i) a b := by
  classical
  let S:=Finset.univ.image (image t)
  have only (z:Sector (2+t)) (N:summand 2 1 a b z≠0):z∈S:=by
    have e:z.1=z.2:=by by_contra ne;exact N (high_cost 2 1 a b z (by decide) ne)
    rcases z with ⟨m,v⟩;change m=v at e;subst v;unfold summand at N;split at N
    · rename_i O;obtain ⟨i,rfl⟩:=allowed t m O.1 a b N
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · contradiction
  have h:full (2+t) 1 2 a b=∑z∈S,summand 2 1 a b z:=tsum_eq_sum (fun z N=>by by_contra ne;exact N (only z ne))
  rw [h,show S=Finset.univ.image (image t) from rfl,Finset.sum_image (injective t).injOn]
  apply Finset.sum_congr rfl;intro i _;simp [summand,image,cochar,ordered,diagonal]
end AdS4CFT3.D4FluxRankStableDegreeTwoChambers
#print axioms AdS4CFT3.D4FluxRankStableDegreeTwoChambers.finite_trace
