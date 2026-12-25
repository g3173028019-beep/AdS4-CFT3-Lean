import AdS4CFT3.TwistedABJMCompletePairedPhase
/-! # Explicit primitive Wilson projectors on every occupied paired Bethe orbit
The Wilson loops are the two physical winding traces ∑x^m and ∑y^m.
A k-mode Fourier projector reads one occupation number of either node.
The product of the N probes on each target spectrum selects the *entire*
unordered Weyl orbit, because all compared spectra have the same rank.
This is a coefficient-explicit primitive-idempotent construction, not
interpolation at unknown Bethe eigenvalues and not a statement about
a generic non-paired fugacity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}{a b τ:ℂ}
abbrev PairedStates (N k:ℕ)(τ a b:ℂ):=EqualReduced N k τ (reciprocalFlavor a b)

def windingSum (m:ℕ)(U:Finset ℂ):ℂ:=∑x∈U,x^m

theorem sorted_winding_is_original {m:ℕ}(U:Finset ℂ)(sz:U.card=N):
    (∑i:Fin N,sortedSpectrum U sz i^m)=windingSum m U:=by
  rw [windingSum,←Finset.sum_coe_sort U (fun z:ℂ=>z^m)]
  exact Equiv.sum_comp (U.equivFinOfCardEq sz).symm (fun p:U=>p.val^m)

def resolvedProbe (k:ℕ)(z:ℂ)(U:Finset ℂ):ℂ:=
  (k:ℂ)⁻¹*∑m∈range k,(z⁻¹)^m*windingSum m U

theorem geometric_color_projector {z x:ℂ}(nz:z≠0)(same:x^k=z^k):
    (∑m∈range k,(x/z)^m)=if x=z then (k:ℂ) else 0:=by
  by_cases e:x=z
  · subst x;simp [nz]
  · rw [if_neg e]
    have t:x/z≠1:=fun h=>e ((div_eq_one_iff_eq nz).mp h)
    have root:(x/z)^k=1:=by rw [div_pow,same,div_self (pow_ne_zero k nz)]
    have S:=geom_sum_mul (x/z) k
    rw [root,sub_self] at S
    exact (mul_eq_zero.mp S).resolve_right (sub_ne_zero.mpr t)

theorem one_Wilson_occupation (hk:0<k)(z:ℂ)(nz:z≠0)(U:Finset ℂ)(same:∀x∈U,x^k=z^k):
    resolvedProbe k z U=if z∈U then 1 else 0:=by
  have weight (x:ℂ)(m:ℕ):(z⁻¹)^m*x^m=(x/z)^m:=by rw [div_eq_mul_inv,mul_pow,mul_comm]
  have charge:(∑m∈range k,(z⁻¹)^m*windingSum m U)=
      ∑x∈U,if x=z then (k:ℂ) else 0:=by
    simp only [windingSum,Finset.mul_sum,weight]
    rw [Finset.sum_comm];apply sum_congr rfl;intro x hx;exact geometric_color_projector nz (same x hx)
  rw [resolvedProbe,charge];simp only [Finset.sum_ite_eq',id_eq]
  by_cases h:z∈U <;>simp [h,show (k:ℂ)≠0 from by exact_mod_cast hk.ne']

def lowPowerWilson (m:ℕ)(P:PairedStates N k τ a b):ℂ:=windingSum m P.val.val.1
def highPowerWilson (m:ℕ)(P:PairedStates N k τ a b):ℂ:=windingSum m P.val.val.2
def fundamentalOccupation (k:ℕ)(U V:Finset ℂ):ℂ:=∏x∈U,resolvedProbe k x V
def primitiveOccupation (P Q:PairedStates N k τ a b):ℂ:=
  fundamentalOccupation k P.val.val.1 Q.val.val.1*fundamentalOccupation k P.val.val.2 Q.val.val.2

theorem fixed_rank_occupation_delta (hk:0<k){c:ℂ}(nc:c≠0)(U V:Finset ℂ)
    (u:∀x∈U,x^k=c)(v:∀x∈V,x^k=c)(n:U.card=V.card):
    fundamentalOccupation k U V=if U=V then 1 else 0:=by
  have probe(x)(h:x∈U):resolvedProbe k x V=if x∈V then 1 else 0:=by
    have nx:x≠0:=by intro z;have q:=u x h;rw [z,zero_pow hk.ne'] at q;exact nc q.symm
    exact one_Wilson_occupation hk x nx V (fun y hy=>(v y hy).trans (u x h).symm)
  by_cases eq:U=V
  · rw [if_pos eq,fundamentalOccupation];apply prod_eq_one;intro x hx;rw [probe x hx,if_pos (eq ▸ hx)]
  · rw [if_neg eq,fundamentalOccupation]
    have ns:¬U⊆V:=fun h=>eq (eq_of_subset_of_card_le h n.ge)
    obtain ⟨z,hz,nz⟩:=Finset.not_subset.mp ns
    exact Finset.prod_eq_zero hz (by rw [probe z hz,if_neg nz])

theorem actual_Wilson_primitive_idempotent (hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (P Q:PairedStates N k τ a b):
    primitiveOccupation P Q=if P=Q then 1 else 0:=by
  have p:=(paired_Bethe_no_cross_interaction a b na nb τ nt _ _ P.val.property.2.2).mp P.val.property.2.1
  have q:=(paired_Bethe_no_cross_interaction a b na nb τ nt _ _ Q.val.property.2.2).mp Q.val.property.2.1
  rw [primitiveOccupation,fixed_rank_occupation_delta hk one_ne_zero _ _ p.1 q.1 (P.property.1.trans Q.property.1.symm),
    fixed_rank_occupation_delta hk (inv_ne_zero nt) _ _ p.2 q.2 (P.property.2.trans Q.property.2.symm)]
  by_cases x:P.val.val.1=Q.val.val.1 <;>by_cases y:P.val.val.2=Q.val.val.2
  · have e:P=Q:=Subtype.ext (Subtype.ext (Prod.ext x y));simp [e]
  · have e:P≠Q:=fun h=>y (congrArg (fun h:PairedStates N k τ a b=>h.val.val.2) h);simp [x,y,e]
  · have e:P≠Q:=fun h=>x (congrArg (fun h:PairedStates N k τ a b=>h.val.val.1) h);simp [x,y,e]
  · have e:P≠Q:=fun h=>x (congrArg (fun h:PairedStates N k τ a b=>h.val.val.1) h);simp [x,y,e]

theorem orthogonal_primitive_occupations (hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (P Q R:PairedStates N k τ a b):
    primitiveOccupation P R*primitiveOccupation Q R=(if P=Q then primitiveOccupation P R else 0):=by
  simp only [actual_Wilson_primitive_idempotent hk na nb nt]
  split_ifs <;>simp_all

#print axioms one_Wilson_occupation
#print axioms actual_Wilson_primitive_idempotent
end AdS4CFT3.Twisted.CyclicSector
