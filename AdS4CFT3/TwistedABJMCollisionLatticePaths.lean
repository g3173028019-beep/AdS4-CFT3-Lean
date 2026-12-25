import AdS4CFT3.TwistedABJMFiniteCollisionClusterAmplitude
/-! # Non-torsion reciprocal pole components embed in an integer chain
A matter collision has ratio a or b. On a connected component rooted at
a nonzero lower holonomy c, every lower root is c(a/b)^p and every upper
root is bc(a/b)^q. If a/b is not torsion and the limits are Weyl-distinct,
these coordinates are unique and embed the component in the integer
line: lower vertices are even, upper vertices odd, and each physical
collision joins consecutive integers. The image of each connected
component is therefore a whole integer interval. This constrains
finite singular branches, not only an abstract cleared polynomial. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex
variable {J:Type*}[Fintype J][DecidableEq J]

def poleReach (a b:ℂ)(ξ η:J→ℂ)(root:J)(v:J⊕J):Prop:=
  Relation.ReflTransGen (collisionStep a b ξ η) (.inl root) v

def poleVertices (a b:ℂ)(ξ η:J→ℂ)(root:J):Finset (J⊕J):=
  univ.filter (poleReach a b ξ η root)

def poleLower (a b:ℂ)(ξ η:J→ℂ)(root:J):Finset J:=
  univ.filter (fun i=>poleReach a b ξ η root (.inl i))
def poleUpper (a b:ℂ)(ξ η:J→ℂ)(root:J):Finset J:=
  univ.filter (fun j=>poleReach a b ξ η root (.inr j))

theorem torsionfree_integer_power_injective {w:ℂ}(nw:w≠0)(T:∀n:ℤ,w^n=1→n=0):
    Function.Injective (fun n:ℤ=>w^n):=by
  intro n m H
  change w^n=w^m at H
  have z:w^(n-m)=1:=by rw [zpow_sub₀ nw,H,div_self (zpow_ne_zero _ nw)]
  exact sub_eq_zero.mp (T _ z)

theorem poleExponent_exists {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(v:J⊕J)
    (H:poleReach a b ξ η root v):∃e:ℤ,match v with
      | .inl i=>ξ i=ξ root*(a/b)^e
      | .inr j=>η j=b*ξ root*(a/b)^e:=by
  have Z:=path_of_singular_edges_gives_exponents na nb ξ η root H
  cases v <;>exact Z

noncomputable def poleExponent {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(v:J⊕J):ℤ:=
  if h:poleReach a b ξ η root v then (poleExponent_exists na nb ξ η root v h).choose else 0

theorem poleExponent_shape {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(v:J⊕J)
    (H:poleReach a b ξ η root v):
    match v with
      | .inl i=>ξ i=ξ root*(a/b)^(poleExponent na nb ξ η root v)
      | .inr j=>η j=b*ξ root*(a/b)^(poleExponent na nb ξ η root v):=by
  unfold poleExponent
  rw [dif_pos H]
  exact (poleExponent_exists na nb ξ η root v H).choose_spec

def poleCoordinate {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(v:J⊕J):ℤ:=
  match v with
  | .inl _=>2*poleExponent na nb ξ η root v
  | .inr _=>2*poleExponent na nb ξ η root v-1

theorem pole_root_coordinate_zero {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0):
    poleCoordinate na nb ξ η root (.inl root)=0:=by
  have Z:=poleExponent_shape na nb ξ η root (.inl root) Relation.ReflTransGen.refl
  have E:(a/b)^(poleExponent na nb ξ η root (.inl root))=1:=by
    apply mul_left_cancel₀ nr
    change ξ root*(a/b)^(poleExponent na nb ξ η root (.inl root))=ξ root*1
    simpa only [mul_one] using Z.symm
  unfold poleCoordinate
  rw [T _ E,mul_zero]

theorem pole_coordinate_inj_on_component {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)
    (ix:Function.Injective ξ)(iy:Function.Injective η):
    Set.InjOn (poleCoordinate na nb ξ η root) {v|poleReach a b ξ η root v}:=by
  intro v A w B E
  have V:=poleExponent_shape na nb ξ η root v A
  have W:=poleExponent_shape na nb ξ η root w B
  cases v with
  | inl i=>
    cases w with
    | inl j=>
      have e:poleExponent na nb ξ η root (.inl i)=poleExponent na nb ξ η root (.inl j):=by
        dsimp [poleCoordinate] at E;omega
      change ξ i=ξ root*(a/b)^(poleExponent na nb ξ η root (.inl i)) at V
      change ξ j=ξ root*(a/b)^(poleExponent na nb ξ η root (.inl j)) at W
      rw [e] at V
      exact congrArg Sum.inl (ix (V.trans W.symm))
    | inr j=>dsimp [poleCoordinate] at E;omega
  | inr i=>
    cases w with
    | inl j=>dsimp [poleCoordinate] at E;omega
    | inr j=>
      have e:poleExponent na nb ξ η root (.inr i)=poleExponent na nb ξ η root (.inr j):=by
        dsimp [poleCoordinate] at E;omega
      change η i=b*ξ root*(a/b)^(poleExponent na nb ξ η root (.inr i)) at V
      change η j=b*ξ root*(a/b)^(poleExponent na nb ξ η root (.inr j)) at W
      rw [e] at V
      exact congrArg Sum.inr (iy (V.trans W.symm))

theorem pole_edge_steps_one {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0)
    {v w:J⊕J}(V:poleReach a b ξ η root v)(W:poleReach a b ξ η root w)
    (E:collisionStep a b ξ η v w):
    |poleCoordinate na nb ξ η root w-poleCoordinate na nb ξ η root v|=1:=by
  let z:=a/b
  have nz:z≠0:=div_ne_zero na nb
  have injective:=torsionfree_integer_power_injective nz T
  have nzb:b*ξ root≠0:=mul_ne_zero nb nr
  have low (i j:J)(Li:poleReach a b ξ η root (.inl i))(Uj:poleReach a b ξ η root (.inr j))
      (edge:η j=a*ξ i∨η j=b*ξ i):
      |poleCoordinate na nb ξ η root (.inr j)-poleCoordinate na nb ξ η root (.inl i)|=1:=by
    let p:=poleExponent na nb ξ η root (.inl i)
    let q:=poleExponent na nb ξ η root (.inr j)
    have P:ξ i=ξ root*z^p:=poleExponent_shape na nb ξ η root (.inl i) Li
    have Q:η j=b*ξ root*z^q:=poleExponent_shape na nb ξ η root (.inr j) Uj
    change |(2*q-1)-2*p|=1
    rcases edge with A|B
    · have scale:z^q=z^(p+1):=by
        apply mul_left_cancel₀ nzb
        rw [←Q,A,P,zpow_add₀ nz,zpow_one]
        dsimp [z]
        field_simp [nb]
      have m:q=p+1:=injective scale
      rw [m,show (2*(p+1)-1)-2*p=1 by omega,abs_one]
    · have scale:z^q=z^p:=by
        apply mul_left_cancel₀ nzb
        rw [←Q,B,P]
        ring
      have m:q=p:=injective scale
      rw [m,show (2*p-1)-2*p= -1 by omega,abs_neg,abs_one]
  rcases v with i|i <;>rcases w with j|j
  · exact False.elim E
  · exact low i j V W E
  · rw [abs_sub_comm];exact low j i W V E
  · exact False.elim E

def poleSites {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J):Finset ℤ:=
  (poleVertices a b ξ η root).image (poleCoordinate na nb ξ η root)

theorem poleSites_contains_zero {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0):
    0∈poleSites na nb ξ η root:=by
  unfold poleSites
  apply mem_image.mpr
  exact ⟨.inl root,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩,
    pole_root_coordinate_zero na nb ξ η root nr T⟩

theorem every_between_root_and_pole_in_component {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0){v:J⊕J}(R:poleReach a b ξ η root v):
    ∀m:ℤ,min 0 (poleCoordinate na nb ξ η root v)≤m→m≤max 0 (poleCoordinate na nb ξ η root v)→
      m∈poleSites na nb ξ η root:=by
  induction R with
  | refl=>
    intro m l u
    rw [pole_root_coordinate_zero na nb ξ η root nr T,min_self] at l
    rw [pole_root_coordinate_zero na nb ξ η root nr T,max_self] at u
    rw [le_antisymm u l]
    exact poleSites_contains_zero na nb ξ η root nr T
  | @tail prev last path e ih=>
    intro m l u
    have H:=pole_edge_steps_one na nb ξ η root nr T path (path.tail e) e
    have cap:|poleCoordinate na nb ξ η root last-poleCoordinate na nb ξ η root prev|≤1:=H.le
    have C:=abs_le.mp cap
    by_cases old:min 0 (poleCoordinate na nb ξ η root prev)≤m ∧
        m≤max 0 (poleCoordinate na nb ξ η root prev)
    · exact ih m old.1 old.2
    · have z:m=poleCoordinate na nb ξ η root last:=by omega
      rw [z]
      exact mem_image.mpr ⟨last,mem_filter.mpr ⟨mem_univ _,path.tail e⟩,rfl⟩

theorem physical_component_sites_interval {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0):
    ∃l u:ℤ,l≤0 ∧ 0≤u ∧ poleSites na nb ξ η root=Icc l u:=by
  let S:=poleSites na nb ξ η root
  have zero:0∈S:=poleSites_contains_zero na nb ξ η root nr T
  have nonempty:S.Nonempty:=⟨0,zero⟩
  let l:=S.min' nonempty
  let u:=S.max' nonempty
  have lo:l∈S:=S.min'_mem nonempty
  have hi:u∈S:=S.max'_mem nonempty
  have L:l≤0:=S.min'_le _ zero
  have U:0≤u:=S.le_max' _ zero
  refine ⟨l,u,L,U,?_⟩
  ext m
  constructor
  · intro H;exact mem_Icc.mpr ⟨S.min'_le _ H,S.le_max' _ H⟩
  · intro H
    obtain ⟨v,vR,V⟩:=mem_image.mp lo
    obtain ⟨w,wR,W⟩:=mem_image.mp hi
    have VR:poleReach a b ξ η root v:=(mem_filter.mp vR).2
    have WR:poleReach a b ξ η root w:=(mem_filter.mp wR).2
    have mL: l≤m:=(mem_Icc.mp H).1
    have mU:m≤u:=(mem_Icc.mp H).2
    change m∈S
    rcases le_total m 0 with h|h
    · exact every_between_root_and_pole_in_component na nb ξ η root nr T VR m
        (by rw [V,min_eq_right L];exact mL) (by rw [V,max_eq_left L];exact h)
    · exact every_between_root_and_pole_in_component na nb ξ η root nr T WR m
        (by rw [W,min_eq_left U];exact h) (by rw [W,max_eq_right U];exact mU)

#print axioms physical_component_sites_interval
#print axioms pole_coordinate_inj_on_component
end AdS4CFT3.Twisted.CyclicSector.Star

