import AdS4CFT3.TwistedABJMActualPrincipalOrbitSubsetCount
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
/-! # Ordered actual Bethe integers lie in a uniformly thin band

At fixed level, two independently sorted physical Bethe integer
vectors differ from the saturated band i−N by only O(k) pointwise:
−k ≤ n_i−(i−N) ≤ k+2. The defects are nondecreasing integers
with total variation at most 2k+2 at each node. This is stronger
than merely bounding the number of strict-strip orbits. It applies
to the true Weyl-regular physical roots in this strip, and makes
the remaining competitor pressure problem a comparison of roots
whose actual ordered logarithmic row sources differ by O(k).
No radial order, inverse Lipschitz uniformity or full signed
large-N asymptotics is inferred.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
variable {N k:ℕ}

theorem actual_strict_integer_sequence_lower(f:Fin N→ℤ)(F:StrictMono f)(L:ℤ)(A:∀i,L≤f i):
    ∀i:Fin N,L+(i.val:ℤ)≤f i:=by
  have B(m:ℕ)(M:m<N):L+(m:ℤ)≤f ⟨m,M⟩:=by
    induction m with
    | zero=>simpa using A ⟨0,M⟩
    | succ m IH=>
      have M':m<N:=by omega
      have E:=F (show (⟨m,M'⟩:Fin N)<⟨m+1,M⟩ by exact Nat.lt_succ_self _)
      have H:=IH M'
      omega
  intro i
  exact B i.val i.isLt

theorem actual_strict_integer_sequence_upper(f:Fin N→ℤ)(F:StrictMono f)(U:ℤ)(A:∀i,f i≤U):
    ∀i:Fin N,f i≤U-((N:ℤ)-1-i.val):=by
  let g:Fin N→ℤ:=fun i=>-f i.rev
  have G:StrictMono g:=by
    intro i j I
    exact neg_lt_neg (F ((Fin.rev_lt_rev).mpr I))
  have Q(i:Fin N): -U≤g i:=neg_le_neg (A i.rev)
  intro i
  have H:=actual_strict_integer_sequence_lower g G (-U) Q i.rev
  change -U+(i.rev.val:ℤ)≤ -f i.rev.rev at H
  rw [Fin.rev_rev,Fin.val_rev] at H
  have R:i.val<N:=i.isLt
  omega

theorem actual_sorted_integer_band(f:Fin N→ℤ)(F:Function.Injective f)
    (A:∀i:Fin N,-(N:ℤ)-(k:ℤ)-1<f i∧f i<(k:ℤ)+2):
    StrictMono (f∘Tuple.sort f)∧
      ∀i:Fin N,-(k:ℤ)≤f (Tuple.sort f i)-((i.val:ℤ)-(N:ℤ))∧
        f (Tuple.sort f i)-((i.val:ℤ)-(N:ℤ))≤(k:ℤ)+2:=by
  let g:=f∘Tuple.sort f
  have G:StrictMono g:=(Tuple.monotone_sort f).strictMono_of_injective (F.comp (Tuple.sort f).injective)
  refine ⟨G,fun i=>?_⟩
  have B1(i:Fin N):-(N:ℤ)-(k:ℤ)≤g i:=by have h:=(A (Tuple.sort f i)).1;change _≤f (Tuple.sort f i);omega
  have B2(i:Fin N):g i≤(k:ℤ)+1:=by have h:=(A (Tuple.sort f i)).2;change f (Tuple.sort f i)≤_;omega
  have L:=actual_strict_integer_sequence_lower g G (-(N:ℤ)-(k:ℤ)) B1 i
  have U:=actual_strict_integer_sequence_upper g G ((k:ℤ)+1) B2 i
  change -(N:ℤ)-(k:ℤ)+(i.val:ℤ)≤f (Tuple.sort f i) at L
  change f (Tuple.sort f i)≤(k:ℤ)+1-((N:ℤ)-1-i.val) at U
  omega

theorem actual_sorted_integer_defects_monotone(f:Fin N→ℤ)(F:StrictMono f):
    Monotone (fun i:Fin N=>f i-((i.val:ℤ)-(N:ℤ))):=by
  intro i j I
  have B(m:ℕ)(M:i.val+m<N):
      f i+(m:ℤ)≤f ⟨i.val+m,M⟩:=by
    induction m with
    | zero=>
      have E: (⟨i.val+0,M⟩:Fin N)=i:=Fin.ext (by simp)
      rw [E]
      simp
    | succ m IH=>
      have M':i.val+m<N:=by omega
      have L:=IH M'
      have R:=F (show (⟨i.val+m,M'⟩:Fin N)<⟨i.val+(m+1),M⟩ by change (i.val+m)<(i.val+(m+1));omega)
      omega
  have m:i.val+(j.val-i.val)<N:=by
    change i.val≤j.val at I
    omega
  have E:(⟨i.val+(j.val-i.val),m⟩:Fin N)=j:=by
    apply Fin.ext
    change i.val+(j.val-i.val)=j.val
    change i.val≤j.val at I
    omega
  have G:=B (j.val-i.val) m
  rw [E] at G
  change i.val≤j.val at I
  change f i-((i.val:ℤ)-(N:ℤ))≤f j-((j.val:ℤ)-(N:ℤ))
  omega

def actualPrincipalOrderedLabels(n:CoeffIndex N→ℤ):CoeffIndex N→ℤ:=
  actualPrincipalWeylLabel (Tuple.sort (fun i:Fin N=>n (.inl i)))
    (Tuple.sort (fun j:Fin N=>n (.inr j))) n

def actualPrincipalOrderedLogPoint(w:CoeffPoint N)(n:CoeffIndex N→ℤ):CoeffPoint N:=
  actualPrincipalWeylRelabel (Tuple.sort (fun i:Fin N=>n (.inl i)))
    (Tuple.sort (fun j:Fin N=>n (.inr j))) w

theorem actual_principal_ordered_label_band(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)(T:-Real.pi≤η.im∧η.im≤Real.pi)
    (W:w∈actualPrincipalCanonicalVacua k η θ i0)(R:actualLogChartDistinct w)
    (n:CoeffIndex N→ℤ)(L:actualPrincipalIntegerLabel k η θ w n):
    actualPrincipalCartanStrip θ (actualPrincipalOrderedLogPoint w n)∧
    actualPrincipalIntegerLabel k η θ (actualPrincipalOrderedLogPoint w n) (actualPrincipalOrderedLabels n)∧
    StrictMono (fun i:Fin N=>actualPrincipalOrderedLabels n (.inl i))∧
    StrictMono (fun j:Fin N=>actualPrincipalOrderedLabels n (.inr j))∧
    (∀i:Fin N,-(k:ℤ)≤actualPrincipalOrderedLabels n (.inl i)-((i.val:ℤ)-(N:ℤ))∧
      actualPrincipalOrderedLabels n (.inl i)-((i.val:ℤ)-(N:ℤ))≤(k:ℤ)+2)∧
    (∀j:Fin N,-(k:ℤ)≤actualPrincipalOrderedLabels n (.inr j)-((j.val:ℤ)-(N:ℤ))∧
      actualPrincipalOrderedLabels n (.inr j)-((j.val:ℤ)-(N:ℤ))≤(k:ℤ)+2)∧
    Monotone (fun i:Fin N=>actualPrincipalOrderedLabels n (.inl i)-((i.val:ℤ)-(N:ℤ)))∧
    Monotone (fun j:Fin N=>actualPrincipalOrderedLabels n (.inr j)-((j.val:ℤ)-(N:ℤ))):=by
  have A(u:CoeffIndex N):-(N:ℤ)-(k:ℤ)-1<n u∧n u<(k:ℤ)+2:=
    actual_principal_gauge_fixed_label_range hk η θ w i0 P Bal W.1 T W.2.2 L u
  have E1:=actual_sorted_integer_band (k:=k) (fun i:Fin N=>n (.inl i))
    (actual_principal_lower_label_injective hk η θ w n W.1 L R) (fun i=>A (.inl i))
  have E2:=actual_sorted_integer_band (k:=k) (fun j:Fin N=>n (.inr j))
    (actual_principal_upper_label_injective hk η θ w n W.1 L R) (fun j=>A (.inr j))
  have S:actualPrincipalCartanStrip θ (actualPrincipalOrderedLogPoint w n):=
    actual_principal_weyl_preserves_strip θ _ _ w W.1
  have Lab:actualPrincipalIntegerLabel k η θ (actualPrincipalOrderedLogPoint w n) (actualPrincipalOrderedLabels n):=
    actual_principal_weyl_label_transport k η θ _ _ w n L
  exact ⟨S,Lab,E1.1,E2.1,E1.2,E2.2,actual_sorted_integer_defects_monotone _ E1.1,
    actual_sorted_integer_defects_monotone _ E2.1⟩

#print axioms actual_principal_ordered_label_band
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
