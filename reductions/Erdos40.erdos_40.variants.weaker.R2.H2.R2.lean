import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2
import Mathlib
-- Credit: @ordinarybob
/-!
At an even maximum of 2g ordered representations there are exactly g larger
summands. A maximal family of disjoint sets of these larger summands meets
every saturated sum. Removing their union lowers the cap, and removals up
to N are charged only to sums up to 2N. At the smallest even cap sustaining
square-root density, every such removal leaves an arbitrarily small fraction
of the prefix along arbitrarily late scales. Independently, three occurrences
of a positive difference give a nondegenerate rectangle. For a cap of 2g, each collision sum accounts for at most twice g choose two directed rectangles. This also bounds the sum of (r−1) choose two over all positive differences, where r is the number of realizations of each difference.
This gives a positive proportion of fourfold collision sums at every large scale.
-/

open Set Finset AdditiveCombinatorics Filter Real
open scoped Classical
namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R2

lemma maximal_packets (S : Set ℕ) (E : ℕ → Finset ℕ) (hne : ∀ n∈S,(E n).Nonempty) :
    ∃ T : Set ℕ, T⊆S ∧ T.Pairwise (fun i j => Disjoint (E i) (E j)) ∧
        ∀ s∈S,∃ t∈T,∃ a∈E s,a∈E t := by
  let G : Set (Set ℕ) := {U | U⊆S ∧ U.Pairwise (fun i j => Disjoint (E i) (E j))}
  obtain ⟨T,good,maxi⟩ := zorn_le₀ G (by
    intro c hc chain
    refine ⟨⋃₀ c,⟨(fun a ha => by obtain ⟨u,hu,au⟩ := Set.mem_sUnion.mp ha; exact (hc hu).1 au),?_⟩,fun u hu => Set.subset_sUnion_of_mem hu⟩
    rw [Set.sUnion_eq_biUnion]
    exact Set.pairwise_iUnion₂ chain.directedOn _ (fun u hu => (hc hu).2))
  refine ⟨T,good.1,good.2,?_⟩
  intro s hs
  by_cases h : s∈T
  · obtain ⟨a,ha⟩ := hne s hs; exact ⟨s,h,a,ha,ha⟩
  by_contra fail
  have dj (t : ℕ) (ht : t∈T) : Disjoint (E s) (E t) := Finset.disjoint_left.mpr (by intro a ha hb; exact fail ⟨t,ht,a,ha,hb⟩)
  have larger : insert s T∈G := by
    refine ⟨Set.insert_subset hs good.1,?_⟩
    intro i hi j hj ne
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · exact (ne rfl).elim
    · exact dj j hj
    · exact (dj i hi).symm
    · exact good.2 hi hj ne
  exact h ((maxi larger (Set.subset_insert _ _)) (Set.mem_insert _ _))

lemma count_firsts (A : Set ℕ) (s : ℕ) :
    ((Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A)).card=sumRep A s := by
  rw [sumRep_def]
  refine Finset.card_bij (fun a _ => (a,s-a)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hr,h1,h2⟩ := Finset.mem_filter.mp ha
    have al := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨(by simpa using (show a+(s-a)=s by omega)),h1,h2⟩
  · intro a ha b hb he; exact congrArg Prod.fst he
  · rintro ⟨a,b⟩ h
    obtain ⟨hs,ha,hb⟩ := Finset.mem_filter.mp h
    have eq : a+b=s := by simpa using hs
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,?_⟩,?_⟩
    · simpa [show s-a=b by omega] using hb
    · simp [show s-a=b by omega]

lemma upper_packet_card (A : Set ℕ) (s g : ℕ) (sat : sumRep A s=2*g) :
    ((Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s ≤2*a)).card=g := by
  let V := (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A)
  let U := V.filter (fun a => s ≤2*a)
  let L := V.filter (fun a => 2*a<s)
  let H := V.filter (fun a => s<2*a)
  let D := V.filter (fun a => s=2*a)
  have vcard : V.card=2*g := (count_firsts A s).trans sat
  have memv (a : ℕ) : a∈V ↔ a ≤ s ∧ a∈A ∧ s-a∈A := by simp [V,Nat.lt_succ_iff]
  have flip (a : ℕ) (ha : a∈V) : s-a∈V := by obtain ⟨lo,h1,h2⟩ := (memv _).mp ha; exact (memv _).mpr ⟨by omega,h2,by rwa [Nat.sub_sub_self lo]⟩
  have balance : L.card=H.card := by
    refine Finset.card_bij (fun a _ => s-a) ?_ ?_ ?_
    · intro a ha; obtain ⟨hv,lo⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨flip a hv,by omega⟩
    · intro a ha b hb eq
      have h1 := ((memv a).mp (Finset.mem_filter.mp ha).1).1
      have h2 := ((memv b).mp (Finset.mem_filter.mp hb).1).1
      omega
    · intro a ha; obtain ⟨hv,hi⟩ := Finset.mem_filter.mp ha; have le := ((memv a).mp hv).1
      exact ⟨s-a,Finset.mem_filter.mpr ⟨flip a hv,by omega⟩,Nat.sub_sub_self le⟩
  have dc : D.card ≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb; have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega)
  have lu : L.card+U.card=V.card := by
    have z := Finset.card_filter_add_card_filter_not (s:=V) (p:=fun a => 2*a<s)
    simpa [L,U,not_lt] using z
  have hu : H.card+D.card=U.card := by
    have eq : H ∪ D=U := by
      ext a; simp only [H,D,U,Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨hv,hh⟩|⟨hv,hh⟩) <;> exact ⟨hv,by omega⟩
      · rintro ⟨hv,hh⟩; rcases lt_or_eq_of_le hh with h|h
        · exact Or.inl ⟨hv,h⟩
        · exact Or.inr ⟨hv,h⟩
    have dj : Disjoint H D := Finset.disjoint_left.mpr (by intro a ha hb; exact (Finset.mem_filter.mp ha).2.ne (Finset.mem_filter.mp hb).2)
    rw [←eq,Finset.card_union_of_disjoint dj]
  have eq : (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s ≤2*a)=U := by ext a; simp [U,V,and_assoc]
  rw [eq]; omega

lemma cap_decreases (A B : Set ℕ) (sub : B⊆A) {g : ℕ}
    (cap : ∀ s,sumRep A s ≤2*g)
    (hit : ∀ s,sumRep A s=2*g → ∃ a ≤ s,a∈A ∧ s-a∈A ∧ a∉B) :
    ∀ s,sumRep B s<2*g := by
  intro s
  let V (C : Set ℕ) := (Finset.range (s+1)).filter (fun a => a∈C ∧ s-a∈C)
  have inc : V B ⊆ V A := by
    intro a ha; obtain ⟨lo,h1,h2⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨lo,sub h1,sub h2⟩
  have c (C : Set ℕ) : (V C).card=sumRep C s := count_firsts C s
  by_cases eq : sumRep A s=2*g
  · obtain ⟨a,lo,h1,h2,out⟩ := hit s eq
    have lt : V B ⊂ V A := Finset.ssubset_iff_subset_ne.mpr ⟨inc,by
      intro he
      have ha : a∈V A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1,h2⟩
      rw [←he] at ha; exact out (Finset.mem_filter.mp ha).2.1⟩
    rw [←eq,←c A,←c B]; exact Finset.card_lt_card lt
  · have hle := Finset.card_le_card inc; rw [c A,c B] at hle; have := cap s; omega

lemma prefix_filter (A : Set ℕ) (lo hi : ℕ) :
  ((Finset.Icc lo hi).filter (·∈A)).card=(A∩Set.Icc lo hi).ncard := by
  rw [←Set.ncard_coe_finset]; congr 1; ext x; simp [and_comm]

theorem packet_cover (A : Set ℕ) (g : ℕ) (hg : 0<g) (cap : ∀ s,sumRep A s ≤2*g) :
  ∃ (T U : Set ℕ) (E : ℕ → Finset ℕ),
      (∀ s ∈ T, sumRep A s = 2*g ∧ (E s).card = g) ∧
      (∀ s x, x ∈ E s ↔ x ≤ s ∧ x ∈ A ∧ s-x ∈ A ∧ s ≤ 2*x) ∧
      T.Pairwise (fun s t => Disjoint (E s) (E t)) ∧
      (∀ x, x∈U ↔ ∃ s∈T,x∈E s) ∧
      (∀ s,sumRep (A \ U) s < 2*g) ∧
      (∀ N,(A ∩ Set.Icc 1 N).ncard ≤ ((A \ U) ∩ Set.Icc 1 N).ncard +
        g * (T ∩ Set.Icc 0 (2*N)).ncard) := by
  let E (s : ℕ) := (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s ≤2*a)
  let S : Set ℕ := {s | sumRep A s=2*g}
  have ec (s : ℕ) (hs : s∈S) : (E s).card=g := upper_packet_card A s g hs
  have em (s x : ℕ) : x∈E s ↔ x ≤ s ∧ x∈A ∧ s-x∈A ∧ s ≤2*x := by simp [E,Nat.lt_succ_iff]
  obtain ⟨T,inc,dj,hit⟩ := maximal_packets S E (fun s hs => Finset.card_pos.mp (by rw [ec s hs]; exact hg))
  let U : Set ℕ := {x | ∃ s∈T,x∈E s}
  refine ⟨T,U,E,fun s hs => ⟨inc hs,ec s (inc hs)⟩,em,dj,fun _ => Iff.rfl,?_,?_⟩
  · apply cap_decreases A (A \ U) (fun _ hx => hx.1) cap
    intro s hs
    obtain ⟨t,ht,x,hx1,hx2⟩ := hit s hs
    obtain ⟨lo,h1,h2,_⟩ := (em s x).mp hx1
    exact ⟨x,lo,h1,h2,fun hb => hb.2 ⟨t,ht,hx2⟩⟩
  · intro N
    let V := (Finset.Icc 1 N).filter (·∈A)
    let W := (Finset.Icc 1 N).filter (·∈A \ U)
    let C := (Finset.Icc 0 (2*N)).filter (·∈T)
    have sub : V ⊆ W ∪ C.biUnion E := by
      intro a ha
      obtain ⟨hi,inA⟩ := Finset.mem_filter.mp ha
      by_cases ux : a∈U
      · obtain ⟨s,hs,ha⟩ := ux
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,?_⟩,hs⟩,ha⟩
        have h1 := ((em _ _).mp ha).2.2.2
        have h2 := (Finset.mem_Icc.mp hi).2; omega
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,inA,ux⟩)
    have cc : (C.biUnion E).card ≤ C.card*g := by
      calc
        _ ≤ ∑ s∈C,(E s).card := Finset.card_biUnion_le
        _ = ∑ s∈C,g := Finset.sum_congr rfl (fun s hs => ec s (inc (Finset.mem_filter.mp hs).2))
        _ = _ := by simp
    have ve : V.card=(A ∩ Set.Icc 1 N).ncard := prefix_filter A _ _
    have we : W.card=((A \ U) ∩ Set.Icc 1 N).ncard := by
      rw [←Set.ncard_coe_finset]; congr 1; ext x; simp [W,and_assoc,and_comm,and_left_comm]
    have ce : C.card=(T ∩ Set.Icc 0 (2*N)).ncard := prefix_filter T _ _
    rw [←ve,←we,←ce]
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Nat.mul_comm g]; omega


lemma packing_prefix_bound (A T : Set ℕ) (E : ℕ → Finset ℕ) (g : ℕ)
    (size : ∀ s∈T,(E s).card=g) (mem : ∀ s x,x∈E s → x ≤ s ∧ x∈A)
    (dj : T.Pairwise (fun s t => Disjoint (E s) (E t))) (N : ℕ) :
    g*(T∩Set.Icc 0 N).ncard ≤ (A∩Set.Icc 0 N).ncard := by
  let C := (Finset.Icc 0 N).filter (·∈T)
  let V := (Finset.Icc 0 N).filter (·∈A)
  have inc : C.biUnion E ⊆ V := by
    intro x hx
    obtain ⟨s,cs,ex⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_⟩ := Finset.mem_filter.mp cs
    obtain ⟨xs,xa⟩ := mem s x ex
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,xs.trans (Finset.mem_Icc.mp i).2⟩,xa⟩
  have d : (C:Set ℕ).PairwiseDisjoint E := fun i hi j hj ne =>
    dj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ne
  rw [←prefix_filter T,←prefix_filter A]
  change g*C.card ≤ V.card
  calc
    _ = ∑ s∈C,g := by simp [Nat.mul_comm]
    _ = ∑ s∈C,(E s).card := Finset.sum_congr rfl (fun s hs => (size s (Finset.mem_filter.mp hs).2).symm)
    _ = (C.biUnion E).card := (Finset.card_biUnion d).symm
    _ ≤ _ := Finset.card_le_card inc


lemma comparable_density {A B : Set ℕ} (C : ℕ)
    (ha : (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((A ∩ Set.Icc 1 N).ncard : ℝ)))
    (comp : ∀ᶠ N : ℕ in atTop,(A ∩ Set.Icc 1 N).ncard ≤ C*(B ∩ Set.Icc 1 N).ncard) :
      (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ)) := by
  apply ha.trans
  apply Asymptotics.IsBigO.of_bound (C:ℝ)
  filter_upwards [comp] with N h
  simp only [Real.norm_natCast]; exact_mod_cast h

lemma arbitrarily_sparse_remainder {A B : Set ℕ}
    (ha : (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((A ∩ Set.Icc 1 N).ncard : ℝ)))
    (hb : ¬ (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ))) :
      ∀ L N₀ : ℕ,∃ N ≥ N₀,L*(B ∩ Set.Icc 1 N).ncard<(A ∩ Set.Icc 1 N).ncard := by
  intro L N₀
  by_contra fail
  apply hb (comparable_density L ha ?_)
  filter_upwards [eventually_ge_atTop N₀] with N h
  exact le_of_not_gt (fun gt => fail ⟨N,h,gt⟩)

lemma critical_even_subset (A : Set ℕ) (g : ℕ)
    (cap : ∀ s,sumRep A s ≤2*g)
    (dense : (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((A ∩ Set.Icc 1 N).ncard : ℝ)))
    (sidon : ∀ C : Set ℕ,(∀ s,sumRep C s ≤2) → ¬ (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((C ∩ Set.Icc 1 N).ncard : ℝ)))
    (thin : ∀ t : ℕ,1 ≤ t → ∀ C : Set ℕ,(∀ s,sumRep C s ≤2*t+1) →
      ∃ D : Set ℕ,D⊆C ∧ (∀ s,sumRep D s ≤2*t) ∧ ∀ N,(C∩Set.Icc 1 N).ncard ≤2*(D∩Set.Icc 1 N).ncard) :
    ∃ j : ℕ,2 ≤ j ∧ j ≤ g ∧ ∃ B : Set ℕ,B⊆A ∧ (∀ s,sumRep B s ≤2*j) ∧
      ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ))) ∧
      ∀ C : Set ℕ,C⊆B → (∀ s,sumRep C s<2*j) →
      ¬ (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((C ∩ Set.Icc 1 N).ncard : ℝ)) := by
  classical
  let P := fun t : ℕ => ∃ B : Set ℕ,B⊆A ∧ (∀ s,sumRep B s ≤2*t) ∧
      ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ)))
  have pg : P g := ⟨A,Set.Subset.rfl,cap,dense⟩
  have ex : ∃ t,P t := ⟨g,pg⟩
  let j := Nat.find ex
  obtain ⟨B,ba,bc,bd⟩ := Nat.find_spec ex
  have lo : 2 ≤ j := by
    by_contra h; apply sidon B (fun s => by have v := bc s; change sumRep B s ≤2*j at v; omega) bd
  refine ⟨j,lo,Nat.find_min' ex pg,B,ba,bc,bd,?_⟩
  intro C cb cc cd
  obtain ⟨D,dc,dd,comp⟩ := thin (j-1) (by omega) C (fun s => by have t := cc s; omega)
  have rich := comparable_density 2 cd (Filter.Eventually.of_forall comp)
  exact (Nat.find_min ex (show j-1<j by omega)) ⟨D,Set.Subset.trans dc (Set.Subset.trans cb ba),dd,rich⟩


lemma twice_strict_upper_count (A : Set ℕ) (s : ℕ) :
    2*((Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s<2*a)).card ≤ sumRep A s := by
  let V := (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A)
  let H := (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s<2*a)
  let L := H.image (fun a => s-a)
  have hmem (a : ℕ) : a∈H ↔ a ≤ s ∧ a∈A ∧ s-a∈A ∧ s<2*a := by simp [H]
  have hm (a : ℕ) : a∈V ↔ a ≤ s ∧ a∈A ∧ s-a∈A := by simp [V]
  have sz : L.card=H.card := Finset.card_image_of_injOn (by
    intro a ha b hb eq; have := ((hmem _).mp ha).1; have := ((hmem _).mp hb).1
    change s-a=s-b at eq; omega)
  have dj : Disjoint H L := Finset.disjoint_left.mpr (by
    intro a ha hb; obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hb
    have := ((hmem _).mp ha).2.2.2; have := ((hmem _).mp hb).2.2.2; have := ((hmem _).mp hb).1; omega)
  have inc : H∪L ⊆ V := by
    intro a ha; rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨le,h1,h2,_⟩ := (hmem _).mp ha; exact (hm _).mpr ⟨le,h1,h2⟩
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨le,h1,h2,_⟩ := (hmem _).mp hb
      exact (hm _).mpr ⟨by omega,h2,by rwa [Nat.sub_sub_self le]⟩
  have h := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dj,sz,show V.card=sumRep A s from count_firsts A s] at h
  change 2*H.card ≤ sumRep A s; omega

lemma strict_upper_bound (A : Set ℕ) (s g : ℕ) (cap : sumRep A s ≤ 2*g) :
    ((Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s<2*a)).card ≤ g := by
  have := twice_strict_upper_count A s; omega

lemma rectangle_capacity {ι : Type*} (A : Set ℕ) (g N : ℕ) (cap : ∀ s,sumRep A s ≤2*g)
    (I : Finset ι) (gap x y : ι → ℕ)
    (unique : Set.InjOn (fun i => (gap i,x i,y i)) (I:Set ι))
    (rect : ∀ i∈I, 0<gap i ∧ x i<y i ∧ x i+gap i≠y i ∧ y i+gap i ≤ N ∧
      x i∈A ∧ x i+gap i∈A ∧ y i∈A ∧ y i+gap i∈A) :
    I.card ≤ (2*g.choose 2)*((Finset.Icc 1 (2*N)).filter (fun s => 4 ≤ sumRep A s)).card := by
  classical
  let R := (Finset.Icc 1 (2*N)).filter (fun s => 4 ≤ sumRep A s)
  let H (s : ℕ) := (Finset.range (s+1)).filter (fun a => a∈A ∧ s-a∈A ∧ s<2*a)
  let pairs (s : ℕ) := ((H s) ×ˢ (H s)).filter (fun v => v.1<v.2)
  let center (i : ι) := x i+y i+gap i
  let inner (i : ι) := if x i+gap i ≤ y i then y i else x i+gap i
  let outer (i : ι) := y i+gap i
  let forward (i : ι) := decide (x i+gap i ≤ y i)
  let f (i : ι) : Σ _s : ℕ,(ℕ×ℕ)×Bool := ⟨center i,(inner i,outer i),forward i⟩
  have images (i : ι) (hi : i∈I) : f i∈R.sigma (fun s => pairs s ×ˢ (Finset.univ : Finset Bool)) := by
    obtain ⟨hp,xy,ne,bd,ax,axd,ay,ayd⟩ := rect i hi
    let s := center i
    have cs : s=x i+y i+gap i := rfl
    have mem (a : ℕ) (le : a ≤ s) (v : a∈A) (w : s-a∈A) (high : s<2*a) : a∈H s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),v,w,high⟩
    have out : outer i∈H s := mem _ (by dsimp [outer]; omega) ayd (by rwa [show s-outer i=x i by dsimp [outer]; omega]) (by dsimp [outer]; omega)
    have inn : inner i∈H s := by
      by_cases e : x i+gap i ≤ y i
      · rw [show inner i=y i by simp [inner,e]]; apply mem _ (by omega) ay (by rwa [show s-y i=x i+gap i by omega]) (by omega)
      · rw [show inner i=x i+gap i by simp [inner,e]]; apply mem _ (by omega) axd (by rwa [show s-(x i+gap i)=y i by omega]) (by omega)
    have lt : inner i<outer i := by dsimp [inner,outer]; split <;> omega
    have many : 4 ≤ sumRep A s := by
      have inc : ({inner i,outer i}:Finset ℕ) ⊆ H s := by simpa [Finset.insert_subset_iff] using And.intro inn out
      have z := Finset.card_le_card inc
      have sz : ({inner i,outer i}:Finset ℕ).card=2 := by simp [lt.ne]
      rw [sz] at z
      have h : 2*(H s).card ≤ sumRep A s := twice_strict_upper_count A s
      omega
    apply Finset.mem_sigma.mpr
    change s∈R ∧ ((inner i,outer i),forward i)∈pairs s ×ˢ (Finset.univ : Finset Bool)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,many⟩,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨inn,out⟩,lt⟩,Finset.mem_univ _⟩⟩
  have inj : Set.InjOn f (I:Set ι) := by
    intro i hi j hj eq
    have s : x i+y i+gap i=x j+y j+gap j := congrArg (fun t : Σ _s:ℕ,(ℕ×ℕ)×Bool => t.1) eq
    have a : inner i=inner j := congrArg (fun t : Σ _s:ℕ,(ℕ×ℕ)×Bool => t.2.1.1) eq
    have b : y i+gap i=y j+gap j := congrArg (fun t : Σ _s:ℕ,(ℕ×ℕ)×Bool => t.2.1.2) eq
    have orient : forward i=forward j := congrArg (fun t : Σ _s:ℕ,(ℕ×ℕ)×Bool => t.2.2) eq
    have vals : gap i=gap j ∧ x i=x j ∧ y i=y j := by
      by_cases u : x i+gap i ≤ y i <;> by_cases v : x j+gap j ≤ y j <;>
        simp [inner,forward,u,v] at a orient <;> omega
    exact unique hi hj (Prod.ext vals.1 (Prod.ext vals.2.1 vals.2.2))
  calc
    _ ≤ (R.sigma (fun s => pairs s ×ˢ (Finset.univ : Finset Bool))).card := Finset.card_le_card_of_injOn f images inj
    _ = ∑ s∈R,(H s).card.choose 2 * 2 := by simp [pairs,Finset.card_sigma,Finset.card_product_filter_lt]
    _ ≤ ∑ _s∈R,g.choose 2 * 2 := Finset.sum_le_sum (fun s _ => Nat.mul_le_mul_right 2 (Nat.choose_le_choose 2 (strict_upper_bound A s g (cap s))))
    _ = _ := by simp [R,Nat.mul_comm]

lemma direction_pairs_lower_bound (V : Finset ℕ) (d : ℕ) (hd : 0<d) :
    (V.card-1).choose 2 ≤ (((V ×ˢ V).filter (fun p => p.1<p.2)).filter (fun p => p.1+d≠p.2)).card := by
  classical
  by_cases empty : V=∅
  · simp [empty]
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  let P := (V ×ˢ V).filter (fun p => p.1<p.2)
  let good := P.filter (fun p => p.1+d≠p.2)
  let bad := P.filter (fun p => p.1+d=p.2)
  have split : bad.card+good.card=P.card := Finset.card_filter_add_card_filter_not (s:=P) (fun p => p.1+d=p.2)
  have sz : P.card=V.card.choose 2 := Finset.card_product_filter_lt (s:=V)
  have inj : Set.InjOn Prod.fst (bad:Set (ℕ×ℕ)) := by
    intro a ha b hb eq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    exact Prod.ext eq (by change a.1+d=a.2 at ha'; change b.1+d=b.2 at hb'; change a.1=b.1 at eq; omega)
  have small : bad.card ≤(V.erase (V.max' ne)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst _ inj
    intro p hp
    obtain ⟨pP,eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,lt⟩ := Finset.mem_filter.mp pP
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp pp
    exact Finset.mem_erase.mpr ⟨(lt.trans_le (V.le_max' _ h2)).ne,h1⟩
  rw [Finset.card_erase_of_mem (V.max'_mem ne)] at small
  have pos := Finset.card_pos.mpr ne
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change (V.card-1).choose 2 ≤ good.card
  rw [hr,Nat.succ_sub_one] at small ⊢
  rw [hr,show (2:ℕ)=1+1 by decide,Nat.choose_succ_succ,Nat.choose_one_right] at sz
  change P.card = r + r.choose 2 at sz
  omega

theorem difference_rectangle_budget (A : Set ℕ) (g N : ℕ) (cap : ∀ s,sumRep A s ≤2*g)
    (D : Finset ℕ) (pos : ∀ d∈D,0<d) :
    let W := (Finset.Icc 1 N).filter (·∈A)
    let V := fun d : ℕ => W.filter (fun a => a+d∈W)
    ∑ d∈D,((V d).card-1).choose 2 ≤ (2*g.choose 2)*
        ((Finset.Icc 1 (2*N)).filter (fun s => 4 ≤ sumRep A s)).card := by
  classical
  dsimp only
  let W := (Finset.Icc 1 N).filter (·∈A)
  let V := fun d : ℕ => W.filter (fun a => a+d∈W)
  let P := fun d : ℕ => (((V d ×ˢ V d).filter (fun p => p.1<p.2)).filter (fun p => p.1+d≠p.2))
  let I := D.sigma P
  let gap := fun t : Σ _d : ℕ,ℕ×ℕ => t.1
  let x := fun t : Σ _d : ℕ,ℕ×ℕ => t.2.1
  let y := fun t : Σ _d : ℕ,ℕ×ℕ => t.2.2
  have unique : Set.InjOn (fun i => (gap i,x i,y i)) (I:Set (Σ _d : ℕ,ℕ×ℕ)) := by
    rintro ⟨a,b,c⟩ ha ⟨d,e,f⟩ hb eq
    simpa [gap,x,y] using eq
  have rect (i : Σ _d : ℕ,ℕ×ℕ) (hi : i∈I) : 0<gap i ∧ x i<y i ∧ x i+gap i≠y i ∧ y i+gap i ≤ N ∧
      x i∈A ∧ x i+gap i∈A ∧ y i∈A ∧ y i+gap i∈A := by
    rcases i with ⟨d,a,b⟩
    obtain ⟨dd,p⟩ := Finset.mem_sigma.mp hi
    obtain ⟨ltP,notEq⟩ := Finset.mem_filter.mp p
    obtain ⟨ab,lt⟩ := Finset.mem_filter.mp ltP
    obtain ⟨av,bv⟩ := Finset.mem_product.mp ab
    obtain ⟨aw,adw⟩ := Finset.mem_filter.mp av
    obtain ⟨bw,bdw⟩ := Finset.mem_filter.mp bv
    exact ⟨pos d dd,lt,notEq,(Finset.mem_Icc.mp (Finset.mem_filter.mp bdw).1).2,(Finset.mem_filter.mp aw).2,
      (Finset.mem_filter.mp adw).2,(Finset.mem_filter.mp bw).2,(Finset.mem_filter.mp bdw).2⟩
  have z := rectangle_capacity A g N cap I gap x y unique rect
  change ∑ d∈D,((V d).card-1).choose 2 ≤ _
  refine (Finset.sum_le_sum (fun d hd => direction_pairs_lower_bound (V d) d (pos d hd))).trans ?_
  simpa only [I,Finset.card_sigma,P] using z

lemma many_collision_sums (A : Set ℕ) (K N : ℕ) (cap : ∀ s,sumRep A s ≤ K)
    (D : Finset ℕ) (x y : ℕ → ℕ)
    (rect : ∀ d∈D, 0<d ∧ x d<y d ∧ x d+d≠y d ∧ y d+d ≤ N ∧
      x d∈A ∧ x d+d∈A ∧ y d∈A ∧ y d+d∈A) :
    D.card ≤ K^2 * ((Finset.Icc 1 (2*N)).filter (fun s => 4 ≤ sumRep A s)).card := by
  have h := rectangle_capacity A K N (fun s => (cap s).trans (by omega)) D id x y
    (fun _ _ _ _ e => congrArg Prod.fst e) rect
  have bound : 2*K.choose 2 ≤ K^2 := by
    rw [Nat.choose_two_right,pow_two]
    have := Nat.mul_le_mul_left K (Nat.sub_le K 1); omega
  exact h.trans (Nat.mul_le_mul_right _ bound)

lemma positive_collision_density (A : Set ℕ) (k : ℕ) (hk : 0<k) (cap : ∀ s,sumRep A s ≤ k)
  (dense : (fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((A ∩ Set.Icc 1 N).ncard : ℝ))) :
  ∃ C M P₀ : ℕ,0<C ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
    P ≤ C*((Finset.Icc 1 (2*M*P)).filter (fun s => 4 ≤ sumRep A s)).card := by
  classical
  obtain ⟨K,M,P₀,hK,hM,hpop⟩ :=
    OMA.R_Erdos40_erdos_40_variants_weaker_R2.cap_popular_differences_in_linear_prefix cap dense 3
  refine ⟨K*k^2,M,P₀,by positivity,hM,?_⟩
  intro P hP
  let V := (Finset.Icc 1 (M*P)).filter (·∈A)
  let D := (Finset.Ico 1 P).filter (fun d => 3 ≤((V ×ˢ V).filter (fun p => p.2<p.1 ∧ p.1-p.2=d)).card)
  have rect (d : ℕ) (hd : d∈D) :
      ∃ x y,0<d ∧ x<y ∧ x+d≠y ∧ y+d ≤ M*P ∧ x∈A ∧ x+d∈A ∧ y∈A ∧ y+d∈A := by
    obtain ⟨hdir,hcount⟩ := Finset.mem_filter.mp hd
    obtain ⟨x,y,xy,ne,hx,hxd,hy,hyd⟩ :=
      OMA.R_Erdos40_erdos_40_variants_weaker_R2.exists_nondegenerate_rectangle_of_diffPairs hcount
    exact ⟨x,y,(Finset.mem_Ico.mp hdir).1,xy,ne,(Finset.mem_Icc.mp (Finset.mem_filter.mp hyd).1).2,
      (Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hxd).2,(Finset.mem_filter.mp hy).2,(Finset.mem_filter.mp hyd).2⟩
  choose! x y cert using rect
  have h := many_collision_sums A k (M*P) cap D x y cert
  have hp : P ≤ K*D.card := hpop P hP
  simpa only [Nat.mul_assoc] using hp.trans (Nat.mul_le_mul_left K h)


/-- Cap four with a disjoint packing that covers almost the entire prefix
along arbitrarily late scales, and a positive proportion of collision sums. -/
def H1 : Prop := ∀ B T U : Set ℕ, ∀ E : ℕ → Finset ℕ,
  (∀ s,sumRep B s ≤4) →
  (∀ d : ℕ,0<d → ¬ ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => (({x : ℕ | x∈B ∧ x+d∈B} ∩ Set.Icc 1 N).ncard : ℝ)))) →
  (∃ K M P₀ : ℕ,0<K ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
    P ≤ K*((Finset.Icc 1 (2*M*P)).filter (fun s => 4 ≤ sumRep B s)).card) →
  (∀ s∈T,sumRep B s=4 ∧ (E s).card=2) →
  (∀ s x,x∈E s ↔ x ≤ s ∧ x∈B ∧ s-x∈B ∧ s ≤2*x) →
  T.Pairwise (fun s t => Disjoint (E s) (E t)) →
  (∀ x,x∈U ↔ ∃ s∈T,x∈E s) →
  (∀ L N₀ : ℕ,∃ N ≥ N₀,L*((B \ U)∩Set.Icc 1 N).ncard < (B∩Set.Icc 1 N).ncard) →
  ¬ ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ)))

/-- For larger even caps, it suffices to retain square-root density after
lowering the cap on a subset of a set exhibiting the same packing. -/
def H2 : Prop := ∀ g : ℕ,3 ≤ g → ∀ B T U : Set ℕ, ∀ E : ℕ → Finset ℕ,
  (∀ s,sumRep B s ≤2*g) →
  (∀ d : ℕ,0<d → ¬ ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => (({x : ℕ | x∈B ∧ x+d∈B} ∩ Set.Icc 1 N).ncard : ℝ)))) →
  (∃ K M P₀ : ℕ,0<K ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
    P ≤ K*((Finset.Icc 1 (2*M*P)).filter (fun s => 4 ≤ sumRep B s)).card) →
  (∀ s∈T,sumRep B s=2*g ∧ (E s).card=g) →
  (∀ s x,x∈E s ↔ x ≤ s ∧ x∈B ∧ s-x∈B ∧ s ≤2*x) →
  T.Pairwise (fun s t => Disjoint (E s) (E t)) →
  (∀ x,x∈U ↔ ∃ s∈T,x∈E s) →
  (∀ L N₀ : ℕ,∃ N ≥ N₀,L*((B \ U)∩Set.Icc 1 N).ncard < (B∩Set.Icc 1 N).ncard) →
  ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((B ∩ Set.Icc 1 N).ncard : ℝ))) → ∃ C : Set ℕ,C⊆B ∧ (∀ s,sumRep C s<2*g) ∧ ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => ((C ∩ Set.Icc 1 N).ncard : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2.H2 := by
  intro base descend g hg A cap shift _logarithmic _popular dense
  obtain ⟨j,hj,jg,B,ba,bc,bd,minimal⟩ :=
    critical_even_subset A g cap dense
      (fun _ h => OMA.R_Erdos40_erdos_40_variants_weaker_R2.sidon_not_sqrt_dense h)
      (fun _ h _ hc => OMA.R_Erdos40_erdos_40_variants_weaker_R2.exists_even_cap_sub h hc)
  have shifts (d : ℕ) (hd : 0<d) : ¬ ((fun N : ℕ => √(N : ℝ)) =O[atTop] (fun N => (({x : ℕ | x∈B ∧ x+d∈B} ∩ Set.Icc 1 N).ncard : ℝ))) := by
    intro hs
    apply shift d hd
    apply comparable_density 1 hs
    filter_upwards with N
    rw [one_mul]
    apply Set.ncard_le_ncard _ (Set.finite_Icc _ _ |>.inter_of_right _)
    rintro x ⟨⟨x1,x2⟩,xn⟩; exact ⟨⟨ba x1,ba x2⟩,xn⟩
  have coll := positive_collision_density B (2*j) (by omega) bc bd
  obtain ⟨T,U,E,sz,em,dj,un,drop,prefixBound⟩ := packet_cover B j (by omega) bc
  have sparse := arbitrarily_sparse_remainder bd (minimal (B \ U) (fun _ h => h.1) drop)
  rcases eq_or_lt_of_le hj with eq|lt
  · subst j; exact base B T U E bc shifts coll sz em dj un sparse bd
  · obtain ⟨C,cb,cc,cd⟩ := descend j (by omega) B T U E bc shifts coll sz em dj un sparse bd
    exact minimal C cb cc cd

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R2