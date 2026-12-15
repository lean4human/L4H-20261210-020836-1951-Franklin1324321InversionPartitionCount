import Target

open List Franklin1324321

def flt (x : ℕ) (p : List ℕ) := (p.filter (fun z => decide (z < x))).length

def fcode : List ℕ → List ℕ
  | [] => []
  | x :: p => flt x p :: fcode p

def fpart (p : List ℕ) := (fcode p).filter (fun x => decide (0 < x))

theorem fidx (p : List ℕ) : (range p.length).map (fun j => p.getD j 0) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [length_cons, range_succ_eq_map, map_cons, map_map]
    exact congrArg (List.cons x) ih

theorem finv (p : List ℕ) : inversions p = (fcode p).sum := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [fcode, sum_cons, ← ih]
    unfold inversions
    rw [length_cons, range_succ_eq_map, map_cons, map_map, sum_cons]
    congr 1
    · simp only [filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true,
        and_false, ite_false, filter_map, length_map, Function.comp_def,
        Nat.zero_lt_succ, true_and]
      unfold flt
      conv => rhs; rw [← fidx p, filter_map, length_map]
      rfl
    · congr 1
      apply map_congr_left
      intro i _
      simp [filter_map, Function.comp_def, List.getD]
      congr 1

theorem flt_cons (x y : ℕ) (p : List ℕ) :
    flt x (y :: p) = flt x p + if y < x then 1 else 0 := by
  by_cases h : y < x <;> simp [flt, h]

theorem flt_le {x y : ℕ} (h : x ≤ y) (p : List ℕ) : flt x p ≤ flt y p := by
  induction p with
  | nil => exact le_rfl
  | cons z l ih => rw [flt_cons, flt_cons]; split_ifs <;> omega

theorem flt_strict {x y z : ℕ} {p : List ℕ} (hx : x ≤ z) (hy : z < y) (hz : z ∈ p) :
    flt x p < flt y p := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    rw [flt_cons, flt_cons]
    rcases mem_cons.mp hz with rfl | h
    · have := flt_le (show x ≤ y by omega) p
      split_ifs <;> omega
    · specialize ih h
      split_ifs <;> omega

def fgood (p : List ℕ) := ∀ a b c, [a,b,c] <+ p → c < b → c < a

theorem fgood_tail {x : ℕ} {p : List ℕ} (h : fgood (x :: p)) : fgood p :=
  fun a b c u => h a b c (u.cons x)

theorem f132 {p : List ℕ} (nd : p.Nodup) :
    (¬ occurs [1,3,2] p) ↔ fgood p := by
  constructor
  · intro h a b c hs hl
    have ne : a ≠ c := by
      have hd := nd.sublist hs
      simp at hd
      tauto
    by_contra hc
    apply h
    let v : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then c else b
    refine ⟨v, ?_, ?_, hs⟩
    · change ∀ i : ℕ, 1 ≤ i → i < 3 → _
      intro i hi hi'
      interval_cases i <;> simp [v] <;> omega
    · change ∀ i : ℕ, 1 ≤ i → i ≤ 3 → _
      intro i hi hi'
      apply hs.subset
      interval_cases i <;> simp [v]
  · rintro h ⟨v,hv,_,hs⟩
    exact (not_lt_of_ge (hv 1 (by decide) (by decide)).le)
      (h (v 1) (v 3) (v 2) hs (hv 2 (by decide) (by decide)))

theorem fgood_pair {x y : ℕ} {p : List ℕ} (_nd : (x::y::p).Nodup)
    (ht : fgood (y::p)) :
    fgood (x::y::p) ↔ flt y p ≤ flt x (y::p) := by
  rw [flt_cons]
  constructor
  · intro h
    by_cases hy : y < x
    · have := flt_le hy.le p
      omega
    have eq : flt y p = flt x p := by
      unfold flt
      congr 1
      apply filter_congr
      intro z hz
      have hz' : z < y → z < x :=
        h x y z (((singleton_sublist.mpr hz).cons_cons y).cons_cons x)
      simp only [decide_eq_decide]
      omega
    omega
  · intro h a b c hs hc
    rcases sublist_cons_iff.mp hs with hs | ⟨u,hu,hs⟩
    · exact ht a b c hs hc
    simp only [cons.injEq] at hu
    obtain ⟨rfl,rfl⟩ := hu
    by_contra hn
    have hya : y ≤ c := by
      by_contra hy
      have hcp : c ∈ p := by
        have hmem : c ∈ y :: p := hs.subset (by simp)
        rcases mem_cons.mp hmem with he | hm
        · omega
        · exact hm
      have := flt_strict (show a ≤ c by omega) (show c < y by omega) hcp
      split at h <;> omega
    rcases sublist_cons_iff.mp hs with hs | ⟨r,hr,_⟩
    · exact (not_lt_of_ge hya) (ht y b c (hs.cons_cons y) hc)
    · simp at hr
      omega

theorem fmono {p : List ℕ} (nd : p.Nodup) :
    fgood p ↔ (fcode p).Pairwise (fun a b => b ≤ a) := by
  induction p with
  | nil => simp [fgood, fcode]
  | cons x p ih =>
    cases p with
    | nil => simp [fgood, fcode, sublist_cons_iff]
    | cons y p =>
      specialize ih (nodup_cons.mp nd).2
      rw [fcode, pairwise_cons, ← ih]
      constructor
      · intro h
        have ht := fgood_tail h
        have ha := (fgood_pair nd ht).mp h
        refine ⟨?_, ht⟩
        intro a hm
        rw [fcode] at hm
        rcases mem_cons.mp hm with rfl | hm
        · exact ha
        · have he := ih.mp ht
          rw [fcode] at he
          exact ((pairwise_cons.mp he).1 _ hm).trans ha
      · rintro ⟨hle,ht⟩
        exact (fgood_pair nd ht).mpr (hle _ (by simp [fcode]))

def fdec (k : ℕ) (p : List ℕ) : Prop :=
  ∃ t : List ℕ, t <+ p ∧ t.Pairwise (· > ·) ∧ t.length = k

theorem ffirst {x : ℕ} {p : List ℕ} (h : fgood (x::p)) (k : ℕ) :
    fdec (k+1) (x::p) ↔ ∃ t : List ℕ, t <+ p ∧ (x::t).Pairwise (· > ·) ∧ t.length = k := by
  constructor
  · rintro ⟨s,hs,hp,hl⟩
    cases s with
    | nil => simp at hl
    | cons y t =>
      simp only [length_cons, Nat.succ.injEq] at hl
      rcases sublist_cons_iff.mp hs with hs | ⟨u,hu,hs⟩
      · refine ⟨t, (show t <+ y::t from (Sublist.refl t).cons y).trans hs, ?_, hl⟩
        rw [pairwise_cons] at hp ⊢
        refine ⟨fun z hz => ?_, hp.2⟩
        exact h x y z (((singleton_sublist.mpr hz).cons_cons y |>.trans hs).cons_cons x)
          (hp.1 z hz)
      · simp only [cons.injEq] at hu
        obtain ⟨rfl,rfl⟩ := hu
        exact ⟨t, hs, hp, hl⟩
  · rintro ⟨t,hs,hp,hl⟩
    exact ⟨x::t, hs.cons_cons x, hp, by simp [hl]⟩

theorem fstep {x y k : ℕ} {p : List ℕ} (h : fgood (x::y::p)) :
    fdec (k+1) (x::y::p) ↔ if y < x then fdec k (y::p) else fdec (k+1) (y::p) := by
  split
  · rename_i hy
    rw [ffirst h]
    constructor
    · rintro ⟨t,hs,hp,hl⟩
      exact ⟨t,hs,(pairwise_cons.mp hp).2,hl⟩
    · cases k with
      | zero => exact fun _ => ⟨[],nil_sublist _,by simp,rfl⟩
      | succ k =>
        rw [ffirst (fgood_tail h)]
        rintro ⟨t,hs,hp,hl⟩
        refine ⟨y::t, hs.cons_cons y, pairwise_cons.mpr ⟨?_,hp⟩,by simp [hl]⟩
        intro z hz
        rcases mem_cons.mp hz with rfl | hz
        · exact hy
        · exact lt_trans ((pairwise_cons.mp hp).1 _ hz) hy
  · rename_i hy
    constructor
    · rw [ffirst h, ffirst (fgood_tail h)]
      rintro ⟨t,hs,hp,hl⟩
      obtain ⟨hx,hp⟩ := pairwise_cons.mp hp
      have ht : t <+ p := by
        rcases sublist_cons_iff.mp hs with s | ⟨u,rfl,_⟩
        · exact s
        · exact (hy (hx y (by simp))).elim
      exact ⟨t,ht,pairwise_cons.mpr ⟨fun z hz => lt_of_lt_of_le (hx z hz)
        (le_of_not_gt hy), hp⟩,hl⟩
    · rintro ⟨t,hs,hp,hl⟩
      exact ⟨t,hs.cons x,hp,hl⟩

theorem fweak {p : List ℕ} (h : p.Pairwise (fun x y => y ≤ x)) : fgood p := by
  intro a b c hs hl
  exact lt_of_lt_of_le hl ((pairwise_cons.mp (h.sublist hs)).1 _ (by simp))

theorem fdec_code {p : List ℕ} (h : fgood p) (nd : p.Nodup) (k : ℕ) :
    fdec k p ↔ fdec k (fcode p) := by
  induction p generalizing k with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil =>
      have he (a : ℕ) : fdec k [a] ↔ k = 0 ∨ k = 1 := by
        constructor
        · rintro ⟨t,hs,_,rfl⟩
          have hle := hs.length_le
          simp at hle
          omega
        · rintro (rfl|rfl)
          · exact ⟨[],nil_sublist _,by simp,rfl⟩
          · exact ⟨[a],Sublist.refl _,by simp,rfl⟩
      exact (he x).trans (he (flt x [])).symm
    | cons y p =>
      have hh := fweak ((fmono nd).mp h)
      have ht := fgood_tail h
      specialize ih ht (nodup_cons.mp nd).2
      cases k with
      | zero => exact ⟨fun _ => ⟨[],nil_sublist _,by simp,rfl⟩,
          fun _ => ⟨[],nil_sublist _,by simp,rfl⟩⟩
      | succ k =>
        rw [fcode,fcode] at hh ⊢
        rw [fstep h, fstep hh]
        have eq : flt y p < flt x (y::p) ↔ y < x := by
          rw [flt_cons]
          by_cases hy : y < x
          · have := flt_le hy.le p
            simp [hy]; omega
          · have := flt_le (le_of_not_gt hy) p
            simp [hy]; omega
        simp only [eq]
        split
        · simpa only [fcode] using ih k
        · simpa only [fcode] using ih (k+1)


theorem f4321 (p : List ℕ) : occurs [4,3,2,1] p ↔ fdec 4 p := by
  constructor
  · rintro ⟨v,h,_,hs⟩
    have h1 := h 1 (by decide) (by decide)
    have h2 := h 2 (by decide) (by decide)
    have h3 := h 3 (by decide) (by decide)
    norm_num at h1 h2 h3
    refine ⟨[v 4,v 3,v 2,v 1], hs, ?_, rfl⟩
    simp; omega
  · rintro ⟨t,hs,hp,hl⟩
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, t = [a,b,c,d] := by
      cases t with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp at hl
        | cons b t =>
          cases t with
          | nil => simp at hl
          | cons c t =>
            cases t with
            | nil => simp at hl
            | cons d t =>
              have ht : t = [] := by simpa using hl
              exact ⟨a,b,c,d,by rw [ht]⟩
    simp at hp
    let v : ℕ → ℕ := fun i => if i = 1 then d else if i = 2 then c else if i = 3 then b else a
    refine ⟨v, ?_, ?_, hs⟩
    · change ∀ i : ℕ, 1 ≤ i → i < 4 → _
      intro i hi hi'
      interval_cases i <;> simp [v] <;> omega
    · change ∀ i : ℕ, 1 ≤ i → i ≤ 4 → _
      intro i hi hi'
      apply hs.subset
      interval_cases i <;> simp [v]

theorem fzero {p : List ℕ} (h : 0 < p.length) : 0 ∈ fcode p := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    cases p with
    | nil => simp [fcode,flt]
    | cons y p => exact mem_cons_of_mem _ (ih (by simp))

theorem fextract {t l : List ℕ} (ht : t.Pairwise (· > ·))
    (hl : l.Pairwise (fun x y => y ≤ x)) (hs : ∀ x ∈ t, x ∈ l) : t <+ l := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => exact Sublist.refl _
    | cons x t => simpa using hs x (by simp)
  | cons a l ih =>
    obtain ⟨al,hl⟩ := pairwise_cons.mp hl
    cases t with
    | nil => exact nil_sublist _
    | cons x t =>
      obtain ⟨xt,htailpw⟩ := pairwise_cons.mp ht
      have hx := hs x (by simp)
      have htail : ∀ b ∈ t, b ∈ l := by
        intro b hb
        rcases mem_cons.mp (hs b (mem_cons_of_mem _ hb)) with he | he
        · have hle : x ≤ a := (mem_cons.mp hx).elim (fun h => h.le) (al x)
          have := xt _ hb
          omega
        · exact he
      by_cases h : x = a
      · subst x; exact (ih (t := t) htailpw hl htail).cons_cons _
      · apply Sublist.cons
        apply ih (pairwise_cons.mpr ⟨xt,htailpw⟩) hl
        intro b hb
        rcases mem_cons.mp hb with rfl | hb
        · exact (mem_cons.mp hx).resolve_left h
        · exact htail _ hb

theorem fgap {p : List ℕ} (hp : 0 < p.length)
    (h : (fcode p).Pairwise (fun x y => y ≤ x)) :
    (¬ fdec 4 (fcode p)) ↔ noIntermediatePart (fpart p) := by
  constructor
  · intro hn a ha b hb c hc hab hbc
    simp [fpart] at ha hb hc
    apply hn
    refine ⟨[c,b,a,0], ?_, by simp; omega, rfl⟩
    apply fextract (by simp; omega) h
    simp [ha.1,hb.1,hc.1,fzero hp]
  · rintro hn ⟨t,hs,ht,hl⟩
    obtain ⟨v,hv,_,hh⟩ := (f4321 _).mpr ⟨t,hs,ht,hl⟩
    have h1 := hv 1 (by decide) (by decide)
    have h2 := hv 2 (by decide) (by decide)
    have h3 := hv 3 (by decide) (by decide)
    norm_num at h1 h2 h3
    change [v 4,v 3,v 2,v 1] <+ fcode p at hh
    exact hn (v 2) (mem_filter.mpr ⟨hh.subset (by simp),by simp; omega⟩)
      (v 3) (mem_filter.mpr ⟨hh.subset (by simp),by simp; omega⟩)
      (v 4) (mem_filter.mpr ⟨hh.subset (by simp),by simp; omega⟩) h2 h3

theorem flt_perm {p q : List ℕ} (hp : p.Perm q) (x : ℕ) : flt x p = flt x q :=
  (hp.filter _).length_eq

theorem fcode_unique {p q : List ℕ} (hp : p.Perm q) (hc : fcode p = fcode q) : p = q := by
  induction p generalizing q with
  | nil => exact hp.symm.eq_nil.symm
  | cons x p ih =>
    cases q with
    | nil => simp at hp
    | cons y q =>
      simp only [fcode, cons.injEq] at hc
      have he : flt x (x::p) = flt y (x::p) := by
        conv => rhs; rw [flt_perm hp]
        simp [flt_cons,hc.1]
      have heq : x = y := by
        rcases lt_trichotomy x y with h | h | h
        · exact ((flt_strict le_rfl h (show x ∈ x::p from mem_cons_self)).ne he).elim
        · exact h
        · have hm : y ∈ x::p := hp.mem_iff.mpr mem_cons_self
          exact ((flt_strict le_rfl h hm).ne he.symm).elim
      subst y
      exact congrArg (List.cons x) (ih (Perm.cons_inv hp) hc.2)

theorem fcode_range (s n : ℕ) : fcode (range' s n) = replicate n 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [range'_succ, fcode, ih, replicate_succ]
    have h : flt s (range' (s+1) n) = 0 := by
      unfold flt
      rw [filter_eq_nil_iff.mpr]
      · rfl
      intro a ha
      have := mem_range'.mp ha
      simp; omega
    rw [h]

theorem fcode_append {p q : List ℕ} (h : ∀ x ∈ p, ∀ y ∈ q, x < y) :
    fcode (p ++ q) = fcode p ++ fcode q := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hq : q.filter (fun z => decide (z < x)) = [] := by
      apply filter_eq_nil_iff.mpr
      intro y hy
      simp [not_lt.mpr (h x mem_cons_self y hy).le]
    simp only [cons_append, fcode, ih (fun a ha => h a (mem_cons_of_mem _ ha)),
      flt,filter_append,hq,append_nil]

theorem fchoose {p : List ℕ} (hl : p.Pairwise (· < ·)) {i : ℕ} (hi : i < p.length) :
    ∃ x q, p.Perm (x :: q) ∧ flt x q = i ∧ q.Pairwise (· < ·) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    obtain ⟨ha,hl⟩ := pairwise_cons.mp hl
    cases i with
    | zero =>
      refine ⟨a,p,Perm.refl _,?_,hl⟩
      have hf : p.filter (fun z => decide (z < a)) = [] := by
        apply filter_eq_nil_iff.mpr
        intro y hy
        simp [not_lt.mpr (ha y hy).le]
      simp [flt,hf]
    | succ i =>
      obtain ⟨x,q,hq,hx,hs⟩ := ih hl (by simpa using hi)
      have ax := ha x (hq.mem_iff.mpr mem_cons_self)
      refine ⟨x,a::q,(hq.cons a).trans (Perm.swap _ _ _), by simp [flt_cons,ax,hx], ?_⟩
      exact pairwise_cons.mpr ⟨fun z hz => ha z (hq.mem_iff.mpr (mem_cons_of_mem _ hz)),hs⟩

theorem fbuild (t : List ℕ) {p : List ℕ} (hp : p.Pairwise (· < ·))
    (hn : t.sum + t.length ≤ p.length) :
    ∃ q, p.Perm q ∧ fcode q = t ++ replicate (p.length - t.length) 0 := by
  induction t generalizing p with
  | nil =>
    refine ⟨p,Perm.refl _,?_⟩
    simp only [length_nil,Nat.sub_zero,nil_append]
    clear hn
    induction p with
    | nil => rfl
    | cons x p ih =>
      obtain ⟨h,hp⟩ := pairwise_cons.mp hp
      have hf : p.filter (fun z => decide (z < x)) = [] := by
        apply filter_eq_nil_iff.mpr
        intro y hy
        simp [not_lt.mpr (h y hy).le]
      simp [fcode, flt,hf,ih hp,replicate_succ]
  | cons a t ih =>
    simp only [sum_cons,length_cons] at hn
    obtain ⟨x,r,hr,hx,hs⟩ := fchoose hp (show a < p.length by omega)
    have hl := hr.length_eq
    rw [length_cons] at hl
    obtain ⟨s,hps,he⟩ := ih hs (by omega)
    refine ⟨x::s, hr.trans (hps.cons x), ?_⟩
    rw [fcode, ← flt_perm hps, hx, he, length_cons, cons_append,
      show p.length - (t.length+1) = r.length - t.length by omega]

theorem fclen (p : List ℕ) : (fcode p).length = p.length := by
  induction p <;> simp_all [fcode]

theorem fpad (l : List ℕ) (h : l.Pairwise (fun x y => y ≤ x)) :
    l = l.filter (fun x => decide (0 < x)) ++
      replicate (l.length - (l.filter (fun x => decide (0 < x))).length) 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := pairwise_cons.mp h
    specialize ih hl
    by_cases hz : 0 < x
    · simp only [filter_cons, decide_eq_true hz, ite_true, length_cons,
        Nat.succ_sub_succ_eq_sub, cons_append]
      exact congrArg (List.cons x) ih
    · have hnil : l.filter (fun z => decide (0 < z)) = [] := by
        apply filter_eq_nil_iff.mpr
        intro a ha
        have := hx a ha
        simp; omega
      have eq : x = 0 := by omega
      subst x
      simp only [hnil, length_nil, Nat.sub_zero, nil_append] at ih
      simp [hnil,replicate_succ]
      exact ih

theorem fform {p : List ℕ} (h : (fcode p).Pairwise (fun x y => y ≤ x)) :
    fcode p = fpart p ++ replicate (p.length - (fpart p).length) 0 := by
  simpa only [fpart,fclen] using fpad (fcode p) h

theorem frange (n d : ℕ) :
    range' 1 n ++ range' (1+n) d = range' 1 (n+d) := by
  simp

theorem fsep {p q : List ℕ} {n d : ℕ} (h : p.Perm (range' 1 n))
    (g : q.Perm (range' (1+n) d)) : ∀ x ∈ p, ∀ y ∈ q, x < y := by
  intro x hx y hy
  have ha := mem_range'.mp (h.mem_iff.mp hx)
  have hb := mem_range'.mp (g.mem_iff.mp hy)
  omega

theorem fshort {p q : List ℕ} {n m : ℕ}
    (hn : 1 ≤ n) (h : p.Perm (range' 1 n)) (g : q.Perm (range' 1 m))
    (hp : (fcode p).Pairwise (fun x y => y ≤ x))
    (hq : (fcode q).Pairwise (fun x y => y ≤ x))
    (e : fpart p = fpart q) (hi : isIndecomposable q) (hle : n ≤ m) : p = q := by
  have lp : p.length = n := by simpa using h.length_eq
  have lq : q.length = m := by simpa using g.length_eq
  let tail := range' (1+n) (m-n)
  have he : p ++ tail = q := by
    apply fcode_unique
    · apply Perm.trans (h.append (Perm.refl tail))
      rw [show range' 1 n ++ tail = range' 1 m by
        unfold tail; rw [frange,Nat.add_sub_of_le hle]]
      exact g.symm
    · rw [fcode_append (fsep h (Perm.refl tail)),fcode_range,fform hp,fform hq,
        lp,lq, ← e,append_assoc,← replicate_add]
      have hf : (fpart p).length ≤ n := by
        unfold fpart
        exact le_trans (length_filter_le _ _) (by rw [fclen,lp])
      rw [show n - (fpart p).length + (m-n) = m - (fpart p).length by omega]
  rcases hle.eq_or_lt with hnm | hnm
  · simpa [tail,hnm] using he
  · exfalso
    apply hi n hn (by omega)
    rw [← he, ← lp, take_left]
    simpa [lp] using h

theorem fred {p : List ℕ} {n : ℕ} (h : p.Perm (range' 1 n))
    (hn : 1 ≤ n) (hs : (fcode p).Pairwise (fun x y => y ≤ x)) :
    ∃ q, (∃ m, 1 ≤ m ∧ q.Perm (range' 1 m)) ∧ isIndecomposable q ∧
      (fcode q).Pairwise (fun x y => y ≤ x) ∧ fpart q = fpart p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hi : isIndecomposable p
    · exact ⟨p,⟨n,hn,h⟩,hi,hs,rfl⟩
    unfold isIndecomposable at hi
    push Not at hi
    obtain ⟨k,hk,hl,he⟩ := hi
    have lp : p.length = n := by simpa using h.length_eq
    have hk' : k < n := by omega
    have hd : (p.drop k).Perm (range' (1+k) (n-k)) := by
      have ha : (p.take k ++ p.drop k).Perm (range' 1 k ++ range' (1+k) (n-k)) := by
        rw [take_append_drop,frange,Nat.add_sub_of_le hk'.le]
        exact h
      exact (perm_append_left_iff _).mp ((he.symm.append (Perm.refl _)).trans ha)
    have hc : fcode p = fcode (p.take k) ++ fcode (p.drop k) := by
      rw [← fcode_append (fsep he hd),take_append_drop]
    rw [hc,pairwise_append] at hs
    obtain ⟨q,hq,hi,hc',he'⟩ := ih k hk' he hk hs.1
    refine ⟨q,hq,hi,hc',he'.trans ?_⟩
    have hz := fzero (p:=p.take k) (by simp; omega)
    have hempty : (fcode (p.drop k)).filter (fun x => decide (0 < x)) = [] := by
      apply filter_eq_nil_iff.mpr
      intro x hx
      have := hs.2.2 0 hz x hx
      simp; omega
    unfold fpart
    rw [hc,filter_append,hempty,append_nil]

theorem fsum (p : List ℕ) : (fpart p).sum = inversions p := by
  rw [finv]
  unfold fpart
  generalize fcode p = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : 0 < x
    · simp [h,ih]
    · have : x = 0 := by omega
      simp [this,ih]

theorem fnd {p : List ℕ} {n : ℕ} (h : p.Perm (range' 1 n)) : p.Nodup :=
  h.nodup_iff.mpr (nodup_range' 1)

theorem fmap {k : ℕ} {p : List ℕ} (h : p ∈ avoiders k) : fpart p ∈ gapPartitions k := by
  obtain ⟨n,hn,he,_,hi,h1,h2⟩ := h
  have hg := (f132 (fnd he)).mp h1
  have hs := (fmono (fnd he)).mp hg
  have hl : p.length = n := by simpa using he.length_eq
  refine ⟨⟨hs.sublist filter_sublist, ?_, (fsum p).trans hi⟩, ?_⟩
  · intro x hx
    exact of_decide_eq_true (mem_filter.mp hx).2
  · apply (fgap (by omega) hs).mp
    intro hd
    exact h2 ((f4321 p).mpr ((fdec_code hg (fnd he) 4).mpr hd))

theorem finj {k : ℕ} {p q : List ℕ} (h : p ∈ avoiders k) (g : q ∈ avoiders k)
    (eq : fpart p = fpart q) : p = q := by
  obtain ⟨n,hn,he,hi,_,hx,_⟩ := h
  obtain ⟨m,hm,hf,hj,_,hy,_⟩ := g
  have hp := (fmono (fnd he)).mp ((f132 (fnd he)).mp hx)
  have hq := (fmono (fnd hf)).mp ((f132 (fnd hf)).mp hy)
  rcases le_total n m with hnm | hmn
  · exact fshort hn he hf hp hq eq hj hnm
  · exact (fshort hm hf he hq hp eq.symm hi hmn).symm

theorem fsurj {k : ℕ} {t : List ℕ} (h : t ∈ gapPartitions k) :
    ∃ p ∈ avoiders k, fpart p = t := by
  obtain ⟨⟨ht,hpos,hk⟩,hg⟩ := h
  let n := t.sum + t.length + 1
  have hr : (range' 1 n).Pairwise (· < ·) := by
    exact (pairwise_lt_range' 1)
  obtain ⟨p,hp,hc⟩ := fbuild t hr (by simp [n])
  have hs : (fcode p).Pairwise (fun a b => b ≤ a) := by
    rw [hc,pairwise_append]
    refine ⟨ht,?_,?_⟩
    · generalize (range' 1 n).length - t.length = u
      induction u with
      | zero => simp
      | succ u ih =>
        rw [replicate_succ,pairwise_cons]
        exact ⟨fun x hx => (eq_of_mem_replicate hx).le,ih⟩
    · intro a _ b hb
      rw [eq_of_mem_replicate hb]
      exact Nat.zero_le _
  have e : fpart p = t := by
    have hfilter : t.filter (fun x => decide (0 < x)) = t :=
      filter_eq_self.mpr (fun x hx => decide_eq_true (hpos x hx))
    unfold fpart
    rw [hc, filter_append,hfilter]
    simp
  obtain ⟨q,⟨m,hm,hq⟩,hi,hsq,he⟩ := fred hp.symm (by unfold n; omega) hs
  have eq := he.trans e
  have nd := fnd hq
  have good := (fmono nd).mpr hsq
  have hl : q.length = m := by simpa using hq.length_eq
  refine ⟨q,⟨m,hm,hq,hi,?_,(f132 nd).mpr good,?_⟩,eq⟩
  · rw [← fsum,eq,hk]
  · intro hd
    apply (fgap (by omega) hsq).mpr (by rw [eq]; exact hg)
    exact (fdec_code good nd 4).mp ((f4321 q).mp hd)

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  apply Set.ncard_congr (fun p _ => fpart p)
  · exact fun _ h => fmap h
  · exact fun _ _ h g => finj h g
  · intro t ht
    obtain ⟨p,hp,he⟩ := fsurj ht
    exact ⟨p,hp,he⟩
