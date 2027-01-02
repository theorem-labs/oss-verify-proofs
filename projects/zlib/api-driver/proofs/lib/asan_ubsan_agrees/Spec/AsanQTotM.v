(* mmap-port (Q), the reuse code: malloc keeps the invariants under which free is total
   (Spec/AsanQTot.afree_total: qinv, acap), and the id counter's freshness (nfresh), so a run of mallocs and frees
   carries them from start-up (all hold at ainit). NEW.
           (              ): amalloc_keeps_x, malloc's success with what it leaves beyond akeep (amalloc_post): the new
   chunk at the id counter (its class, or its mapping and that the mapping avoids the must-avoid list), every class
   moved by a carve at most (AsanQTot.carve_ok), a_nres within one block of the secondaries held, the queues
   untouched; amalloc_k_x, the large path past a given answer of its anonymous map, with the new chunk's mapping that
   answer (what the kernel side needs to tie the chunk to the map it holds). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** every live id is below the counter *)
Definition nfresh (st : astate) : Prop := forall i ch, (a_live st) !! i = Some ch -> (i < a_next st)%N.

(** what both malloc and free keep *)
Definition akeep (st : astate) : Prop := addr_ok st /\ awf st /\ qinv st /\ acap st /\ nfresh st.

Lemma akeep_init : forall sb pa, 0 < sb -> sb + 33 * K_REGION < TWO64 - 4096 -> 0 < pa ->
  pa + K_PTRARR_RESERVE < TWO64 - 4096 -> pa mod PG = 0 -> akeep (ainit sb pa).
Proof.
  intros sb pa H1 H2 H3 H4 H5. split; [unfold addr_ok; cbn [a_space_beg a_ptr_array ainit]; lia|].
  split; [apply ainit_wf; exact H5|].
  split; [unfold qinv; cbn [a_qloc_bytes a_qglob_bytes a_qloc a_qglob ainit app];
          split; [reflexivity|]; split; [reflexivity|]; split; [constructor|]; unfold Q_CACHE, Q_MAX; lia|].
  split.
  - unfold acap, acapx, held, nbat, achunks. cbn [a_live a_qloc a_qglob a_nsec ainit app flat_map].
    rewrite map_to_list_empty. cbn [map app]. split; [constructor|].
    split; [unfold nsecs; cbn [List.filter length Z.of_nat]; lia|]. split; [lia|].
    intros c Hc. unfold cls_cap, get_cls, nprim. cbn [ainit a_cls]. rewrite lookup_empty.
    cbn [default c_num_freed c_count c_allocated_user c_mapped_user c_mapped_free_array aclass0 List.filter length Z.of_nat].
    unfold UWIN, K_FREEARR_MAX. destruct (c =? K_BATCH_CLASS); cbv beta iota; lia.
  - intros i ch H. cbn [a_live ainit] in H. rewrite lookup_empty in H. discriminate.
Qed.

(** free keeps it too *)
Lemma afree_keeps_nfresh : forall st st', a_next st' = a_next st -> (forall i c, (a_live st') !! i = Some c -> (a_live st) !! i = Some c) ->
  nfresh st -> nfresh st'.
Proof. intros st st' EN EL HF i c H. rewrite EN. exact (HF i c (EL i c H)). Qed.

Lemma achunks_finish : forall s1 ch, nfresh s1 ->
  Permutation (achunks s1 ++ [ch])
              (achunks (set_next (N.succ (a_next s1)) (set_live (<[a_next s1 := ch]> (a_live s1)) s1)) ++ []).
Proof.
  intros s1 ch HF.
  assert (FR : (a_live s1) !! (a_next s1) = None).
  { destruct ((a_live s1) !! (a_next s1)) eqn:E; [|reflexivity]. apply HF in E. lia. }
  unfold achunks. cbn [a_live a_qloc a_qglob set_next set_live]. rewrite app_nil_r.
  apply Permutation_sym. eapply Permutation_trans.
  { apply Permutation_app_tail. apply Permutation_map. apply map_to_list_insert. exact FR. }
  cbn [map snd app]. apply Permutation_cons_append.
Qed.

Lemma nfresh_finish : forall s1 ch, nfresh s1 ->
  nfresh (set_next (N.succ (a_next s1)) (set_live (<[a_next s1 := ch]> (a_live s1)) s1)).
Proof.
  intros s1 ch HF i c H. cbn [a_live a_next set_next set_live] in *.
  apply lookup_insert_Some in H as [[<- _]|[_ H]]; [lia|]. apply HF in H. lia.
Qed.

Section QTotM.
Variable AV : list (Z * Z).
Variable ATOP : Z.
Local Notation gtot := (gtotal AV ATOP).

Theorem amalloc_keeps : forall RESV st n,
  akeep st -> 0 <= n ->
  (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))) ->
  (is_primary n = false -> sec_room st /\ AV = RESV ++ asec_ranges st
                           /\ exists a, good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a) ->
  gtot (fun r => akeep (fst r)) (amalloc ATOP RESV st n) 3.
Proof.
  intros RESV st n HK Hn Hprim Hsec. pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  unfold amalloc. cbv zeta.
  destruct ((2^40 <? n) || (2^40 <? needed_size n)) eqn:BIG; [apply gtotal_ret; exact HK|].
  apply Bool.orb_false_iff in BIG as [B1 B2]. apply Z.ltb_ge in B1. apply Z.ltb_ge in B2.
  destruct (is_primary n) eqn:Hp.
  - pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
    set (c := class_id (needed_size n)) in *.
    apply (gmono AV ATOP _ _ _ (2 + 0)); [lia|].
    apply (cache_alloc_x AV ATOP); [exact Hao| exact Hwf| lia| exact (Hprim eq_refl)|].
    intros st1 r' E1 WF' EQ' M' MF' _. cbv beta iota. apply gtotal_ret. cbn [fst].
    assert (S1 : (forall c0, get_cls st1 c0 = get_cls st c0) /\ (forall c0, max_count st c0 <= max_count st1 c0)
                 /\ a_nsec st1 = a_nsec st /\ rkeep st st1 /\ addr_ok st1).
    { destruct E1 as [-> | ->].
      - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [apply rkeep_refl| exact Hao].
      - split; [intros; apply get_cls_init_cache|]. split; [intros c0; rewrite max_count_init_cache; apply max_count_le|].
        split; [unfold init_cache; destruct (a_cinit st); reflexivity|].
        split; [apply rkeep_init_cache| exact (proj2 (addr_ok_ic st) Hao)]. }
    destruct S1 as (SC & SM & SN & SK & SA). pose proof SK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    set (s1 := put_cls c r' st1).
    assert (Fr1 : nfresh s1) by (intros i ch H; cbn [s1 a_live a_next put_cls set_cls] in H |- *; rewrite K4 in H; rewrite K5; exact (Hfr i ch H)).
    pose proof (achunks_finish s1 (CPrim c n) Fr1) as PA.
    assert (AC1 : achunks s1 = achunks st) by (exact (achunks_rkeep st st1 SK)).
    split; [|split; [|split; [|split]]].
    + apply (proj2 (addr_ok_pc _ _ _)). exact SA.
    + destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
      cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_next set_live s1 put_cls set_cls].
      rewrite K3, SN, K7, K9, K2. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
      intros c0 Hc0.
      change (max_count (set_next _ (set_live _ s1)) c0) with (max_count st1 c0).
      change (get_cls (set_next _ (set_live _ s1)) c0) with (get_cls s1 c0). subst s1.
      destruct (Z.eq_dec c c0) as [<-|NE].
      * rewrite get_put_eq. exact WF'.
      * rewrite get_put_ne by exact NE. rewrite SC. eapply cls_wf_mono; [apply SM| apply W6; exact Hc0].
    + destruct Hq as (Q1 & Q2 & Q3 & Q4 & Q5). unfold qinv.
      cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_next set_live s1 put_cls set_cls]. rewrite K6, K7, K8, K9.
      repeat split; assumption.
    + destruct Hcap as (A1 & A2 & A3 & A4). rewrite AC1 in PA. split; [|split; [|split]].
      * eapply Permutation_Forall; [exact PA|]. apply Forall_app. split.
        { rewrite app_nil_r in A1. exact A1. }
        constructor; [cbn [chunk_ok]; lia| constructor].
      * rewrite <- (nsecs_perm _ _ PA), nsecs_app, nsecs_cons. cbn [csec]. change (nsecs []) with 0.
        change (a_nsec (set_next _ (set_live _ s1))) with (a_nsec st1). rewrite SN. rewrite app_nil_r in A2. lia.
      * lia.
      * intros c0 Hc0.
        change (get_cls (set_next _ (set_live _ s1)) c0) with (get_cls s1 c0).
        assert (HH : held (set_next (N.succ (a_next s1)) (set_live (<[a_next s1 := CPrim c n]> (a_live s1)) s1)) [] 0 c0
                     = held st [] 0 c0 + (if c =? c0 then 1 else 0)).
        { unfold held. rewrite <- (nprim_perm c0 _ _ PA). rewrite !nprim_app, nprim_cons. cbn [cprim]. unfold nbat.
          cbn [a_qloc a_qglob set_next set_live s1 put_cls set_cls]. rewrite K6, K8. rewrite !nprim_nil.
          destruct (c =? c0); lia. }
        rewrite HH. subst s1. destruct (Z.eq_dec c c0) as [<-|NE].
        -- rewrite get_put_eq, Z.eqb_refl. specialize (A4 c ltac:(lia)). destruct A4 as (C1 & C2 & C3).
           split; [nia|]. split; [exact M'| exact MF'].
        -- rewrite get_put_ne by exact NE. rewrite SC. replace (c =? c0) with false by (symmetry; apply Z.eqb_neq; exact NE).
           rewrite Z.add_0_r. apply A4. exact Hc0.
    + apply nfresh_finish. exact Fr1.
  - destruct (Hsec eq_refl) as (Hsr & HAV & HEX).
    assert (BIGN : 64512 < n).
    { destruct (Z_lt_dec 64512 n); auto. rewrite is_primary_iff in Hp by lia. apply Z.leb_gt in Hp. lia. }
    apply (gmono AV ATOP _ _ _ (2 + 0)); [lia|].
    apply (large_alloc_total AV ATOP); [exact Hao| exact Hsr| lia| exact HAV| exact HEX|].
    intros st1 mb Hmb Hce Hst1. cbv beta iota. unfold poison0. apply gtotal_ret. cbn [fst].
    set (ch := CSec mb (sec_map_size n) n).
    assert (S1 : a_live st1 = a_live st /\ a_next st1 = a_next st /\ a_nsec st1 = a_nsec st + 1 /\ 0 <= a_nres st1
                 /\ a_space_beg st1 = a_space_beg st /\ a_ptr_array st1 = a_ptr_array st
                 /\ a_qloc st1 = a_qloc st /\ a_qloc_bytes st1 = a_qloc_bytes st /\ a_qglob st1 = a_qglob st
                 /\ a_qglob_bytes st1 = a_qglob_bytes st /\ a_cls st1 = a_cls st /\ a_cinit st1 = a_cinit st).
    { destruct Hwf as (W1 & _). destruct Hst1 as [-> | ->]; cbn; repeat split; unfold K_CHUNKS_BLOCK; lia. }
    destruct S1 as (L1 & N1 & NS1 & NR1 & SB1 & PA1 & QL1 & QLB1 & QG1 & QGB1 & CL1 & CI1).
    assert (Fr1 : nfresh st1) by (intros i c H; rewrite N1; rewrite L1 in H; exact (Hfr i c H)).
    pose proof (achunks_finish st1 ch Fr1) as PA.
    assert (AC1 : achunks st1 = achunks st) by (unfold achunks; rewrite L1, QL1, QG1; reflexivity).
    assert (GC : forall c0, get_cls st1 c0 = get_cls st c0) by (intros; unfold get_cls; rewrite CL1; reflexivity).
    assert (MC : forall c0, max_count st1 c0 = max_count st c0) by (intros; unfold max_count; rewrite CI1; reflexivity).
    split; [|split; [|split; [|split]]].
    + unfold addr_ok in *. cbn [a_space_beg a_ptr_array set_next set_live]. rewrite SB1, PA1. exact Hao.
    + destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
      cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_next set_live]. rewrite NS1, QLB1, QGB1, PA1.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
      intros c0 Hc0.
      change (max_count (set_next _ (set_live _ st1)) c0) with (max_count st1 c0).
      change (get_cls (set_next _ (set_live _ st1)) c0) with (get_cls st1 c0). rewrite MC, GC. apply W6. exact Hc0.
    + destruct Hq as (Q1 & Q2 & Q3 & Q4 & Q5). unfold qinv. cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_next set_live].
      rewrite QL1, QLB1, QG1, QGB1. repeat split; assumption.
    + destruct Hcap as (A1 & A2 & A3 & A4). rewrite AC1 in PA. split; [|split; [|split]].
      * eapply Permutation_Forall; [exact PA|]. apply Forall_app. split.
        { rewrite app_nil_r in A1. exact A1. }
        constructor; [exact I| constructor].
      * rewrite <- (nsecs_perm _ _ PA). rewrite nsecs_app. cbn [a_nsec set_next set_live]. rewrite NS1.
        rewrite nsecs_cons. cbn [csec ch]. change (nsecs []) with 0. rewrite app_nil_r in A2. lia.
      * lia.
      * intros c0 Hc0.
        change (get_cls (set_next _ (set_live _ st1)) c0) with (get_cls st1 c0). rewrite GC.
        replace (held (set_next (N.succ (a_next st1)) (set_live (<[a_next st1 := ch]> (a_live st1)) st1)) [] 0 c0)
          with (held st [] 0 c0); [apply A4; exact Hc0|].
        unfold held. rewrite <- (nprim_perm c0 _ _ PA). rewrite !nprim_app, nprim_cons. cbn [cprim ch]. unfold nbat.
        cbn [a_qloc a_qglob set_next set_live]. rewrite QL1, QG1, !nprim_nil. destruct (c0 =? K_BATCH_CLASS); lia.
    + apply nfresh_finish. exact Fr1.
Qed.

(** what malloc's success leaves beyond akeep *)
Definition amalloc_post (st : astate) (n : Z) (r : astate * option aptr) : Prop :=
  akeep (fst r)
  /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls (fst r) c))
  /\ a_nres (fst r) <= Z.max (a_nres st) (a_nsec st + K_CHUNKS_BLOCK)
  /\ a_qloc (fst r) = a_qloc st /\ a_qloc_bytes (fst r) = a_qloc_bytes st
  /\ a_qglob (fst r) = a_qglob st /\ a_qglob_bytes (fst r) = a_qglob_bytes st
  /\ snd r = Some (a_next st) /\ a_next (fst r) = N.succ (a_next st)
  /\ exists ch, a_live (fst r) = <[a_next st := ch]> (a_live st) /\ chunk_size ch = n
       /\ (is_primary n = true -> ch = CPrim (class_id (needed_size n)) n)
       /\ (is_primary n = false -> exists mb, ch = CSec mb (sec_map_size n) n
             /\ mmap_answer_ok ATOP (sec_map_size n) mb = true /\ is_err mb = false
             /\ avoids_all mb (sec_map_size n) AV = true).

(** the large path past its anonymous map's answer [a] *)
Definition amalloc_k (RESV : list (Z * Z)) (st : astate) (n : Z) (a : Z) : AM (astate * option aptr) :=
  match amalloc ATOP RESV st n with SVis _ f => f a | SRet r => SRet r end.

Lemma amalloc_large_eq : forall RESV st n, is_primary n = false -> n <= 2^40 -> needed_size n <= 2^40 ->
  amalloc ATOP RESV st n = SVis (AMmap 0 (sec_map_size n) PROT_RW F_ANON) (amalloc_k RESV st n).
Proof.
  intros RESV st n Hp H1 H2. unfold amalloc_k, amalloc. cbv zeta.
  destruct (Z.ltb_spec (2^40) n); [lia|]. destruct (Z.ltb_spec (2^40) (needed_size n)); [lia|]. cbn [orb].
  rewrite Hp. unfold large_alloc, ev. reflexivity.
Qed.

(** the large path at a good answer [a]: amalloc_post, with the new chunk's mapping that answer *)
Lemma amalloc_k_x : forall RESV st n a,
  akeep st -> 0 <= n <= 2^32 -> is_primary n = false -> sec_room st -> AV = RESV ++ asec_ranges st ->
  good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a ->
  gtot (fun r => amalloc_post st n r /\ a_live (fst r) = <[a_next st := CSec a (sec_map_size n) n]> (a_live st))
       (amalloc_k RESV st n a) 2.
Proof.
  intros RESV st n a HK Hn Hp (Hr0 & Hr1) HAV Hg. pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  assert (BIGN : 64512 < n).
  { destruct (Z_lt_dec 64512 n); auto. rewrite is_primary_iff in Hp by lia. apply Z.leb_gt in Hp. lia. }
  assert (Hns : needed_size n <= 2^40).
  { unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
    pose proof (rz_log_range n) as Hrl.
    assert (0 <= rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
      split. apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]. apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia]. }
    destruct (is_primary n); lia. }
  simpl in Hg. destruct Hg as (Hok & Herr & Hav).
  set (ch := CSec a (sec_map_size n) n).
  (* what the success leaves, from either a_nres branch *)
  assert (POST : forall st1, (st1 = set_nsec (a_nsec st + 1) st
                              \/ (a_nsec st = a_nres st /\ st1 = set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st))) ->
     amalloc_post st n (set_next (N.succ (a_next st1)) (set_live (<[a_next st1 := ch]> (a_live st1)) st1), Some (a_next st1))
     /\ a_live (set_next (N.succ (a_next st1)) (set_live (<[a_next st1 := ch]> (a_live st1)) st1))
        = <[a_next st := ch]> (a_live st)).
  { intros st1 Hst1. unfold amalloc_post. cbn [fst snd].
    assert (NR1 : a_nres st1 <= Z.max (a_nres st) (a_nsec st + K_CHUNKS_BLOCK)).
    { destruct Hst1 as [-> | (EQN & ->)]; cbn [a_nres set_nres set_nsec]; lia. }
    assert (S1 : a_live st1 = a_live st /\ a_next st1 = a_next st /\ a_nsec st1 = a_nsec st + 1 /\ 0 <= a_nres st1
                 /\ a_space_beg st1 = a_space_beg st /\ a_ptr_array st1 = a_ptr_array st
                 /\ a_qloc st1 = a_qloc st /\ a_qloc_bytes st1 = a_qloc_bytes st /\ a_qglob st1 = a_qglob st
                 /\ a_qglob_bytes st1 = a_qglob_bytes st /\ a_cls st1 = a_cls st /\ a_cinit st1 = a_cinit st).
    { destruct Hwf as (W1 & _). destruct Hst1 as [-> | (_ & ->)]; cbn; repeat split; unfold K_CHUNKS_BLOCK; lia. }
    destruct S1 as (L1 & N1 & NS1 & NR0 & SB1 & PA1 & QL1 & QLB1 & QG1 & QGB1 & CL1 & CI1).
    assert (Fr1 : nfresh st1) by (intros i c HL; rewrite N1; rewrite L1 in HL; exact (Hfr i c HL)).
    pose proof (achunks_finish st1 ch Fr1) as PA.
    assert (AC1 : achunks st1 = achunks st) by (unfold achunks; rewrite L1, QL1, QG1; reflexivity).
    assert (GC : forall c0, get_cls st1 c0 = get_cls st c0) by (intros; unfold get_cls; rewrite CL1; reflexivity).
    assert (MC : forall c0, max_count st1 c0 = max_count st c0) by (intros; unfold max_count; rewrite CI1; reflexivity).
    split; [|cbn [a_live set_next set_live]; rewrite L1, N1; reflexivity].
    split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + split; [|split; [|split; [|split]]].
      * unfold addr_ok in *. cbn [a_space_beg a_ptr_array set_next set_live]. rewrite SB1, PA1. exact Hao.
      * destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
        cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_next set_live]. rewrite NS1, QLB1, QGB1, PA1.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
        intros c0 Hc0.
        change (max_count (set_next _ (set_live _ st1)) c0) with (max_count st1 c0).
        change (get_cls (set_next _ (set_live _ st1)) c0) with (get_cls st1 c0). rewrite MC, GC. apply W6. exact Hc0.
      * destruct Hq as (Q1 & Q2 & Q3 & Q4 & Q5). unfold qinv. cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_next set_live].
        rewrite QL1, QLB1, QG1, QGB1. repeat split; assumption.
      * destruct Hcap as (A1 & A2 & A3 & A4). rewrite AC1 in PA. split; [|split; [|split]].
        -- eapply Permutation_Forall; [exact PA|]. apply Forall_app. split.
           { rewrite app_nil_r in A1. exact A1. }
           constructor; [exact I| constructor].
        -- rewrite <- (nsecs_perm _ _ PA). rewrite nsecs_app. cbn [a_nsec set_next set_live]. rewrite NS1.
           rewrite nsecs_cons. cbn [csec ch]. change (nsecs []) with 0. rewrite app_nil_r in A2. lia.
        -- lia.
        -- intros c0 Hc0.
           change (get_cls (set_next _ (set_live _ st1)) c0) with (get_cls st1 c0). rewrite GC.
           replace (held (set_next (N.succ (a_next st1)) (set_live (<[a_next st1 := ch]> (a_live st1)) st1)) [] 0 c0)
             with (held st [] 0 c0); [apply A4; exact Hc0|].
           unfold held. rewrite <- (nprim_perm c0 _ _ PA). rewrite !nprim_app, nprim_cons. cbn [cprim ch]. unfold nbat.
           cbn [a_qloc a_qglob set_next set_live]. rewrite QL1, QG1, !nprim_nil. destruct (c0 =? K_BATCH_CLASS); lia.
      * apply nfresh_finish. exact Fr1.
    + intros c0 Hc0. change (get_cls (set_next _ (set_live _ st1)) c0) with (get_cls st1 c0). rewrite GC.
      apply carve_ok_same; reflexivity.
    + exact NR1.
    + exact QL1.
    + exact QLB1.
    + exact QG1.
    + exact QGB1.
    + rewrite N1. reflexivity.
    + cbn [a_next set_next]. rewrite N1. reflexivity.
    + exists ch. cbn [a_live a_next set_next set_live]. rewrite L1, N1.
      split; [reflexivity|]. split; [reflexivity|]. split; [intros HT; congruence|].
      intros _. exists a. split; [reflexivity|]. split; [exact Hok|]. split; [exact Herr| exact Hav]. }
  unfold amalloc_k, amalloc. cbv zeta.
  destruct (Z.ltb_spec (2^40) n); [lia|]. destruct (Z.ltb_spec (2^40) (needed_size n)); [lia|]. cbn [orb].
  rewrite Hp. unfold large_alloc, ev. cbv beta iota zeta.
  rewrite Hok, Herr. cbn [negb]. rewrite <- HAV, Hav. cbn [andb negb].
  destruct (Z.eqb_spec (a_nsec st) (a_nres st)) as [EQN|NEQ].
  - destruct (Z.ltb_spec K_PTRARR_RESERVE (8 * (a_nres st + K_CHUNKS_BLOCK))); [lia|].
    apply gtotal_vis.
    + apply good_fixed_exists. unfold addr_ok, K_PTRARR_RESERVE, K_CHUNKS_BLOCK, TWO64 in *. lia.
    + intros r Hr. apply fixed_addr_nonzero_good in Hr. 2:{ unfold addr_ok in *; lia. }
      destruct Hr as [-> Herr2]. rewrite fixed_answer_ok_self, Herr2. cbn [negb].
      unfold poison0, aret. apply gtotal_ret. apply POST. right. split; [exact EQN| reflexivity].
  - unfold poison0, aret. apply gtotal_ret. apply POST. left. reflexivity.
Qed.

Theorem amalloc_keeps_x : forall RESV st n,
  akeep st -> 0 <= n <= 2^32 ->
  (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))) ->
  (is_primary n = false -> sec_room st /\ AV = RESV ++ asec_ranges st
                           /\ exists a, good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a) ->
  gtot (amalloc_post st n) (amalloc ATOP RESV st n) 3.
Proof.
  intros RESV st n HK Hn Hprim Hsec. pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  assert (Hns : needed_size n <= 2^40).
  { unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
    pose proof (rz_log_range n) as Hrl.
    assert (0 <= rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
      split. apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]. apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia]. }
    destruct (is_primary n); lia. }
  destruct (is_primary n) eqn:Hp.
  - unfold amalloc. cbv zeta.
    destruct (Z.ltb_spec (2^40) n); [lia|]. destruct (Z.ltb_spec (2^40) (needed_size n)); [lia|]. cbn [orb].
    rewrite Hp.
    pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
    set (c := class_id (needed_size n)) in *.
    apply (gmono AV ATOP _ _ _ (2 + 0)); [lia|].
    apply (cache_alloc_x AV ATOP); [exact Hao| exact Hwf| lia| exact (Hprim eq_refl)|].
    intros st1 r' E1 WF' EQ' M' MF' CV'. cbv beta iota. apply gtotal_ret. unfold amalloc_post. cbn [fst snd].
    assert (S1 : (forall c0, get_cls st1 c0 = get_cls st c0) /\ (forall c0, max_count st c0 <= max_count st1 c0)
                 /\ a_nsec st1 = a_nsec st /\ rkeep st st1 /\ addr_ok st1).
    { destruct E1 as [-> | ->].
      - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [apply rkeep_refl| exact Hao].
      - split; [intros; apply get_cls_init_cache|]. split; [intros c0; rewrite max_count_init_cache; apply max_count_le|].
        split; [unfold init_cache; destruct (a_cinit st); reflexivity|].
        split; [apply rkeep_init_cache| exact (proj2 (addr_ok_ic st) Hao)]. }
    destruct S1 as (SC & SM & SN & SK & SA). pose proof SK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
    set (s1 := put_cls c r' st1).
    assert (Fr1 : nfresh s1) by (intros i ch HL; cbn [s1 a_live a_next put_cls set_cls] in HL |- *; rewrite K4 in HL; rewrite K5; exact (Hfr i ch HL)).
    pose proof (achunks_finish s1 (CPrim c n) Fr1) as PA.
    assert (AC1 : achunks s1 = achunks st) by (exact (achunks_rkeep st st1 SK)).
    split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + split; [|split; [|split; [|split]]].
      * apply (proj2 (addr_ok_pc _ _ _)). exact SA.
      * destruct Hwf as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
        cbn [a_nres a_nsec a_qloc_bytes a_qglob_bytes a_ptr_array set_next set_live s1 put_cls set_cls].
        rewrite K3, SN, K7, K9, K2. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact W5|].
        intros c0 Hc0.
        change (max_count (set_next _ (set_live _ s1)) c0) with (max_count st1 c0).
        change (get_cls (set_next _ (set_live _ s1)) c0) with (get_cls s1 c0). subst s1.
        destruct (Z.eq_dec c c0) as [<-|NE].
        -- rewrite get_put_eq. exact WF'.
        -- rewrite get_put_ne by exact NE. rewrite SC. eapply cls_wf_mono; [apply SM| apply W6; exact Hc0].
      * destruct Hq as (Q1 & Q2 & Q3 & Q4 & Q5). unfold qinv.
        cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_next set_live s1 put_cls set_cls]. rewrite K6, K7, K8, K9.
        repeat split; assumption.
      * destruct Hcap as (A1 & A2 & A3 & A4). rewrite AC1 in PA. split; [|split; [|split]].
        -- eapply Permutation_Forall; [exact PA|]. apply Forall_app. split.
           { rewrite app_nil_r in A1. exact A1. }
           constructor; [cbn [chunk_ok]; lia| constructor].
        -- rewrite <- (nsecs_perm _ _ PA), nsecs_app, nsecs_cons. cbn [csec]. change (nsecs []) with 0.
           change (a_nsec (set_next _ (set_live _ s1))) with (a_nsec st1). rewrite SN. rewrite app_nil_r in A2. lia.
        -- lia.
        -- intros c0 Hc0.
           change (get_cls (set_next _ (set_live _ s1)) c0) with (get_cls s1 c0).
           assert (HH : held (set_next (N.succ (a_next s1)) (set_live (<[a_next s1 := CPrim c n]> (a_live s1)) s1)) [] 0 c0
                        = held st [] 0 c0 + (if c =? c0 then 1 else 0)).
           { unfold held. rewrite <- (nprim_perm c0 _ _ PA). rewrite !nprim_app, nprim_cons. cbn [cprim]. unfold nbat.
             cbn [a_qloc a_qglob set_next set_live s1 put_cls set_cls]. rewrite K6, K8. rewrite !nprim_nil.
             destruct (c =? c0); lia. }
           rewrite HH. subst s1. destruct (Z.eq_dec c c0) as [<-|NE].
           ++ rewrite get_put_eq, Z.eqb_refl. specialize (A4 c ltac:(lia)). destruct A4 as (C1 & C2 & C3).
              split; [nia|]. split; [exact M'| exact MF'].
           ++ rewrite get_put_ne by exact NE. rewrite SC. replace (c =? c0) with false by (symmetry; apply Z.eqb_neq; exact NE).
              rewrite Z.add_0_r. apply A4. exact Hc0.
      * apply nfresh_finish. exact Fr1.
    + intros c0 Hc0. change (get_cls (set_next _ (set_live _ s1)) c0) with (get_cls s1 c0). subst s1.
      destruct (Z.eq_dec c c0) as [<-|NE].
      * rewrite get_put_eq. exact CV'.
      * rewrite get_put_ne by exact NE. rewrite SC. apply carve_ok_same; reflexivity.
    + cbn [a_nres set_next set_live s1 put_cls set_cls]. rewrite K3. lia.
    + cbn [a_qloc set_next set_live s1 put_cls set_cls]. exact K6.
    + cbn [a_qloc_bytes set_next set_live s1 put_cls set_cls]. exact K7.
    + cbn [a_qglob set_next set_live s1 put_cls set_cls]. exact K8.
    + cbn [a_qglob_bytes set_next set_live s1 put_cls set_cls]. exact K9.
    + cbn [s1 a_next put_cls set_cls]. rewrite K5. reflexivity.
    + cbn [a_next set_next s1 put_cls set_cls]. rewrite K5. reflexivity.
    + exists (CPrim c n). cbn [a_live a_next set_next set_live s1 put_cls set_cls]. rewrite K4, K5.
      split; [reflexivity|]. split; [reflexivity|]. split; [intros _; reflexivity| intros HF; congruence].
  - destruct (Hsec eq_refl) as (Hsr & HAV & HEX).
    rewrite (amalloc_large_eq RESV st n Hp ltac:(lia) Hns).
    apply gtotal_vis; [exact HEX|]. intros a Ha.
    exact (gtotal_mono AV ATOP _ _ _ _ 2 2 (fun r H => proj1 H) (le_n 2) (amalloc_k_x RESV st n a HK Hn Hp Hsr HAV Ha)).
Qed.

(** free keeps it: afree_total with the id counter's freshness, and the must-avoid list's secondary ranges shrink *)
Corollary afree_keeps : forall st id ch,
  akeep st -> (a_live st) !! id = Some ch -> 0 <= chunk_size ch <= Q_MAX -> cls_room (get_cls st K_BATCH_CLASS) ->
  exists n, gtot (fun st' => akeep st' /\ incl (asec_ranges st') (asec_ranges st)) (afree st (Some id)) n.
Proof.
  intros st id ch (Hao & Hwf & Hq & Hcap & Hfr) Hlive Hn Hroom.
  destruct (afree_total AV ATOP st id ch Hao Hwf Hq Hcap Hlive Hn Hroom) as [n Hn'].
  exists n. refine (gtotal_mono AV ATOP _ _ _ _ n n _ (le_n n) Hn').
  intros st' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _ & _).
  split; [split; [exact A1|]; split; [exact A2|]; split; [exact A3|]; split; [exact A4|]|].
  - intros i c H. rewrite A6. rewrite A7 in H. apply lookup_delete_Some in H as [_ H]. exact (Hfr i c H).
  - apply asec_ranges_incl. exact A5.
Qed.

End QTotM.
