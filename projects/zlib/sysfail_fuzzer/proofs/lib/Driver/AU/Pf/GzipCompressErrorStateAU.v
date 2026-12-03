(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA GzCompModelL GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallAU GzCallInstSAU GzOpenSAU
  GzStateKeepAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation image := DAUSImg.psegsAUS.
Local Notation blocks d bs := (bmapA (DState.d_blocks d) bs).
Local Notation relaxed := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation strict := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition state m d bs g m' d' bs' g' p :=
  relaxed m' d' bs' p g' /\ GzWriteSAU.gz_bufkeepAU (blocks d bs) (blocks d' bs') g g' /\
  (strict m d bs p g -> strict m' d' bs' p g') /\ gz_avail_in g' <= gz_avail_in g /\
  (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q', gz_next_in g' = GpBuf q') /\
  GzWriteSAU.in_bytes_keptAU (blocks d bs) g m m'.

Lemma compose m d bs g m1 d1 bs1 g1 m2 d2 bs2 g2 p :
  state m d bs g m1 d1 bs1 g1 p -> state m1 d1 bs1 g1 m2 d2 bs2 g2 p ->
  gz_size g1 = gz_size g -> state m d bs g m2 d2 bs2 g2 p.
Proof.
  intros (_ & (i1 & o1) & s1 & n1 & c1 & b1) (handle & (i2 & o2) & s2 & n2 & c2 & b2) size.
  split; [exact handle|]. split.
  - split; intros idx text found.
    + destruct (i1 _ _ found) as (t & f & e), (i2 _ _ f) as (t' & f' & e').
      exists t'. split; [exact f'|congruence].
    + destruct (o1 _ _ found) as (t & f & e), (o2 _ _ f) as (t' & f' & e').
      exists t'. split; [exact f'|congruence].
  - split; [auto|]. split; [lia|]. split.
    + intros q next nz. destruct (c1 _ next nz) as (q' & before). apply (c2 _ before). congruence.
    + intros idx text k a found mapped range. destruct (i1 _ _ found) as (t & f & e).
      rewrite (b2 idx t k a f (eq_trans e mapped) range). exact (b1 idx text k a found mapped range).
Qed.

Section Error.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation post := (@GzOpenSAU.cpostA rc (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
  GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Local Notation rep := (GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation listed LB bs FK := (GzCallAU.gz_blocksA LB bs FK).

Lemma after_error depth sp tp L R LB bs FK lo m st d m' st' d' bs' fc B R' p g g' err txt alloc :
  AMalloc_iface.AHEAP AI L R st (listed LB bs FK) m -> lbl_relA (DState.d_blocks d) bs ->
  tp = wa GzCallInstSAU.gzc_RATPA -> err <> Z_MEM_ERROR ->
  g' = gz_error_m g err (Some txt) alloc -> relaxed m d bs p g ->
  post depth sp tp L R LB bs FK (GzOpenSAU.gz_error_xA (blocks d bs) p g) lo m st' d' m' bs' fc B R' ->
  GzCallAU.gz_lkeepA d d' bs bs' -> rep m' (blocks d' bs') p g' ->
  GzStateBlkA.gz_in_heapA (blocks d' bs') g' bs' -> GzOpenSAU.gz_error_lookup_keepA g d d' ->
  state m d bs g m' d' bs' g' p.
Proof.
  intros heap paired thread nonmem -> (mode & before & have & (ok & cursor) & owned)
      ((fp & _ & _ & _ & heap' & paired' & frame & _) & _) lkeep after owned' lookup.
  destruct (GzCompModelL.gz_error_m_errmsg g err txt alloc nonmem) as (code & msg & form & oom).
  rewrite form in after, owned' |- *.
  assert (member : forall ls k, In k ls -> In (GzCallAU.to_ablockS k) (listed LB ls FK)).
  { intros ls k in_ls. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
  assert (distinct : List.NoDup (gz_blks g)) by (apply base.NoDup_ListNoDup; exact (proj1 owned)).
  assert (freed_msg : forall b, gz_msg_freed g = Some b -> exists s, gz_msg g = GzMsg b s).
  { intros b freed. unfold gz_msg_freed in freed. destruct (gz_msg g) as [|i txt'] eqn:msg0; [discriminate|].
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection freed as ->. now exists txt'. }
  assert (safe_in : forall b s, gz_in g = Some (b,s) -> gz_msg_freed g <> Some b).
  { intros b s at_b freed. destruct (freed_msg b freed) as (z & at_msg).
    exact (GzCompModelL.in_ne_msg g b s b z distinct at_b at_msg eq_refl). }
  assert (safe_out : forall b s, gz_out g = Some (b,s) -> gz_msg_freed g <> Some b).
  { intros b s at_b freed. destruct (freed_msg b freed) as (z & at_msg).
    exact (GzCompModelL.out_ne_msg g b s b z distinct at_b at_msg eq_refl). }
  assert (safe_self : gz_msg_freed g <> Some (gz_self g)).
  { intros freed. destruct (freed_msg _ freed) as (s & msg0).
    apply List.NoDup_cons_iff in distinct as [not_self _]. apply not_self. exact (GzStateP.in_owned_msg g _ _ msg0). }
  assert (retain : forall b k, gz_msg_freed g <> Some b -> blocks d bs b = Some k -> blocks d' bs' b = Some k).
  { intros b k safe old. pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ paired old) as entry.
    assert (same : ZHooksD.blk_lookup b (DState.d_blocks d') = Some (fst (fst k), ab3_size k)).
    { exact (lookup _ _ entry safe). }
    destruct (LibBlkMapKeepA.lookup_bmapA _ _ _ _ paired' same) as (k' & found & id & _).
    rewrite found. f_equal. eapply (GzCallInstSAU.gzc_aheap_id_eqA AI _ _ _ _ _ k' k heap').
    - apply member. exact (bmapA_In _ _ _ _ found).
    - apply member. exact (lkeep b _ k entry same old).
    - exact id. }
  assert (kept : forall b k a, In b (gz_blks g) -> blocks d bs b = Some k -> gz_msg_freed g <> Some b -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
       ~ (p+120 <= a < p+124) -> ~ (p+128 <= a < p+136) ->
       m' (wa a) = m (wa a) /\ (wview image m (wa a) <> None -> wview image m' (wa a) <> None)).
  { intros b k a in_g at_b safe inside off_err off_msg. pose proof (member bs k (bmapA_In _ _ _ _ at_b)) as live.
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live) as (low & _ & high).
    change (ABase.AIMG_HI <= ab3_addr k) in low. change (ab3_addr k + ab3_size k <= ATOP) in high.
    pose proof (@ATOP_hi rc). apply (frame a ltac:(unfold ABase.AIMG_HI in low; lia)
      (GzCallInstSAU.gzc_aclient_heapA AI _ _ a k live inside)).
    intros [[he|[hm|(id & freed & i & other & [eq|[]] & found & over)]]|sys]; [exact (off_err he)|exact (off_msg hm)| |].
    - subst i. destruct (freed_msg id freed) as (text & old_msg).
      assert (listed_id : In id (gz_blks g)) by (right; exact (GzStateP.in_owned_msg g id text old_msg)).
      assert (same : other = k).
      { eapply (GzCallInstSAU.gzc_aheap_blk_eqA AI _ _ _ _ _ other k a heap);
          [exact (member bs other (bmapA_In _ _ _ _ found))|exact live|exact over|exact inside]. }
      subst other. apply safe. replace b with id; [exact freed|].
      exact (proj2 (proj2 owned) id b k k listed_id in_g found at_b eq_refl).
    - rewrite thread in sys. exact (GzCallInstSAU.gzc_aheap_off_xsysA AI _ _ _ _ _ _ a heap live inside sys). }
  destruct before as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    (self & self_map & self_addr & self_size) & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  assert (cursor' : gz_size g <> 0 -> exists b s k, gz_in g = Some (b,s) /\ blocks d' bs' b = Some k /\
       rw_cells image m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in g))]).
  { intros size. destruct (cursor size) as (b & s & k & inp & map_k & field).
    exists b,s,k. split; [exact inp|]. split; [exact (retain _ _ (safe_in _ _ inp) map_k)|].
    eapply GzStateKeepAU.rw_cells_agree_wkA; [exact field| |]; intros a inside; cbn in inside;
      pose proof (kept (gz_self g) self a (or_introl eq_refl) self_map safe_self ltac:(lia) ltac:(lia) ltac:(lia)) as [bytes writable];
      assumption. }
  destruct ok as (wellformed & _ & zstr & path).
  split; [exact (conj mode (conj after (conj have (conj (conj (conj wellformed (conj oom (conj zstr path))) cursor') owned'))))|].
  split.
  - split; intros b s entry; exists s; split; [exact entry| |exact entry|].
    + destruct (proj1 (proj2 owned) b (or_intror (GzStateP.in_owned_in g b s entry))) as (k & found & _).
      now rewrite (retain _ _ (safe_in _ _ entry) found),found.
    + destruct (proj1 (proj2 owned) b (or_intror (GzStateP.in_owned_out g b s entry))) as (k & found & _).
      now rewrite (retain _ _ (safe_out _ _ entry) found),found.
  - split.
    + intros (_ & _ & _ & ((strict_ok & _) & _) & _).
      exact (conj mode (conj after (conj have (conj (conj (conj strict_ok (conj oom (conj zstr path))) cursor') owned')))).
    + split; [apply Z.le_refl|]. split; [intros q ptr _; exists q; exact ptr|].
      intros b s k a entry map_k inside. specialize (apart _ _ (GzStateP.in_owned_in g b s entry) map_k).
      exact (proj1 (kept b k a (or_intror (GzStateP.in_owned_in g b s entry)) map_k (safe_in _ _ entry) inside ltac:(lia) ltac:(lia))).
Qed.
Lemma from_result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d LB bs FK p g err txt lo B
    g' d' st' R' final alloc :
  AMalloc_iface.AHEAP AI L R st (listed LB bs FK) m -> lbl_relA (DState.d_blocks d) bs ->
  tp = wa GzCallInstSAU.gzc_RATPA -> err <> Z_MEM_ERROR ->
  g' = gz_error_m g err (Some txt) alloc -> relaxed m d bs p g ->
  GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d LB bs FK p g err txt lo B
    (g',d') st' R' final ->
  exists bs', state m d bs g (ms_mem final) d' bs' g' p.
Proof.
  intros heap paired thread nonmem model before
      (F' & fc' & preserved & u0 & u1 & u2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 &
       m' & bs' & -> & called & _ & kept & physical & owned & lookup).
  exists bs'. eapply after_error; eassumption.
Qed.
End Error.
