(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzWrite_m GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU GzWriteSAU
  GzCallInstSAU GzCallInstAhSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.

Lemma write_fields dr ir m map p g :
  GzStateAU.gzrepA dr ir m map p g ->
  rw_cells psegsAUS m (p + 28) [C4 (wa (gz_fd g))] /\
  rw_cells psegsAUS m (p + 76) [C4 (wa (gz_again g))] /\ -2^31 <= gz_fd g < 2^31.
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & self & cells & lp1 & lp2 & lz1 & lz2 & (_ & _ & _ & fd & _) & rest).
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 5 cells ltac:(cbn; lia)) as c28.
  pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 14 cells ltac:(cbn; lia)) as c76.
  cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in c28, c76.
  exact (conj c28 (conj c76 fd)).
Qed.

Lemma internal_input dr ir m d lbl p g q ext :
  let map := LibBlkMapA.bmapA (DState.d_blocks d) lbl in
  GzWriteSAU.gz_whandle_cAU dr ir m d lbl p g ->
  gz_size g <> 0 -> gz_next_in g = GpBuf q -> 0 < gz_avail_in g ->
  exists bi bytes k,
    gz_in g = Some (bi, bytes) /\ map bi = Some k /\ In k lbl /\
    0 <= q /\ q + gz_avail_in g <= LibBlkMapA.ab3_size k /\ gz_avail_in g < 2^31 /\
    (LibBlkMapA.ab3_addr k + q + gz_avail_in g <= p \/ p + 248 <= LibBlkMapA.ab3_addr k + q) /\
    length (GzWrite_m.in_src g ext) = Z.to_nat (gz_avail_in g) /\
    Forall (fun b => 0 <= b < 256) (GzWrite_m.in_src g ext) /\
    rw_cells psegsAUS m (p + 136) [C8 (wa (LibBlkMapA.ab3_addr k + q))] /\
    bytes_at psegsAUS m (LibBlkMapA.ab3_addr k + q) (List.map (Z_to_bv 8) (GzWrite_m.in_src g ext)).
Proof.
  intros map (_ & rep & _ & ((well & _) & field) & heap) size ptr positive.
  destruct well as (_ & want & bound & _ & _ & _ & _ & _ & _ & init).
  destruct (init size) as (sz & (bi & bytes & found & len & byte_values) & cases & _).
  destruct cases as [(a & wrong)|[(zero & _)|(q' & equal & q0 & av & qhi)]]; [congruence|lia|].
  rewrite ptr in equal. injection equal as <-.
  destruct (field size) as (bi' & bytes' & k & found' & lookup & next).
  rewrite found in found'. injection found' as <- <-. change (map bi = Some k) in lookup.
  rewrite ptr in next.
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                   & self & cells & lp1 & lp2 & lz1 & lz2 & range &
                   (_ & _ & _ & _ & buffers & _) & _ & _ & apart & _).
  assert (ready : GzStateP.gz_bufs g = true).
  { unfold GzStateP.gz_bufs. rewrite (proj2 (Z.eqb_neq _ _) size). reflexivity. }
  destruct (buffers ready) as [buf _].
  assert (live : gz_in_live g = (q, q + gz_avail_in g)).
  { unfold gz_in_live. rewrite ptr, (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)). reflexivity. }
  rewrite live, found in buf. cbn [fst snd GzStateAU.buf_okA] in buf.
  destruct buf as ((k' & mapped & address & block_size) & offsets & hi & (j1 & j2 & src_cells) & shadow).
  change (map bi = Some k') in mapped. rewrite lookup in mapped. injection mapped as <-. subst ia.
  destruct (GzipCompEntryAU.gzcm_cells_splitAU psegsAUS m _ [CB (Z.to_nat q) j1] _ _ src_cells) as (_ & source & _).
  cbn [cells_size csize] in source. rewrite Nat.add_0_r, Z2Nat.id in source by lia.
  replace (q + gz_avail_in g - q) with (gz_avail_in g) in source by ring.
  pose proof (rw_cells_bytes_at _ _ _ _ source) as physical.
  cbn [cells_bytes cbytes app] in physical. rewrite app_nil_r in physical.
  assert (slice : GzWrite_m.in_src g ext = gz_slice bytes q (q + gz_avail_in g)).
  { unfold GzWrite_m.in_src, GzWrite_m.zfirst, GzWrite_m.zskip, gz_slice. rewrite ptr, found.
    cbn [GzWrite_m.buf_bytes]. replace (q + gz_avail_in g - q) with (gz_avail_in g) by ring. reflexivity. }
  pose proof (GzStateP.in_owned_in g bi bytes found) as owned.
  exists bi, bytes, k. split; [exact found|]. split; [exact lookup|]. split.
  - eapply GzStateAU.gz_in_heapA_blk; [exact heap|right; exact owned|exact lookup].
  - split; [exact q0|]. split; [clear - hi block_size; lia|]. split; [clear - bound qhi q0; lia|].
    split; [destruct (apart _ _ owned lookup); clear - H hi block_size q0; lia|].
    rewrite slice. split; [unfold gz_slice; rewrite length_firstn, length_skipn; clear - hi q0 positive; lia|].
    split; [unfold gz_slice; apply GzCompModelL.forall_firstn_keep, GzCompModelL.forall_skipn_keep; exact byte_values|].
    exact (conj next physical).
Qed.

Lemma allocated_window {rc : runConstT} (AI : AMalloc_iface.AMallocIface) L R st blocks m k a n :
  AMalloc_iface.AHEAP AI L R st blocks m -> In (GzCallAU.to_ablockS k) blocks ->
  LibBlkMapA.ab3_addr k <= a -> a + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 < n ->
  TrampSysStmt2SAU.buf_asanA m R a n.
Proof.
  intros heap listed begin end_ positive.
  destruct (GzCallInstSAU.gzc_aheap_winA AI 0 ltac:(split; apply Z.leb_le; reflexivity)
              L R st blocks m k a n heap listed begin end_ positive) as [window shadow_window].
  right. split; [exact (GzCallInstAhSAU.gzc_aheap_blk_shA AI L R st blocks m k a n heap listed begin end_ positive)|].
  split; [exact window|]. split; [exact shadow_window|].
  destruct (GzCallInstSAU.gzc_aheap_fp_lawA AI L R st blocks m k heap listed) as [fp _].
  eapply ExecF.rng_sub; [exact fp|lia|lia].
Qed.

Lemma outside_interval (a n lo hi : Z) :
  0 < n -> lo < hi -> (forall x, a <= x < a+n -> ~ (lo <= x < hi)) ->
  a+n <= lo \/ hi <= a.
Proof.
  intros positive nonempty outside.
  destruct (Z_le_gt_dec (a+n) lo), (Z_le_gt_dec hi a); try tauto.
  exfalso. apply (outside (Z.max a lo)); lia.
Qed.

Section InitialInput.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation clients := (GzCallInstSAU.gzc_aclientA AI).
  #[local] Abbreviation xsys := (GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA).
  #[local] Abbreviation kept := (GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA clients).

  Lemma at_entry dr ir m d LB LBL FK p g lo sp tp ext L R st :
    let map := LibBlkMapA.bmapA (DState.d_blocks d) LBL in
    let blocks := GzCallAU.gz_blocksA LB LBL FK in
    GzWriteSAU.gz_whandle_cAU dr ir m d LBL p g -> gz_size g <> 0 -> 0 < gz_avail_in g ->
    AMalloc_iface.AHEAP AI L R st blocks m -> ATOP <= lo -> lo < bv_unsigned sp -> tp = wa GzCallInstSAU.gzc_RATPA ->
    (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
       0 < a /\ gz_avail_in g < 2^31 /\ bytes_at psegsAUS m a (GzStateP.zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\
       GzWrite_m.byte_list ext /\ gz_avail_in g <= Z.of_nat (length ext) /\ kept blocks sp tp a (gz_avail_in g) /\
       TrampSysStmt2SAU.buf_asanA m R a (gz_avail_in g) /\
       (forall x, a <= x < a + gz_avail_in g -> ~ GzStateBlkA.gzfpA map p g x)) ->
    exists bi bytes k, let ia := GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in g) in
      gz_in g = Some (bi, bytes) /\ map bi = Some k /\ In k LBL /\
      0 <= GzWrite_m.ptr_off (gz_next_in g) /\ 0 < ia /\ gz_avail_in g < 2 ^ 31 /\
      (ia + gz_avail_in g <= lo \/ bv_unsigned sp <= ia) /\ (ia + gz_avail_in g <= p \/ p + 248 <= ia) /\
      (forall x, ia <= x < ia + gz_avail_in g -> ~ xsys tp x) /\
      length (GzWrite_m.in_src g ext) = Z.to_nat (gz_avail_in g) /\ GzWrite_m.byte_list (GzWrite_m.in_src g ext) /\
      rw_cells psegsAUS m (p + 136) [C8 (wa ia)] /\
      bytes_at psegsAUS m ia (GzStateP.zbytes (GzWrite_m.in_src g ext)) /\ TrampSysStmt2SAU.buf_asanA m R ia (gz_avail_in g).
  Proof.
    intros map blocks handle size positive heap floor frame tls external.
    destruct (gz_next_in g) as [q|a] eqn:ptr.
    - destruct (internal_input dr ir m d LBL p g q ext handle size ptr positive)
        as (bi & bytes & k & found & lookup & listed & offset & room & bound & apart & len & vals & next & physical).
      assert (member : In (GzCallAU.to_ablockS k) blocks).
      { unfold blocks, GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact listed. }
      destruct (AMalloc_iface.AI_block_bounds AI L R st blocks m _ heap member) as (low & _ & high).
      change (ABase.AIMG_HI <= LibBlkMapA.ab3_addr k) in low.
      assert (img : 0 < ABase.AIMG_HI) by (apply Z.ltb_lt; reflexivity).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in high.
      exists bi, bytes, k. cbn [GzStateP.gz_ptr_val GzWrite_m.ptr_off].
      refine (conj found (conj lookup (conj listed (conj offset (conj _ (conj bound (conj _ (conj apart (conj _ (conj len (conj vals (conj next (conj physical _))))))))))))).
      + lia.
      + left. lia.
      + intros x hx. subst tp. eapply (GzCallInstSAU.gzc_aheap_off_xsysA AI _ _ _ _ _ _ x heap member).
        change (LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k). lia.
      + eapply allocated_window; [exact heap|exact member|lia|lia|exact positive].
    - destruct (external a eq_refl positive) as (pos & bound & data & vals & enough & keep & window & outside).
      destruct handle as (_ & rep & _ & (_ & field) & ownership).
      destruct (field size) as (bi & bytes & k & found & lookup & next).
      rewrite ptr in next. change (map bi = Some k) in lookup.
      exists bi, bytes, k. cbn [GzStateP.gz_ptr_val GzWrite_m.ptr_off].
      split; [exact found|]. split; [exact lookup|]. split.
      { eapply GzStateAU.gz_in_heapA_blk; [exact ownership|right; eapply GzStateP.in_owned_in; exact found|exact lookup]. }
      split; [lia|]. split; [exact pos|]. split; [exact bound|]. split.
      { eapply outside_interval; [exact positive|exact frame|]. intros x hx.
        eapply GzCallInstSAU.gzc_client_off_stack; [exact floor| |exact (proj1 (keep x hx))].
        intros b member. exact (proj2 (proj2 (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b heap member))). }
      split.
      { eapply outside_interval; [exact positive|lia|]. intros x hx hr. apply (outside x hx). left. exact hr. }
      split; [intros x hx; exact (proj2 (keep x hx))|].
      unfold GzWrite_m.in_src. rewrite ptr. split.
      { unfold GzWrite_m.zfirst. rewrite length_firstn. clear - enough positive. lia. }
      split; [unfold GzWrite_m.zfirst; apply GzCompModelL.forall_firstn_keep; exact vals|].
      exact (conj next (conj data window)).
  Qed.
End InitialInput.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a Segs6a.

 
Lemma frame_input {rc : runConstT} m m' R a n lo sp bs :
  GzCallAU.gz_stk_chgA psegsAUS lo sp m m' -> ATOP <= lo ->
  0 < a -> 0 < n -> (a + n <= lo \/ sp <= a) -> Z.of_nat (length bs) = n ->
  TrampSysStmt2SAU.buf_asanA m R a n -> bytes_at psegsAUS m a bs ->
  TrampSysStmt2SAU.buf_asanA m' R a n /\ bytes_at psegsAUS m' a bs.
Proof.
  intros change floor pos count apart len [empty|(sh & win & win_rng & rng)] data; [lia|].
  pose proof win as (address & size & left & right & l64 & r64 & begin & end_ & shw).
  change (LayoutA.amem_rng a (n+8)) in address.
  assert (bound : a + n < 2^47).
  { unfold LayoutA.amem_rng, ShadowA.SHB in address. lia. }
  assert (shadow_kept : forall x, a <= x < a+n -> m' (wa (ShadowA.shadow_of x)) = m (wa (ShadowA.shadow_of x))).
  { intros x range. apply (GzipCompEntryAU.gzcm_heap_keep_chgAU m m' lo sp); [|exact floor|exact change].
    split.
    - unfold ShadowA.shadow_of, ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia.
      assert (0 <= x / 8) by (apply Z.div_pos; lia). lia.
    - rewrite GzCallInstSAU.gzc_shadow_of_shad. apply GzCallInstSAU.gzc_shad_below. lia. }
  split.
  - right. split.
    + eapply GzStateAU.shz_agreeA; [lia|exact sh|apply shadow_kept; lia|exact shadow_kept].
    + split; [|exact (conj win_rng rng)].
      split; [exact address|]. split; [exact size|]. exists left, right.
      refine (conj l64 (conj r64 (conj begin (conj end_ _)))).
      change Segs6a.s6a_segs with psegsAUS in *.
      unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact shw|exact (proj1 change)].
  - apply (GzStateAU.bytes_at_agreeA psegsAUS m m' a bs data).
    intros i index. apply (proj2 change). rewrite wa_unsigned by (clear - pos bound len index; lia). lia.
Qed.
