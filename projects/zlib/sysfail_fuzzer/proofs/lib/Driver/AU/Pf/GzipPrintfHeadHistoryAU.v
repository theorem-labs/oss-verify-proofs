(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzCallInstFkSAU GzRclientInstSAU
  GzVprintfSAU GzOpenSAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadStepAU GzipPrintfHeadFactsAU GzipPrintfHeadFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (table d bs) p g).
Local Notation start := LibBlkMapA.ab3_addr.
Local Notation size := LibBlkMapA.ab3_size.
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation slot k := (GzCallAU.to_ablockS k).
Local Notation wz := (Z_to_bv 64).
Section History.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation client := (C.gzc_aclientA AI).
Local Notation arguments := (GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA client).
Local Notation call_post := (GzOpenSAU.cpostA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma block_member LB bs FK k : In k bs -> In (slot k) (blocks LB bs FK).
Proof. intros entry;apply in_or_app;left;apply in_map;apply in_or_app;right;exact entry. Qed.

Theorem carry resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
    p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx D my sy dy bys gy fy Ry :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r
    T mx sx dx bx gx fx Rx ->
  call_post D (wz (bv_unsigned sp-128)) tp L Rx LB bx FK (window dx bx p gx) lo mx sy dy my bys fy B Ry ->
  GzCallAU.gz_bkeepA dx dy bx (window dx bx p gx) ->
  gz_self gy=gz_self gx -> (forall b, In b (gz_blks gy) -> In b (gz_blks gx) \/ DState.d_alloc_n dx<=Z.of_N b) ->
  (forall a,window dy bys p gy a -> window d bs p g a \/ window dx bx p gx a \/ ~ client (blocks LB bs FK) (bv_unsigned sp) a) /\
  (forall a,GzipPrintfHeadStepAU.gzv_args_regA slots args a -> ~window dy bys p gy a).
Proof.
  intros input saved returned keep self fresh.
  pose proof input as (_ & _ & _ & _ & _ & _ & _ & _ & initial & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args0 & _).
  pose proof initial as [(heap0 & _ & _ & _ & _ & sys0 & _ & _ & page & _) _].
  pose proof saved as (_ & _ & _ & _ & outer & _ & _ & _ & _ & before & _ & _ & _ & args1 & _).
  pose proof before as [(_ & tbl & nodup & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof returned as [(_ & _ & _ & _ & new_heap & tbl' & _ & _ & _ & _ & survive & _) (_ & nodup' & _)].
  pose proof outer as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & prior & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room).
  change (lo<=bv_unsigned sp-E.depth) in room. assert (128<=E.depth) by (apply Z.leb_le;reflexivity).
  unfold GzCallAU.GZA_PAGE in page.
  pose proof (GzFpKeepSAU.fpk_a_of heap (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI)
    L Ry _ dx dy LB bx bys FK my p gx gy (window dx bx p gx) new_heap tbl nodup tbl' nodup' survive keep ids self fresh) as origin.
  assert (basis:forall a,window dy bys p gy a -> window d bs p g a \/ window dx bx p gx a \/ ~client (blocks LB bs FK) (bv_unsigned sp) a).
  { intros a new. destruct (origin a new) as [now|[now|unlisted]]; try solve [right;now left].
    destruct new as [handle|(b & k & b_live & other & bk & inside)]; [right;left;now left|].
    destruct (GzFpKeepSAU.in_ablk3_dec bs a) as [(old & live & previous)|apart].
    - destruct (prior old live) as [still|touched].
      + exfalso;apply unlisted. exists old;split;[apply in_or_app;now right|exact previous].
      + destruct (touched a previous) as [init|cut];[now left|right;now left].
    - right;right. pose proof (LibBlkMapA.bmapA_In _ _ _ _ bk) as live.
      pose proof (block_member LB bys FK k live) as member.
      eapply (GzRclientInstSAU.gzc_aclient_freshA AI L L R Ry _ _ (blocks LB bs FK) (blocks LB bys FK) m my k (bv_unsigned sp) a
        heap0 new_heap member inside).
      + intros (old & listed & byte). apply in_app_or in listed. destruct listed as [real|fake].
        * apply in_map_iff in real. destruct real as (j & <- & known). apply in_app_or in known; destruct known.
          -- apply unlisted. exists j;split;[apply in_or_app;now left|exact byte].
          -- apply apart. exists j;tauto.
        * apply (GzCallInstFkSAU.gzc_aheap_fk_apartA AI L Ry _ LB bys FK my k a new_heap (in_or_app _ _ _ (or_intror live)) inside).
          now exists old.
      + destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ new_heap member) as (_ & _ & high).
        change (start k+size k<=ATOP) in high. lia. }
  split; [exact basis|]. intros x region touch.
  destruct (GzipPrintfHeadFactsAU.gzv_tl_argreg2A C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA client m mx
    (table d bs) (table dx bx) p g gx (blocks LB bs FK) sp tp slots args x args0 args1 region) as (w & s & inside & initial_arg & current_arg).
  destruct initial_arg as (pad0 & _ & _ & padding0 & _ & _ & _ & outside0 & _).
  destruct current_arg as (pad & _ & _ & padding & _ & _ & _ & outside1 & kind).
  unfold GzipPrintfHeadStepAU.gzv_s_regA in inside. pose proof (Z.mod_pos_bound (-(bv_unsigned w+Prelim.zlength s+1)) 8 ltac:(lia)) as pad_size.
  assert (length0:0<=Prelim.zlength s) by (unfold Prelim.zlength;lia).
  assert (characters:forall y,bv_unsigned w<=y<bv_unsigned w+Prelim.zlength s+1 -> ~window dy bys p gy y).
  { intros y ch use. destruct (basis y use) as [bad|[bad|nonclient]]; [apply (outside0 y);[lia|exact bad]|apply (outside1 y);[lia|exact bad]|].
    destruct use as [old|(b & k & live & other & bk & byte)]; [apply (outside1 y);[lia|now left]|].
    destruct kind as [(global & _)|(listed & _)].
    - destruct global as (addr & len & row & _ & lower & upper).
      pose proof (GzipPrintfHeadFactsAU.gzv_tl_globs_imgA addr len row) as img.
      pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ new_heap (block_member LB bys FK k (LibBlkMapA.bmapA_In _ _ _ _ bk))) as start_img.
      change (AddrAUS.img_hi<=start k) in start_img. lia.
    - destruct listed as (k0 & member & low & high). apply nonclient. eapply (C.gzc_aclient_heapA AI); [exact member|]. lia. }
  destruct (Z_lt_le_dec x (bv_unsigned w+Prelim.zlength s+1)) as [ch|pad_byte]; [apply (characters x);[lia|exact touch]|].
  destruct touch as [handle|(b & k & live & other & mapped & byte)].
  - apply (outside1 x); [lia|now left].
  - pose proof (ZdEndA2.ablk3_factsA AI _ _ _ _ _ k new_heap (block_member LB bys FK k (LibBlkMapA.bmapA_In _ _ _ _ mapped)))
      as (_ & _ & _ & aligned & _). change (start k mod 16=0) in aligned.
    assert (nul:start k<=bv_unsigned w+Prelim.zlength s<start k+size k) by (clear -byte inside pad_byte aligned;Z.div_mod_to_equations;lia).
    apply (characters (bv_unsigned w+Prelim.zlength s)); [lia|right;exists b,k;tauto].
Qed.
End History.
