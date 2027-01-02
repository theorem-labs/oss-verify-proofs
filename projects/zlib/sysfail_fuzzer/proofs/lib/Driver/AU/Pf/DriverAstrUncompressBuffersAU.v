(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA BlkFactsKA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Contract := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
  Lemma split_bytes : forall (m : mem) A n k bs, (k <= n)%nat ->
    rw_cells segs m A [CB n bs] ->
    rw_cells segs m A [CB k (firstn k bs)] /\ rw_cells segs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
  Proof.
    intros m A n k bs Hk H.
    assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
    assert (R : rw_cells segs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact H| | |].   
      - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app segs m A _ _)) in R.
    destruct R as [R1 R2]. split; [exact R1|].
    cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
  Qed.

  
  Lemma chain_header : forall m head ar LA b A sz, arena_chain segs m head ar LA -> In (b, A, sz) LA ->
    exists nx, rw_cells segs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
  Proof.
    intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin;
      cbn in CH, Hin; try contradiction.
    destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
    - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
    - exact (IH nx LA b A sz CH' Hin).
  Qed.

  
  Lemma input_prefix : forall m A nx, rw_cells segs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 8208)] ->
    bytes_at segs m (A + 16 - 4) (to_bytes [0; 0; 0; 0]).
  Proof.
    intros m A nx CC.
    
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app segs m A
                         [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
    replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
      by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
    replace (A + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A + 16 - 4) in ZB2 by (cbn; clear; lia).
    exact ZB2.
  Qed.

Lemma pointer_agrees : forall m A (x y : word), rw_cells segs m A [C8 x] -> rw_cells segs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Section Buffers.
  Context {rc : runConstT}.
  Lemma from_frame F fb R d s m c la lbl err src dst n cap :
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    Block.ablk fb (fb+1024) ->
    0 < src < 2^64 -> 0 < dst < 2^64 ->
    rw_cells segs m AddrAUS.d_sc_in [C8 (wz src)] ->
    rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] ->
    0 <= n <= 8192 -> 0 <= cap <= 16384 ->
    let lb := ac_lb F ++ la in let fk := ac_fk (arm_ctxA F fb) in
    exists junk,
      bytes_at segs m (src-4) (to_bytes [0;0;0;0]) /\ rw_cells segs m dst [CB (Z.to_nat cap) junk] /\
      Contract.zc_clientA AI lb fk (ac_s1 F) (src-4) (n+4) /\
      Contract.zc_clientA AI lb fk (ac_s1 F) dst cap /\
      (forall o, 0 <= o -> o+8<=1024 -> Contract.zc_clientA AI lb fk (ac_s1 F) (fb+o) 8) /\
      Contract.in_blocksSAE lb (src-4) (n+4) /\ Contract.in_blocksSAE lb dst cap /\
      (forall o, 0<=o -> o+8<=1024 -> Contract.in_fake_listSAE fk (fb+o) 8) /\
      (src+n<=dst \/ dst+cap<=src-4) /\ (src+n<=fb \/ fb+1024<=src-4) /\
      (dst+cap<=fb \/ fb+1024<=dst) /\
      AddrAUS.img_hi<=src-4 /\ AddrAUS.img_hi<=dst /\ AddrAUS.img_hi<=fb /\
      src+n<=2^47 /\ dst+cap<=2^47 /\ fb+1024<=2^47 /\
      Contract.slice_okSAE R m (src-4) (n+4) /\ Contract.slice_okSAE R m dst (Z.max 1 cap).
  Proof.
    intros opened block src_range dst_range src_cell dst_cell ni co lb fk.
    destruct opened as (_ & _ & _ & chain & scratch & heap & _).
    destruct scratch as (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a & b & g & h & j1 & j2 & j3 &
                         layout & cin & cout & _ & _ & _ & output & _).
    assert (s1 : In (p1,a,8208) la) by (rewrite layout; apply in_or_app; right; cbn; tauto).
    assert (s2 : In (p2,b,16400) la) by (rewrite layout; apply in_or_app; right; cbn; tauto).
    assert (full : forall x, In x la -> In x (ac_lb (arm_ctxA F fb) ++ la ++ lbl)).
    { intros x hx. apply in_or_app; right; apply in_or_app; left; exact hx. }
    pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap (full _ s1)) as (r1 & _).
    pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap (full _ s2)) as (r2 & _).
    change (Block.ablk a (a+8208)) in r1. change (Block.ablk b (b+16400)) in r2.
    destruct (Block.ablk_lin _ _ r1) as (lo1 & _ & _ & hi1).
    destruct (Block.ablk_lin _ _ r2) as (lo2 & _ & _ & hi2).
    destruct (Block.ablk_lin _ _ block) as (lo3 & _ & _ & hi3). unfold Block.AIMG_HI in *.
    pose proof (f_equal bv_unsigned (pointer_agrees _ _ _ _ src_cell cin)) as es.
    pose proof (f_equal bv_unsigned (pointer_agrees _ _ _ _ dst_cell cout)) as ed.
    rewrite !unsigned_lit in es, ed by lia. subst src dst.
    pose proof (Opened.In_LBa_l (arm_ctxA F fb) la lbl _ (full _ s1)) as member1.
    pose proof (Opened.In_LBa_l (arm_ctxA F fb) la lbl _ (full _ s2)) as member2.
    assert (has_fb : In (ds_fkblkA fb) fk) by (left; reflexivity).
    pose proof (Opened.In_LBa_fk (arm_ctxA F fb) la lbl _ has_fb) as member3.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap member1 member2 ltac:(intro e; injection e; lia)) as apart12.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap member1 member3 ltac:(discriminate)) as apart13.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap member2 member3 ltac:(discriminate)) as apart23.
    change (a+8208<=b \/ b+16400<=a) in apart12. change (a+8208<=fb \/ fb+1024<=a) in apart13.
    change (b+16400<=fb \/ fb+1024<=b) in apart23.
    destruct (chain_header _ _ _ _ _ _ _ chain s1) as (next & header).
    destruct (split_bytes m (b+16) 16384 (Z.to_nat cap) j2 ltac:(apply Nat2Z.inj_le; change (Z.of_nat 16384) with 16384; rewrite Z2Nat.id by lia; lia) output) as [bytes _].
    assert (inside : forall x, In x la -> In x lb) by (intros x hx; apply in_or_app; right; exact hx).
    assert (client : forall x, In x la -> In (to_ablock x) (map to_ablock lb ++ fk)).
    { intros x hx. apply in_or_app; left; apply in_map; apply inside; exact hx. }
    exists (firstn (Z.to_nat cap) j2).
    split; [exact (input_prefix _ _ _ header)|]. split; [exact bytes|].
    split. { intros x hx. right; right; left. exists (to_ablock (p1,a,8208)).
      split; [apply client; exact s1|cbn; lia]. }
    split. { intros x hx. right; right; left. exists (to_ablock (p2,b,16400)).
      split; [apply client; exact s2|cbn; lia]. }
    split. { intros o ho hi x hx. right; right; left. exists (ds_fkblkA fb).
      split; [apply in_or_app; right; exact has_fb|change (fb<=x<fb+1024);lia]. }
    split. { exists (p1,a,8208). split; [apply inside; exact s1|cbn;lia]. }
    split. { exists (p2,b,16400). split; [apply inside; exact s2|cbn;lia]. }
    split. { intros o ho hi. exists SAU_DS_FKC,fb,1024. split; [exact has_fb|lia]. }
    do 9 (split; [lia|]).
    split; intros x k a0 a1 kp.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m p1 a 8208 x k heap member1); lia.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m p2 b 16400 x k heap member2); lia.
  Qed.
End Buffers.
