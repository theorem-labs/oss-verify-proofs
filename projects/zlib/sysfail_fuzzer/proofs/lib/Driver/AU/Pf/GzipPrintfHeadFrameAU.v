(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU GzCallAU GzCallInstSAU GzEntryKitAU GzDpostSeqAU GzWriteSAU
  GzStateAU GzLeafKeepAU GzRepsCAU GzRepsCKeepAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU AMalloc_iface F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU SspCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzipPrintfHeadStateAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Local Notation image := psegsAUS.
Local Notation writes sp := [(bv_unsigned sp - 128,bv_unsigned sp)].
Local Notation saved j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  [CB 24 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition depth := GzipPrintfInnerSpecAU.depth.
Section Frame.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation GD := GzRepsCAU.gz_defrepCA.
Local Notation GI := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.

Definition pre := @GzipPrintfInnerSpecAU.pre rc.
Definition state resv := GzipPrintfHeadStateAU.state heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv) AciLocaleSAU.LOCP_SAU GD GI (C.gzc_aclientA AI)
  D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA
  StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA.
Local Notation arguments := (GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).

Lemma keep_arguments m m' map p g bs sp tp slots args :
  ATOP <= bv_unsigned sp - 128 -> munch (writes sp) m m' -> wmono image m m' ->
  arguments m map p g bs sp tp slots args -> arguments m' map p g bs sp tp slots args.
Proof.
  intros floor changed mono. revert slots. induction args as [|a rest IH]; intros slots input;
    destruct slots as [|w slots]; try exact input.
  destruct input as [value tail]. split; [|exact (IH slots tail)].
  destruct a; try exact value.
  destruct value as (pad & bytes & chars & padding & positive & limit & position & remaining).
  exists pad. split; [|exact (conj chars (conj padding (conj positive (conj limit (conj position remaining)))))].
  eapply DrvAgree.bytes_at_magree; [exact (DrvAgree.magree_of_munch image _ _ _ changed mono)|exact bytes|].
  intros x bounds. cbn [outside fst snd]. split; [|exact I].
  rewrite length_app, F_fmt_fp_lib.zb_length in bounds. cbn [length] in bounds.
  unfold Prelim.zlength in position. destruct position; lia.
Qed.

Lemma entered resv FOK ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2
    fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary m' j :
  pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ->
  gz_mode g = GZ_WRITE -> munch (writes sp) m m' -> wmono image m m' -> mem_inv image m' ->
  stk image m' lo (bv_unsigned sp-128) -> rw_cells image m' (bv_unsigned sp-128) (saved j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  state resv (fun _ => True) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r
    GzVprintfSAU.GZVPRINTF_TICKS_A m' st d bs g fc R.
Proof.
  intros entry write changed mono inv stack frame.
  destruct entry as (_ & _ & pos & _ & _ & ((handle & _ & writer) & owned) & _ & pin & initial & format & _
    & _ & static & _ & _ & _ & area & above & _ & _ & _ & values & _ & bound & _).
  destruct (writer write) as [empty [strict cursor]].
  pose proof initial as [(old_heap & _ & _ & _ & _ & sys & _ & _ & page & _ ) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (lo <= bv_unsigned sp - depth) in room.
  assert (depth128 : 128 <= depth) by (apply Z.leb_le; reflexivity).
  unfold GzCallAU.GZA_PAGE in page.
  pose proof (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 128 ltac:(lia) ltac:(lia) changed mono) as edits.
  pose proof (C.gzc_pre_frameA AI ArmStmtSAU.atraces_okA (reserve resv) depth GzVprintfSAU.GZVPRINTF_TICKS_A
    L R m m' st d LB bs FK ra sp tp fc lo B initial room inv edits) as next.
  pose proof next as [(new_heap & _) _].
  assert (block_bounds : forall k, In k bs -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\
    LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  { intros k live. apply (C.gzc_aheap_below_lawA AI L R _ _ m (GzCallAU.to_ablockS k) old_heap).
    unfold blocks. apply in_or_app; left. apply in_map. now apply in_or_app; right. }
  assert (rep : GzStateAU.gzrepA GD GI m' (table d bs) p g).
  { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo) (sp:=bv_unsigned sp); [eapply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA
    |eapply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA|exact handle|exact owned
    |exact block_bounds|lia|exact mono|exact (proj2 edits)]. }
  assert (full : stk image m' lo (bv_unsigned sp)).
  { apply (stk_merge image m' lo (bv_unsigned sp-128) (bv_unsigned sp) stack); [|lia].
    pose proof (stk_of_rw_cells image m' _ _ frame) as allocated.
    change (stk image m' (bv_unsigned sp-128) (bv_unsigned sp-128 + 128)) in allocated.
    replace (bv_unsigned sp-128+128) with (bv_unsigned sp) in allocated by lia; exact allocated. }
  unfold state, GzipPrintfHeadStateAU.state. cbv zeta.
  split; [exists j; exact frame|]. split; [exact stack|]. split.
  - split; [exact write|]. split; [exact rep|]. split; [exact empty|]. split; [|exact owned]. split; [exact strict|].
    intros size. destruct (cursor size) as (b & data & k & found & mapped & cell).
    exists b,data,k. split; [exact found|]. split; [exact mapped|].
    pose proof handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    destruct self as (k0 & lookup & addr & size0).
    pose proof (block_bounds k0 (GzStateAU.gz_in_heapA_blk _ _ _ _ k0 owned (or_introl eq_refl) lookup)) as bounds.
    eapply DrvAgree.rw_cells_magree; [exact (DrvAgree.magree_of_munch image _ _ _ changed mono)|exact cell|].
    intros byte_addr hx. cbn [cells_size csize GzStateP.c8] in hx. cbn [outside fst snd]; split; [lia|exact I].
  - split; [exact I|]. split.
    + eapply (GzDpostSeqAU.gz_call_post_frameA image AddrAUS.img_lo AddrAUS.img_hi heap (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
        (reserve resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI));
        [exact initial|exact edits|exact inv|exact full].
    + split; [intros x e old; now left|]. split; [intros x e k _ _ found; exact (LibBlkMapA.bmapA_In _ _ _ _ found)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact next|]. split.
      * rewrite thread in pin |- *. eapply C.gzc_locpin_frameA with (lo:=lo) (sp:=bv_unsigned sp); [split; apply Z.leb_le; reflexivity|exact pin|lia|exact edits].
      * split.
        -- eapply DrvAgree.bytes_at_magree; [exact (DrvAgree.magree_of_munch image _ _ _ changed mono)|exact format|].
           intros x bounds. rewrite length_app,F_fmt_fp_lib.zb_length in bounds; cbn [length] in bounds.
           pose proof (proj1 (@ATOP_range rc)). assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT <= ATOP_MIN) by (apply Z.leb_le; reflexivity).
           change (A + Z.of_nat (length fmt) + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT) in static.
           rewrite Nat2Z.inj_add in bounds. cbn [outside fst snd]; split; [lia|exact I].
        -- split.
           ++ eapply DrvAgree.bytes_at_magree; [exact (DrvAgree.magree_of_munch image _ _ _ changed mono)|exact area|].
              intros x hx. cbn [outside fst snd]; split; [lia|exact I].
           ++ split; [exact (keep_arguments m m' _ p g _ sp tp slots args ltac:(lia) changed mono values)|].
              split; [eapply SspCellsA.ssp_cellsA; rewrite <- AInstanceFSAU.AI_SA_E; exact new_heap|].
              split; [exact bound|]. split; [intros a touched; now left|]. split; [lia|].
              exact (GzSlotLeafSA.gzrepA_blkA GD GI m' _ p g rep).
Qed.
End Frame.
