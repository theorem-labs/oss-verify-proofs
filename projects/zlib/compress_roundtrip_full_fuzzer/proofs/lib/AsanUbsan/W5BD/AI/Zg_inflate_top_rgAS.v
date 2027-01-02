(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B (            ,           ;           s1 layer 2): made by                    , the B port of        's
                           , from pc-inflate's B top W5BD/AI/Zg_inflate_top_rgA.v over             's W5BD/AI clones
   (pkg-w5bd-ai-r2); the split cites the B S / D texts W5BD/AI/Zg_infl_leaveA2S and W5BD/AI/Zg_zcallD. *)
(* AMEND-6 (       ,           ;           s1; DEV): made by                          (                     with e3
   AMEND-6's charge, the window term only, and the free-frame contract stack_malloc_contractVF in the statement
   strings; the loop statement is the regenerated loopL_okA at zero) from my AMEND-6 clone top
   W5AD/AI/Zg_inflate_top_rgA.v over             's W5AD/AI regeneration. *)
(** * W5BD.AI.Zg_inflate_top_rgAS (A text: W5AD.AI.Zg_inflate_top_rgAS) — the inflate top's SPLIT at the window malloc (g-residue,           ; item (4),
               ; r2 the e3 rebase).  NEW: a COPY of pc-inflate's e3 twin                              (        ) made by
                     , Section TOPA kept whole plus [topA_split], then [inflate_rgD_splitS] / [inflate_rgD_split]: on the
    arm that allocates the window (wants = true), the inflate entry reaches [zcall_atD] (W5AD/AI/Zg_zcallD r5) at the
    call's window size i_wszPA, whose continuation reaches e3's post (inflate_cpsG_rgR, text 4be0ffd7) for every
    vmgrow_stable / mat_stable PMc.  No malloc contract: the split stops before the allocation. *)
(*               (          ): W5B/AI/Zg_inflate_top_rgA.v from W5A/AI/Zg_inflate_top_rgA.v, stage md5                                  *)
(* At zlib's default allocator. *)
(* AMEND-6 (       ,           ;           s2; DEV): e3 AMEND-6 (                     , the window term only) over the free-frame contract (                         , W5A/A/RT_ifaceVF         ), over             's W5AD/AI regeneration of pc-inflate's kit at zero: SM0 / the theorems take stack_malloc_contractVF RT 0 (the regenerated Zg_infl_proA5.ipro_cps keeps the credit); the regenerated loopL_okA is at zero (0 <= credit, za_same 0). So the frame and the loop keep the credit and the window malloc spends mcost when [wants]; ZA_INFLATE_COSTG and lcost_any go. Made by                        from my stage A top           *)
(* pc-inflate            r2 ((B),          ): re-pointed onto        's W5N-tier A tree r9b. The stream's window is
   1 << wbits (iwsz, was 32 KB): the live chunks are i_chunksN w As (iwsz s_a) and the call's window bits are the kit's
   wbX (the header's own at windowBits 0). The loop is        's loopL_okA (invariant LINV: PATG, PATG0 at the header
   window 0, PATGz in a gzip header); the leave reads LINV through
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_linvA.LINV_leaveA (the kit's
     LVL). The model
   facts are the kit Zg_inflate_topM_rgA r2 (W5N's model half). r1 is kept at gd/parked/wb1--W5A__A__Zg_inflate_top_rgA.v.* *)
(* pc-inflate            (       , the REGION form): Zg_inflate_top_flA (the A top at a flush, C form) with the input inp at next_in P inside a live chunk, the room old at next_out Q inside a live chunk, no one-buffer offsets (                    by                       ; plain template unit-d                       ). First at bounded totals and P > 0. *)
(* w5a-carry (            ): A/Zg_inflate_topA.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Framework.Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Input Contracts.Stream.Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.P.Z_infl_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.P.Z_infl_cost_bound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.P.Z_inflate_top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zr_inflate_top_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.InflateFrameIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_leaveA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_leaveA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_infl_leaveA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_infl_leaveA2S.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_zcallD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_zcallDw.   (* [
  ,           s4 (a)] the wide split *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_proA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_proA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loopA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inflate_memA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BD.AI.Zg_infl_iface_flD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_loopLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_linvA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_zcallDwT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_proA5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_infl_leaveA2ST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_infl_leaveA2T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance default_allocator.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Lemma izs_of_pubA : forall (m : mem) L c z (p1 p2 : list byte),
  rw_cells asegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2) ->
  izq haII asegs m L z -> zs_msg z = ic_msg c -> zs_adler z = ic_adler c -> izs haII asegs m L c.
Proof.
  intros m L c z p1 p2 PUB (dt & p3 & resv & PRIV) E1 E2. exists p1, p2, dt, p3, resv.
  unfold izs_call_cells. apply (proj2 (rw_cells_app m _ _ _)). split; [exact PUB| rewrite <- E1, <- E2; exact PRIV].
Qed.

Lemma izs_to_pubA : forall (m : mem) L c, izs haII asegs m L c ->
  (exists p1 p2, rw_cells asegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2))
  /\ izq haII asegs m L (zstrm_of_icall c).
Proof.
  intros m L c (p1 & p2 & dt & p3 & resv & H). unfold izs_call_cells in H. apply (proj1 (rw_cells_app m _ _ _)) in H. destruct H as [H1 H2].
  split; [exists p1, p2; exact H1|]. exists dt, p3, resv. exact H2.
Qed.

Lemma is_window_blk_updw_core : forall s src e c, is_window_blk (updw_core s src e c) = is_window_blk s.
Proof. intros s src e c. pose proof (updw_core_shape s src e c) as E. cbv zeta in E. rewrite E. destruct s; reflexivity. Qed.
Lemma is_wbits_updw_core : forall s src e c, is_wbits (updw_core s src e c) = is_wbits s.
Proof. intros s src e c. pose proof (updw_core_shape s src e c) as E. cbv zeta in E. rewrite E. destruct s; reflexivity. Qed.
Lemma iwsz_updw_core : forall s src e c, iwsz (updw_core s src e c) = iwsz s.
Proof. intros s src e c. unfold iwsz. rewrite is_wbits_updw_core. reflexivity. Qed.
Lemma iwsz_fresh : forall s wb junk, iwsz (Z_updwin.s_fresh s wb junk) = iwsz s.
Proof. intros s wb junk. destruct s; reflexivity. Qed.
Lemma is_window_blk_fresh : forall s wb junk, is_window_blk (Z_updwin.s_fresh s wb junk) = Some wb.
Proof. intros s wb junk. destruct s; reflexivity. Qed.

Lemma w_r_mkW : forall s c r, w_r (mkW s c r) = r. Proof. reflexivity. Qed.
Lemma ichunks_unfold : forall L s, ichunks L s = match is_window_blk s with Some _ => [(il_Aw L, iwsz s)] | None => [] end ++ [(il_As L, ZI_SIZE)].
Proof. reflexivity. Qed.
Lemma w_s_mkW : forall s c r, w_s (mkW s c r) = s. Proof. reflexivity. Qed.
Lemma s_fresh_unfold : forall s (wb : ZProg.blk) junk,
  Z_updwin.s_fresh s wb junk = iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 (iwsz s)).
Proof. reflexivity. Qed.

(* the abstract stream wbits is its inflate state (IREL): W5N Zr_inflate_top_rgM.IREL_wbits *)
Lemma IREL_wbitsA : forall s_a x, IREL s_a x -> is_wbits (iz_s x) = is_wbits s_a.
Proof. exact Zr_inflate_top_rgM.IREL_wbits. Qed.

(* [N4] the live chunks of a stream at its window size (
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.ichunks_eq_inv at i_chunksN) *)
Lemma ichunksN_eq_inv : forall L sa (w : option Z) As, ichunks L sa = i_chunksN w As (iwsz sa) ->
  As = il_As L /\ match w with Some Aw => is_window_blk sa <> None /\ Aw = il_Aw L | None => is_window_blk sa = None end.
Proof.
  intros L sa w As E. unfold ichunks, i_chunksN in E. cbv [z_isize the_zapi zinst] in E.
  destruct (is_window_blk sa) eqn:EW; destruct w as [Aw|]; cbn [app] in E.
  - injection E as E1 E2. split; [symmetry; exact E2| split; [congruence| symmetry; exact E1]].
  - discriminate E.
  - discriminate E.
  - injection E as E2. split; [symmetry; exact E2| reflexivity].
Qed.

(* the stream chunks after the call: ichunks at the post state, at the post stream's window size *)
Lemma ichunks_post : forall L s_f (wn : option Z) As x',
  IREL s_f x' -> As = il_As L -> match wn with Some Aw => is_window_blk s_f <> None /\ Aw = il_Aw L | None => is_window_blk s_f = None end ->
  ichunks L s_f = i_chunksN wn As (i_wszA x').
Proof.
  intros L s_f wn As x' HI EAs HW. unfold ichunks, i_chunksN, i_wszA. rewrite (IREL_wbitsA s_f x' HI). cbv [z_isize the_zapi zinst].
  rewrite EAs. destruct wn as [Aw|].
  - destruct HW as [NE ->]. destruct (is_window_blk s_f); [reflexivity| exfalso; exact (NE eq_refl)].
  - rewrite HW. reflexivity.
Qed.

(* the rep after the call, at the post stream's chunks *)
Lemma zr_iA_post : forall (m' : mem) L' s_f x' (wn : option Z) As', IREPq haII asegs m' L' s_f (iz_z x') -> IREL s_f x' -> ATY s_f -> PATIq s_f ->
  As' = il_As L' -> match wn with Some Aw => is_window_blk s_f <> None /\ Aw = il_Aw L' | None => is_window_blk s_f = None end ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA m' (il_S L') (i_chunksN wn As'
    (i_wszA x')) x'.
Proof.
  intros m' L' s_f x' wn As' HQ HI HT HP EAs HW. rewrite <- (ichunks_post L' s_f wn As' x' HI EAs HW).
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA_intro; assumption.
Qed.

(* [pc-inflate B port           ] the both lineage's bk_ok: B's Z_zriA.PATIq = Z_irep.PATIq /\ bk_ok, and B's PATG /
   PATG0 / PATGz carry bk_ok. The leave, the window grant and updatewindow touch neither back nor mode, so bk_ok
   holds across them; the W5N model kit (topM) speaks the plain forms, so its inputs drop bk_ok and its outputs regain it. *)
Lemma bkB_lvw : forall w', is_back (w_s (lv_w w')) = is_back (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w').
Proof.
  intros [s c r]. unfold lv_w, lv_pre, s_rest. cbn [w_s w_c w_r]. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; split; reflexivity.
Qed.
Lemma bkB_updw : forall s src e cp, is_back (updw_core s src e cp) = is_back s /\ is_mode (updw_core s src e cp) = is_mode s.
Proof.
  intros s src e cp. unfold updw_core, sA. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; split; reflexivity.
Qed.
Lemma bkB_of : forall s s', is_back s' = is_back s /\ is_mode s' = is_mode s -> bk_ok s -> bk_ok s'.
Proof. intros s s' [E1 E2] H. unfold bk_ok in *. rewrite E1, E2. exact H. Qed.
Lemma LINV_of_PB : forall X w, Zg_infl_defs.LINV (ixP X) w -> bk_ok (w_s w) -> LINV X w.
Proof.
  intros X w [H|[H|H]] B; [left; exact (PATG_of_P X w H B)| right; left; split; assumption| right; right; split; assumption].
Qed.

(* [pc-inflate B port]             's B Zg_infl_linvA.LINV_leaveA at the plain LINV, without its bk_ok conjunct (topM's LVL kit is typed at W5N) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zn_win.
Lemma LINV_leaveA_PB : forall X w, ix_ok X -> WINV w -> Zg_infl_defs.LINV (ixP X) w ->
  let s := w_s w in let r := w_r w in
  Zg_infl_defs.WRAPR (is_wrap s) /\ (is_window_blk s <> None -> is_wbits s = ix_wb X) /\ is_head s = 0
  /\ (Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)
      \/ ((is_flags s = -1 \/ (FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
          /\ (is_mode s = HEAD \/ is_mode s = BAD \/ (FLAGS <= is_mode s <= HCRC)) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ (~ (FLAGS <= is_mode s <= HCRC) \/ ir_put r = 0)
  /\ (is_window_blk s <> None -> Z_infl_defs.ix_hasw (ixP X) = true)
  /\ ic_input (w_c w) = Z_infl_defs.ix_input (ixP X) /\ arr_len (Z_infl_defs.ix_input (ixP X)) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (Z_infl_defs.ix_rest0 (ixP X))) /\ Z.of_nat (length (Z_infl_defs.ix_rest0 (ixP X))) < 2^31
  /\ Z_infl_defs.ISR s
  /\ Z_infl_defs.OBYT (ixP X) w
  /\ 0 <= is_wsize s <= 32768.
Proof.
  intros X [s c r] XO HW HL.
  pose proof HL as [HP|[HP|HP]]; cbv zeta; cbn [w_s w_c w_r] in *.
  - pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    cbn [ixP Z_infl_defs.ix_wb] in Pwb.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), Pwb.
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.shl32_1_pow (ix_wb X))
        by lia.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.pow_wb_range _
        XWB0). lia. }
    split; [exact Pw|]. split; [intros _; exact Pwb|]. split; [exact Phd|].
    split. { destruct Pfl as [F|(F1 & F2 & F3 & F4)]; [left; exact F| right].
             split; [left; exact F1|]. split; [destruct F2 as [E|E]; [left| right; left]; exact E|]. split; assumption. }
    split; [left; exact Pgz|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. exact RWS.
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    split; [right; exact P1|]. split; [intros NE; exfalso; exact (NE P6)|]. split; [exact P2|].
    split. { right. split; [left; exact P3|]. split; [destruct P9 as [(M & _)|(M & _)]; [left| right; left]; exact M|]. split; assumption. }
    split. { left. destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
    split; [intros NE; exfalso; exact (NE P6)|].
    split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. rewrite P8; lia.
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & _). cbn [w_s w_c w_r] in *.
    cbn [ixP Z_infl_defs.ix_wb] in P2.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), P2.
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.shl32_1_pow (ix_wb X))
        by lia.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.pow_wb_range _
        XWB0). lia. }
    split; [unfold Zg_infl_defs.WRAPR, Zg_infl_defs.WRAPOK; lia|]. split; [intros _; exact P2|]. split; [exact P3|].
    split. { right. split; [destruct P4 as [M|M]; [right; left| right; right]; exact M|].
             split; [destruct P4 as [M|M]; [right; right| right; left]; exact M|]. split; assumption. }
    split; [right; exact P7|].
    split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. exact RWS.
Qed.
Lemma bkB_fin : forall fl stop w', bk_ok (w_s w') -> bk_ok (w_s
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w')).
Proof.
  intros fl stop w' H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w. destruct stop;
    try exact H.
  match goal with |- context [if ?b then _ else _] => destruct b end; cbn [w_s].
  - apply (bkB_of (w_s (lv_w w'))); [apply bkB_updw|]. apply (bkB_of (w_s w')); [apply bkB_lvw| exact H].
  - apply (bkB_of (w_s w')); [apply bkB_lvw| exact H].
Qed.

(** the input array at P
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_memA.iin_of_comprGA at offset
  0, the whole list) *)
Lemma iin_of_inpA : forall (m : mem) P (inp : list Z),
  u8arr asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  u8ro asegs m P (av8 (arr_of_list inp) (arr_len (arr_of_list inp))).
Proof.
  intros m P inp H HB.
  destruct (iin_of_comprGA m P inp 0 (zlength inp) H HB ltac:(lia) ltac:(unfold zlength; lia) ltac:(lia)) as (H1 & _).
  rewrite Z.add_0_r in H1.
  assert (E : zfirstn (zlength inp) (zskipn 0 inp) = inp).
  { unfold zfirstn, zskipn, zlength. rewrite Nat2Z.id. change (Z.to_nat 0) with 0%nat. cbn [skipn]. apply firstn_all. }
  rewrite E in H1. exact H1.
Qed.

Lemma u8arr_nilA : forall (m : mem) A, 0 <= A <= 2^64 -> u8arr asegs m A [].
Proof.
  intros m A H. split.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** the room bytes after the call
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_memA.uncompr_joinGA at offset
  0, no prefix or suffix; plain W5N Zr_inflate_top_rgM.room_joinR) *)
Lemma room_joinRA : forall (m : mem) Q (old : list Z) aout c put,
  0 <= put <= aout -> zlength old = aout -> put <= arr_len (ic_outbuf c) ->
  u8arr asegs m Q (Z_infl_defs.iout_bytes (to_bytes old) c put) ->
  u8arr asegs m Q (to_bytes (zstore old 0 (arr_slice (ic_outbuf c) 0 put))).
Proof.
  intros m Q old aout c put Hput Hlen Hob H.
  assert (LO : length (to_bytes old) = Z.to_nat aout) by (unfold to_bytes; rewrite length_map; unfold zlength in Hlen; lia).
  pose proof H as ((HQ0 & HQ1 & _) & _).
  rewrite Z_infl_defs.iout_bytes_length in HQ1 by (rewrite LO; lia). rewrite LO in HQ1.
  apply (uncompr_joinGA m Q old 0 aout c put); [lia| lia| unfold zlength in *; lia| exact Hob| | |].
  - change (Z.to_nat 0) with 0%nat. cbn [firstn]. apply u8arr_nilA. lia.
  - rewrite Z.add_0_r. change (Z.to_nat 0) with 0%nat. cbn [skipn]. rewrite firstn_all2 by (rewrite LO; lia). exact H.
  - rewrite skipn_all2 by (rewrite LO; lia). apply u8arr_nilA. lia.
Qed.

(* [        piece 2] the statements' room premise (flD3's, with 0 < P in the frame arm) gives TOPA's INU at some pu, ku,
   and, when the input is NULL (P <= 0, so not the frame arm), the live chunk the walk borrows as its input chunk.
   Before Section TOPA, so that the split (                      everything up to End TOPA) carries it too. *)
Lemma room_to_INU : forall RT (Σ : rts RT) (m : mem) (base : list (Z * Z)) (S P Q aout : Z),
  (in_chunk base Q aout
   \/ (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= Q /\ Q + aout <= f + fs_size k - 8)
      /\ acc asegs m Q aout /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wr_at asegs
        m Q aout
      /\ (Q + aout <= S \/ S + ZS_SIZEOF <= Q) /\ aout < 258 /\ 0 < P) ->
  exists pu ku, ((In (pu, ku) base /\ pu <= Q /\ Q + aout <= pu + ku)
                 \/ ((exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= Q /\ Q + aout <= f + fs_size kf - 8)
                     /\ acc asegs m Q aout /\ (S + 112 <= Q \/ Q + aout <= S) /\ aout < 258))
    /\ (P <= 0 -> In (pu, ku) base /\ pu <= Q /\ Q + aout <= pu + ku).
Proof.
  intros RT Σ m base S P Q aout [(pu & ku & INpu & PU1 & PU2) | (FR & ACC & _ & APS & K & PP)].
  - exists pu, ku. split; [left; split; [exact INpu| split; assumption]| intros _; split; [exact INpu| split; assumption]].
  - exists 0, 0. change ZS_SIZEOF with 112 in APS.
    split; [right; split; [exact FR| split; [exact ACC| split; [lia| exact K]]]| intros HP; lia].
Qed.

Section TOPA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contractVF RT 0.
Hypothesis UPDW : updatewindow_cpsG RT.
(* item (4): leave's split cites updatewindow's split, which needs the memcpy contract (r3: V; no malloc) *)
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADLER32 : adler32_specA.
Variable fl : Z.
Hypothesis RFL : 0 <= fl <= 6.
Hypothesis LOOPL : loopL_okA RT fl.   (* [N6a]        's loop at LINV, at the kit at ZERO (pc-inflate         0 <=
  credit, za_same 0; closed by
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_loop_closedA.inf_loopL_closed) *)

Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
Variables (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (x : istream) (p1 p2 : list byte) (lo : Z).
Variables (L0 : ilay) (s_a : inflate_state) (sf : Z) (sk : nat) (pc kc pu ku : Z) (ain aout : Z).

Notation ti := (zs_total_in (iz_z x)).
Notation to := (zs_total_out (iz_z x)).
Notation zc := (zi_zcallPA inp x aout).
Notation usp := (bv_unsigned sp).
Notation Awl := (il_Aw L0).
Notation L := (Z_irep.mkIL S As Awl P Q).
Notation rest0 := (to_bytes old).
Notation hasw := (match w with Some _ => true | None => false end).
Notation WS := (iwsz s_a).   (* [N4] the stream's window size, 1 << wbits *)
Notation wbK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.wbX inp
  x s_a aout).   (* [N4] the call's window bits (the kit's wbX) *)

Definition XA (spb Fr : Z) : ictx :=
  ipX RT Σ ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo fl sf sk L zc rest0 hasw wbK spb Fr.
Definition wP : option Prog.bptr := match w with Some _ => Some ((0%N, 0), 0) | None => None end.
Lemma topXP_eq : forall spb Fr, ixP (XA spb Fr) =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.topX ra (wz usp) gp (wz
  TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl.
Proof. intros spb Fr. unfold XA, ipX, ixP,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.topX, wP. cbn. destruct
  w; reflexivity. Qed.

Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis PUB : rw_cells asegs m S (zs_pub P ain ti Q aout to p1 p2).
Hypothesis ECH : ichunks L0 s_a = i_chunksN w As WS.
Hypothesis ES0 : il_S L0 = S.
Hypothesis HZQ : IREPq haII asegs m L0 s_a (iz_z x).
Hypothesis HIREL : IREL s_a x.
Hypothesis HATY : ATY s_a.
Hypothesis HPQ : PATIq s_a.
Hypothesis LVE : rt_live RT Σ = i_chunksN w As WS ++ base.   (* [        piece 2] F1 (a): the live list as an equation *)
Hypothesis SOK : strm_ok RT Σ m S.
Hypothesis INsf : In (sf, sk) (rt_frames RT Σ).
Hypothesis SF1 : sf <= S.
Hypothesis SF2 : S + 112 <= sf + fs_size sk - 8.
Hypothesis ENV : za_env RT Σ m sp lo.
Hypothesis UCH : updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp.   (* [                  ] the window malloc's chain, finite or wild (RT_iface.updw_chw) *)
Hypothesis CBYT : bytes_at asegs m P (to_bytes inp).
Hypothesis CRNG : Forall (fun c => 0 <= c < 256) inp.
Hypothesis LCL : zlength inp = ain.
(* [NULL] pc-inflate             next_in = NULL with no input (P = 0, ain = 0); then (pc, kc) is any live chunk *)
Hypothesis C0 : 0 < P \/ P = 0 /\ ain = 0.
Hypothesis INC : In (pc, kc) base /\ (P = 0 /\ ain = 0 \/ pc <= P) /\ P + ain <= pc + kc.
Hypothesis UBYT : bytes_at asegs m Q (to_bytes old).
Hypothesis LUC : zlength old = aout.
Hypothesis U0 : 0 < Q.
(* [        piece 2,           s4] n = 0: the out room is a live chunk of base, or a slot of a caller's frame (uncompress2's
   1-byte buf at destLen 0: acc, apart from the stream, under 258 bytes). Every site reads it through [topA_room]. *)
Hypothesis INU : (In (pu, ku) base /\ pu <= Q /\ Q + aout <= pu + ku)
  \/ ((exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= Q /\ Q + aout <= f + fs_size kf - 8)
      /\ acc asegs m Q aout /\ (S + 112 <= Q \/ Q + aout <= S) /\ aout < 258).
Hypothesis SEPCU : Q + aout <= P \/ P + ain <= Q.
Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ain < 2^31.
Hypothesis RNO : 0 <= aout /\ aout < 2^31.
Hypothesis RTO : 0 <= to /\ to < 2^64.
Hypothesis LVM : Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX.
Hypothesis CRED : mcost (i_wszPA fl inp x aout) <= rt_credit RT Σ.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZA_STACK in *; lia.

Lemma topA_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_lens
  inp old x ain aout LCL LUC). Qed.

Lemma topA_As : As = il_As L0 /\ match w with Some Aw => is_window_blk s_a <> None /\ Aw = Awl | None => is_window_blk s_a = None end.
Proof. exact (ichunksN_eq_inv L0 s_a w As ECH). Qed.

Lemma topA_hasw_iff : hasw = true <-> is_window_blk s_a <> None.
Proof. destruct topA_As as [_ HW]. destruct w as [Aw|]; [destruct HW as [NE _]; split; [intros _; exact NE| reflexivity]| split; [discriminate| intros NE; exfalso; exact (NE HW)]]. Qed.

(* [N4] the kit's window link at wP (the plain context's option bptr) *)
Lemma topA_wP : wP = None <-> is_window_blk s_a = None.
Proof. destruct topA_As as [_ HW]. unfold wP. destruct w as [Aw|]; [destruct HW as [NE _]; split; [discriminate| intros E; exfalso; exact (NE E)]| split; intros _; [exact HW| reflexivity]]. Qed.

(* [N4] a window means window bits 8..15, and then the call's bits are the stream's *)
Lemma topA_wb : hasw = true -> 8 <= is_wbits s_a <= 15 /\ wbK = is_wbits s_a.
Proof.
  intros HH. assert (NE : wP <> None) by (unfold wP; destruct w; [discriminate| discriminate HH]).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wb_win
    wP s_a (PATIq_P _ HPQ) topA_wP NE) as R.
  split; [exact R| exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.wbX_win inp x s_a
    aout R)].
Qed.

Lemma perm_split_rgA : forall (l : list (Z * Z)) (a : Z * Z) (r : list (Z * Z)), Permutation l (a :: r) ->
  exists l1 l2, l = l1 ++ a :: l2 /\ (forall e, In e r -> In e (l1 ++ l2)).
Proof.
  intros l a r HP. assert (IN : In a l) by (apply (Permutation_in _ (Permutation_sym HP)); left; reflexivity).
  destruct (in_split a l IN) as (l1 & l2 & E). exists l1, l2. split; [exact E|].
  intros e He. rewrite E in HP. apply Permutation_sym in HP. apply Permutation_cons_app_inv in HP. exact (Permutation_in _ HP He).
Qed.

Lemma topA_live : In (As, ZI_SIZE) (rt_live RT Σ) /\ (forall e, In e base -> In e (rt_live RT Σ))
  /\ (hasw = true -> exists l1 l2, rt_live RT Σ = l1 ++ (Awl, WS) :: l2 /\ (forall e, In e ([(As, ZI_SIZE)] ++ base) -> In e (l1 ++ l2)))
  /\ (exists l1 l2, rt_live RT Σ = l1 ++ (As, ZI_SIZE) :: l2 /\ (forall e, In e base -> In e (l1 ++ l2))).
Proof.
  destruct topA_As as [_ HW]. assert (LV : Permutation (rt_live RT Σ) (i_chunksN w As WS ++ base)) by (rewrite LVE; apply Permutation_refl). unfold i_chunksN in LV. cbv [z_isize the_zapi zinst] in LV. change 7176 with ZI_SIZE in LV.
  destruct w as [Aw|]; cbn [app] in LV.
  - destruct HW as [_ ->]. split; [apply (Permutation_in _ (Permutation_sym LV)); right; left; reflexivity|].
    split; [intros e He; apply (Permutation_in _ (Permutation_sym LV)); right; right; exact He|].
    split; [intros _; exact (perm_split_rgA _ _ _ LV)|].
    destruct (perm_split_rgA _ _ _ (Permutation_trans LV (perm_swap _ _ _))) as (l1 & l2 & E & Hin).
    exists l1, l2. split; [exact E|]. intros e He. apply Hin. right. exact He.
  - split; [apply (Permutation_in _ (Permutation_sym LV)); left; reflexivity|].
    split; [intros e He; apply (Permutation_in _ (Permutation_sym LV)); right; exact He|].
    split; [intros E; discriminate E|]. exact (perm_split_rgA _ _ _ LV).
Qed.

Lemma topA_lay : ilay_okA haII L s_a /\ IST haII asegs m L s_a /\ izq haII asegs m L (iz_z x).
Proof.
  destruct topA_As as [EAs _]. destruct HZQ as [ZQ ST]. destruct L0 as [S0 As0 Aw0 NI0 NO0]. cbn [il_S il_As il_Aw] in *. subst S0 As.
  destruct ST as [GA GT Gl Gw Gc Gwin ARRS LAY].
  split; [exact LAY|]. split; [constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]| exact ZQ].
Qed.

(* [        piece 2] the out room's facts, from either arm of INU: its range, its writability, its apartness from the
   state chunk, the window and the stream, and the xo_noch witness (the chunk, or the frame slot itself as ofrm) *)
Lemma topA_room :
  Q + aout <= rt_sp0 RT Σ - STACK_WIN
  /\ wr_at asegs m Q aout
  /\ (As + ZI_SIZE <= Q \/ Q + aout <= As)
  /\ (hasw = true -> Awl + WS <= Q \/ Q + aout <= Awl)
  /\ (S + 112 <= Q \/ Q + aout <= S)
  /\ (forall spb Fr, exists p k, (In (p, k) (rt_live RT Σ) \/ ofrm (XA spb Fr) p k) /\ p <= Q /\ Q + aout <= p + k
        /\ (As + ZI_SIZE <= p \/ p + k <= As) /\ (hasw = true -> Awl + WS <= p \/ p + k <= Awl)).
Proof.
  destruct topA_live as (INs & INb & LVw & (ow & owr & LVo & Hown)). destruct ENV as (HA & _).
  assert (WIN : hasw = true -> In (Awl, WS) (rt_live RT Σ)).
  { intros HH. destruct (LVw HH) as (wl1 & wl2 & LV1 & _). rewrite LV1. apply in_or_app. right. left. reflexivity. }
  destruct INU as [(INpu & PU1 & PU2) | ((f & kf & INf & F1 & F2) & ACCq & APS & K258)].
  - (* a live chunk of base: the facts the five sites derived before *)
    pose proof (af_live_range RT AF Σ m pu ku HA (INb _ INpu)) as (Pu0 & PuLO & _).
    pose proof (proj1 (af_acc_live RT AF Σ m pu ku HA (INb _ INpu))) as WRu.
    pose proof (af_live_disj RT AF Σ m As ZI_SIZE pu ku ow owr HA LVo (Hown _ INpu)) as DApu.
    pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ m sf sk HA INsf))) pu ku (INb _ INpu)) as DSpu.
    pose proof (fs_size_nonneg sk) as FSN.
    assert (DWpu : hasw = true -> Awl + WS <= pu \/ pu + ku <= Awl).
    { intros HH. destruct (LVw HH) as (wl1 & wl2 & LV1 & WIN1).
      exact (af_live_disj RT AF Σ m Awl WS pu ku wl1 wl2 HA LV1 (WIN1 (pu, ku) ltac:(cbn [app]; right; exact INpu))). }
    split; [lia|]. split; [apply (wr_at_sub m pu ku); [exact WRu| lia| lia| lia]|].
    split; [lia|]. split; [intros HH; specialize (DWpu HH); lia|]. split; [lia|].
    intros spb Fr. exists pu, ku. split; [left; exact (INb _ INpu)|]. split; [exact PU1|]. split; [exact PU2|].
    split; [exact DApu| exact DWpu].
  - (* a slot of a caller's frame (n = 0): the frame lies below the stack window and apart from every live chunk *)
    pose proof (af_frames_range RT AF Σ m f kf HA INf) as (Ff0 & FfLO & _ & FRL).
    pose proof (proj1 (af_frames_wr RT AF Σ m f kf HA INf)) as WRf. pose proof (fs_size_nonneg kf) as FSZ.
    pose proof (FRL As ZI_SIZE INs) as DAf.
    assert (DWf : hasw = true -> f + fs_size kf <= Awl \/ Awl + WS <= f) by (intros HH; exact (FRL Awl WS (WIN HH))).
    split; [lia|]. split; [apply (wr_at_sub m f (fs_size kf - 8)); [exact WRf| lia| lia| lia]|].
    split; [lia|]. split; [intros HH; specialize (DWf HH); lia|]. split; [exact APS|].
    intros spb Fr. exists Q, aout. split.
    { right. unfold ofrm, XA, ipX. cbn [ix_cfr ix_m0 ix_L il_S].
      split; [exists f, kf; split; [exact INf| lia]|]. split; [exact ACCq|].
      split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart; lia| exact K258]. }
    split; [lia|]. split; [lia|]. split; [lia| intros HH; specialize (DWf HH); lia].
Qed.

Lemma topA_xok : forall spb Fr, (spb = usp - 672 \/ spb = usp - 688) -> spb mod 32 = 0 -> FRF lo L s_a hasw Fr -> ix_ok (XA spb Fr).
Proof.
  intros spb Fr Hspb Hal (F0 & F32 & FLO & FSEG & FAs & FS & FW).
  (* [N4] the window is 2 ^ wbK = WS when there is one *)
  assert (EWB : hasw = true -> 2 ^ wbK = WS) by (intros HH; rewrite (proj2 (topA_wb HH)); reflexivity).
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & (ow & owr & LVo & Hown)). destruct topA_lay as (LAY & ST & ZQ).
  destruct ENV as (HA & MI & STK & LOW & ROOM & TOP & AL16 & SP0 & FRM & CEIL).
  destruct INC as (INpc & PC1 & PC2). destruct topA_room as (RLO & _ & RAs & RAw & _ & RNOCH). unfold zlength in LCL, LUC.
  pose proof LAY as ((As0 & As16 & AsH & AsT) & (S0 & S8 & SH & ST0) & AP & SHA & SHS & WL). cbn [il_S il_As il_Aw ii_top haII] in *.
  pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (af_live_range RT AF Σ m As ZI_SIZE HA INs) as (_ & AsLO & _).
  pose proof (af_live_range RT AF Σ m pc kc HA (INb _ INpc)) as (Pc0 & PcLO & _).
  pose proof (af_frames_range RT AF Σ m sf sk HA INsf) as (_ & SfLO & _ & SfL).
  pose proof (fun p2 n2 H => af_live_disj RT AF Σ m As ZI_SIZE p2 n2 ow owr HA LVo H) as DAs.
  assert (DApc : As + ZI_SIZE <= pc \/ pc + kc <= As) by (apply DAs; apply Hown; exact INpc).
  assert (WF : hasw = true -> 0 < Awl /\ Awl mod 16 = 0 /\ Awl + WS <= lo /\ In (Awl, WS) (rt_live RT Σ)
            /\ (Awl + WS <= pc \/ pc + kc <= Awl) /\ (Awl + WS <= Q \/ Q + aout <= Awl) /\ (As + ZI_SIZE <= Awl \/ Awl + WS <= As)
            /\ (S + 112 <= Awl \/ Awl + WS <= S) /\ (Awl + WS <= shad S \/ shad S + 14 <= Awl)).
  { intros HH. destruct (LVw HH) as (wl1 & wl2 & LV1 & WIN1). assert (INw : In (Awl, WS) (rt_live RT Σ)) by (rewrite LV1; apply in_or_app; right; left; reflexivity).
    pose proof (af_live_range RT AF Σ m Awl WS HA INw) as (W0' & WLO & _).
    pose proof (fun p2 n2 (H : In (p2, n2) ([(As, ZI_SIZE)] ++ base)) => af_live_disj RT AF Σ m Awl WS p2 n2 wl1 wl2 HA LV1 (WIN1 (p2, n2) H)) as DW. cbn [app] in DW.
    destruct (WL (proj1 topA_hasw_iff HH)) as ((_ & W16 & _) & APw & APSw & SHw).
    split; [exact W0'|]. split; [exact W16|]. split; [clear - WLO LOW RNO RTI; unfold STACK_WIN in *; lia|]. split; [exact INw|].
    split; [apply DW; right; exact INpc|]. split; [exact (RAw HH)|].
    split; [pose proof (DW As ZI_SIZE ltac:(left; reflexivity)) as D1; clear - D1 RNO RTI; lia|]. split; [exact APSw| exact SHw]. }
  constructor; cbn [XA ipX ix_L ix_flush ix_lo ix_input ix_rest0 ix_hasw ix_m0 ix_sp ix_spb ix_Fr ix_live ix_cfr ix_sp0 ix_sf ix_sk ix_frames ix_wb il_S il_As il_Aw il_NI il_NO];
    rewrite ?LI, ?LR, ?Z_to_bv_bv_unsigned; change (Z.of_nat 1%nat) with 1;
    try (let HH := fresh "HH0" in intros HH; rewrite (EWB HH); revert HH).
  - clear - Hspb Hal LOW ROOM TOP AL16 SP0 SPW RNO RTI. unfold STACK_WIN, USTACK_TOP, ZA_STACK in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact AL16|]. split; [exact Hspb|]. split; [exact Hal|]. split; [exact SP0| lia].
  - clear - S0 S8 SF2 SfLO LOW ST0 AP SHA SHS RNO RTI. unfold STACK_WIN in *.
    split; [exact S0|]. split; [exact S8|]. split; [lia|]. split; [unfold ZA_SEGTOP in ST0; lia|]. split; [exact AP|]. split; [exact SHA| exact SHS].
  - split; [exact As0|]. split; [exact As16|]. split; [clear - AsLO LOW RNO RTI; unfold STACK_WIN in *; lia| exact INs].
  - first [clear - C0 RTI RNO PC1 PC2 PcLO LOW Pc0; unfold STACK_WIN in *; lia
          | clear - C0 RTI RNO PC1 PC2 PcLO LOW Pc0 SPW SPR; unfold STACK_WIN, USTACK_TOP, ZA_STACK in *; lia].   (* [NULL] *)
  - exists pc, kc. split; [exact (INb _ INpc)|]. split; [clear - PC1 RTI RNO; lia|]. split; [clear - PC2 RTI RNO Pc0;
    lia|]. split; [clear - DApc RNO RTI; unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart; lia|].
    intros HH. rewrite (EWB HH). destruct (WF HH) as (_ & _ & _ & _ & W5 & _). clear - W5 RNO RTI. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. lia.
  - clear - U0 RTO RNO RLO LOW RTI. unfold STACK_WIN in *. lia.
  - (* [        piece 2] the room's home: a live chunk, or the frame slot itself (ofrm) *)
    destruct (RNOCH spb Fr) as (pr & kr & INr & PR1 & PR2 & PRAs & PRAw).
    exists pr, kr. split; [exact INr|]. split; [clear - PR1 RTO RNO RTI; lia|]. split; [clear - PR2 RTO RNO RTI; lia|].
      split; [clear - PRAs RNO RTI; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart; lia|].
    intros HH. rewrite (EWB HH). specialize (PRAw HH). clear - PRAw RNO RTI. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. lia.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - SEPCU RTI RTO RNO.
    lia.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - DApc PC1 PC2 RTI
    RNO As0. lia.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - RAs RTO RNO RTI.
    lia.
  - intros HH. destruct (WF HH) as (W1 & W2 & W3 & W4 & _ & _ & _ & W8 & W9). clear - W1 W2 W3 W4 W8 W9 RNO RTI.
    split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W9| exact W8].
  - intros HH. destruct (WF HH) as (W1x & _ & _ & _ & W5 & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - W5 PC1 PC2 RTI RNO
    W1x. lia.
  - intros HH. destruct (WF HH) as (_ & _ & _ & _ & _ & W6 & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - W6 RTO RNO RTI.
    lia.
  - intros HH. destruct (WF HH) as (_ & _ & _ & _ & _ & _ & W7 & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart. clear - W7 RNO RTI. lia.
  - split; [exact F0|]. split; [exact F32|]. split; [exact FLO|]. split; [exact FSEG|]. split; [exact FAs|]. split; [exact FS|].
    intros HH. rewrite (EWB HH). exact (FW HH).
  - split; [exact INsf| split; [exact SF1| exact SF2]].
  - clear - FRM RNO RTI. cbn [length ix_frames XA ipX ix_Fr ix_cfr] in *. unfold FRAMES_MAX, ZA_FRAMES in *. lia.
  - reflexivity.
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.wbX_range inp
    x s_a aout).   (* [N4] xo_wb *)
Qed.

Lemma topA_ZC : ZC zc.
Proof.
  unfold ZC, zi_zcallPA. cbn [zc_avail_out zc_input]. split; [lia|]. destruct topA_lens as (LI & _). rewrite arr_len_of_list in LI. cbn [zc_input zi_zcallPA] in LI.
  split; [rewrite LI; lia|]. unfold RefZApi.bytes_ok. exact CRNG.
Qed.

Lemma topA_INV : INV s_a.
Proof. destruct HIREL as (_ & _ & H & _). exact H. Qed.

Lemma topA_W0 : forall spb Fr, WINV (W0 s_a zc) /\ PHI (W0 s_a zc) < 64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64)
               /\ ATY (w_s (W0 s_a zc)) /\ LINV (XA spb Fr) (W0 s_a zc).   (* [N4]/[N6] LINV: PATG, PATG0 or PATGz *)
Proof.
  intros spb Fr.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_W0L ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
           LCL LUC RTI RNO HIREL HATY (PATIq_P _ HPQ) topA_wP topA_ZC) as (W1 & W2 & W3 & W4).   (* [pc-inflate B port] the plain LINV, then bk_ok of s_a *)
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|].
  apply LINV_of_PB; [rewrite (topXP_eq spb Fr); exact W4|].
  (* the entry state: s_entry turns TYPE into TYPEDO only, and bkmax is the same at both *)
  pose proof (proj2 HPQ) as BK. unfold W0, s_entry. cbn [w_s].
  destruct (is_mode s_a =? TYPE) eqn:ET; [| exact BK].
  apply Z.eqb_eq in ET. unfold bk_ok in *. rewrite ET in BK. exact BK.
Qed.

(* [N6a] the kit's leave facts LVL at topX, from        's LINV_leaveA at the A context *)
Lemma topA_LVL : forall spb Fr, ix_ok (XA spb Fr) -> forall w', WINV w' ->
  Zg_infl_defs.LINV (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.topX
    ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl) w'
    ->
  let s := w_s w' in let r := w_r w' in
  let X0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.topX ra (wz
    usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl in
  Zg_infl_defs.WRAPR (is_wrap s) /\ (is_window_blk s <> None -> is_wbits s = Z_infl_defs.ix_wb X0) /\ is_head s = 0
  /\ (Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)
      \/ ((is_flags s = -1 \/ (FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
          /\ (is_mode s = HEAD \/ is_mode s = BAD \/ (FLAGS <= is_mode s <= HCRC)) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ (~ (FLAGS <= is_mode s <= HCRC) \/ ir_put r = 0)
  /\ (is_window_blk s <> None -> Z_infl_defs.ix_hasw X0 = true)
  /\ ic_input (w_c w') = Z_infl_defs.ix_input X0 /\ arr_len (Z_infl_defs.ix_input X0) < 2^31
  /\ arr_len (ic_outbuf (w_c w')) = Z.of_nat (length (Z_infl_defs.ix_rest0 X0)) /\ Z.of_nat (length (Z_infl_defs.ix_rest0 X0)) < 2^31
  /\ Z_infl_defs.ISR s /\ Z_infl_defs.OBYT X0 w' /\ 0 <= is_wsize s <= 32768.
Proof.
  intros spb Fr XO w' HW HL. cbv zeta. rewrite <- (topXP_eq spb Fr) in HL |- *.
  pose proof (LINV_leaveA_PB (XA spb Fr) w' XO HW HL) as H. cbv zeta in H.   (* [pc-inflate B port] *)
  rewrite (ixP_wb (XA spb Fr)). exact H.
Qed.

Lemma topA_loop : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun cf => exists Σ2 spb Fr, ASTA RT Σ2 PMc (LPOSTL RT (XA spb Fr) Σ2 (inf_loop ivar_ref fl (W0 s_a zc))) cf
       /\ ix_ok (XA spb Fr) /\ IΣ RT (XA spb Fr) Σ2
       /\ rt_frames RT Σ2 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_vsh RT Σ2 = rt_vsh RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ2).
Proof.
  intros. intros T cf Hcf Hk.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct topA_lay as (LAY & ST & ZQ).
  destruct ENV as (HA & MI & STK & LOW & ROOM & TOP & AL16 & SP0 & FRM & CEIL). destruct SOK as (S8' & _ & ACC).
  destruct INC as (INpc & PC1 & PC2). destruct topA_room as (RLO & RWR & RAs & RAw & RSq & _). unfold zlength in LCL, LUC.
  pose proof LAY as ((As0 & As16 & AsH & AsT) & (S0 & S8 & SH & ST0) & _). cbn [il_S il_As ii_top haII] in As0, As16, AsH, AsT, S0, S8, SH, ST0.
  pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof topA_INV as (HCORE & [HB1 HB2] & HMF).
  pose proof (proj1 (af_acc_live RT AF Σ m pc kc HA (INb _ INpc))) as WRc.
  assert (CARR : u8arr asegs m P (to_bytes inp)).
  { destruct PC1 as [(EP0 & EA0)|PC1a].   (* [NULL] next_in = NULL: the input is empty *)
    - assert (EI0 : inp = []) by (destruct inp as [|b inp']; [reflexivity| cbn [length] in LCL; lia]).
      rewrite EI0, EP0. apply u8arr_nilA. lia.
    - split; [exact CBYT| apply (wr_at_sub m pc kc); [exact WRc| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]. }
  pose proof (iin_of_inpA m P inp CARR CRNG) as HIN. assert (LIN1 : ZIface.zlength inp = ain) by (unfold ZIface.zlength; lia).
  assert (UARR : u8arr asegs m Q (to_bytes old)) by (split; [exact UBYT| apply (wr_at_sub m Q aout); [exact RWR| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  pose proof UARR as UM.
  assert (MCN : 0 <= mcost (i_wszPA fl inp x aout)) by (unfold mcost, i_wszPA, i_wszA; match goal with |- context [2 ^ ?e <=? 64512] => pose proof (Z.pow_nonneg 2 e ltac:(lia)); destruct (2 ^ e <=? 64512) end; lia).
  apply (ipro_cps (ALLOC := default_allocator) RT AF SM0 Σ PMc ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
    fl sf sk L s_a zc rest0 hasw wbK FDO MST HA MI STK
           ltac:(ul) ltac:(ul) ltac:(ul) AL16 LOW FRM LAY) with (t0 := t0) (t1 := t1) (t2 := t2)
        (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (T := T) (c := cf).
  - eapply izs_of_pubA; [| exact ZQ| reflexivity| reflexivity].
    cbn [il_S il_NI il_NO icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out zc_strm zc_avail_out zi_zcallPA].
    rewrite !Z.add_0_r. cbn [zc_input zi_zcallPA] in LIN1. rewrite LIN1. exact PUB.
  - exact ST.
  - cbn [il_S]. apply (zsh_of_acc m S 14 S8 ltac:(lia) ltac:(ul)). change (8 * Z.of_nat 14) with ZS_SIZEOF. exact ACC.
  - cbn [il_NI]. exact HIN.
  - cbn [il_NO]. rewrite Z_infl_defs.iout_bytes_0. exact UM.
  - cbn [il_As]. exact INs.
  - exact INsf.
  - cbn [il_S]. exact SF1.
  - cbn [il_S]. exact SF2.
  - cbn [il_Aw]. intros HH. destruct (LVw HH) as (wl1 & wl2 & EW1 & _). rewrite EW1. apply in_or_app. right. left. reflexivity.
  - intros NE. apply (proj2 topA_hasw_iff). exact NE.
  - intros NE. exact (proj2 (topA_wb (proj2 topA_hasw_iff NE))).   (* [N4b-A] HWBL: with a window the call bits are the window's *)
  - pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in *. lia.
  - lia.
  - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - exact topA_xok.
  - exact Hcf.
  - intros cf1 (Σ1 & spb & Fr & Hc1 & XO & HS & FRS1 & LV1 & SP1 & VS1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & HL & Hc1'). clear Hc1.
    destruct (topA_W0 spb Fr) as (HW0 & HPHI & HT & HP).
    (* [AMEND-6] the frame kept the credit (CR1), so the loop's one credit need, 0 <= credit, is CRED's *)
    assert (LCB : 0 <= rt_credit RT Σ1) by (clear - CR1 CRED MCN; lia).
    apply (LOOPL (XA spb Fr) (W0 s_a zc) Σ1 PMc ms1 FDO MST eq_refl HL XO HS HW0 HT HP HPHI LCB T cf1 Hc1').   (* the loop at LINV, free frames *)
    intros cf2 (Σ2 & (LV2 & FRS2 & SP2 & CR2) & Hc2). apply Hk. exists Σ2, spb, Fr.
    split; [exact Hc2|]. split; [exact XO|]. split; [exact (IΣ_same RT _ Σ1 Σ2 _ HS (conj LV2 (conj FRS2 (conj SP2 CR2))))|].
    rewrite LV2, FRS2, SP2. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [rewrite (proj1 CR2); exact VS1|].
    clear - CR1 CR2. lia.
Qed.

Lemma topA_cfacts : forall spb Fr stop w',
  inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ix_ok (XA spb Fr) -> LINV (XA spb Fr) w' ->
  (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
  let c_f := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop
    w' in
  ic_avail_in c_f = ain - ic_next_in c_f /\ 0 <= ic_next_in c_f <= ain /\ ic_avail_out c_f = aout - ic_next_out c_f /\ 0 <= ic_next_out c_f <= aout
  /\ ic_next_out c_f = ir_put (w_r w') /\ ic_total_out c_f = wrap64 (to + ic_next_out c_f)
  /\ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl stop w' =
    Z_OK -> ic_total_in c_f = wrap64 (ti + ic_next_in c_f))
  /\ ic_outbuf c_f = ic_outbuf (w_c w') /\ ir_in (w_r w') = arr_len (ic_input (w_c w')) /\ - 2^31 <= ir_ret (w_r w') < 2^31.
Proof.
  intros spb Fr stop w' EL HW' XO HP' HRST. cbv zeta.
  destruct topA_lens as (LI & LR). destruct (topA_W0 spb Fr) as (HW0 & HPHI & _ & _).
  destruct topA_live as (INs & INb & _). destruct ENV as (HA & _). destruct INC as (INpc & PC1 & PC2). destruct topA_room as (RLO & _ & RAs & RAw & RSq & _). unfold zlength in LCL, LUC.
  pose proof (af_live_range RT AF Σ m pc kc HA (INb _ INpc)) as (Pc0 & PcLO & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (inf_loop_fi ti (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) fl (W0 s_a zc) (Z_inflate_glue.W0_FI s_a zc)) as HFI.
  rewrite EL in HFI. cbn [fst snd] in HFI.
  (* [                  ] zlib 1.4 (the W5N sibling's form): FIR at either stop; FI1 (total_in) on the leave arm only *)
  assert (HFR : FIR (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) w').
  { destruct stop as [|rc]; [exact (FI_FIR _ _ _ _ HFI) | exact (proj1 HFI)]. }
  destruct HFR as (FI2 & FI3 & FI4).
  assert (EIN : ir_in (w_r w') = arr_len (ic_input (w_c w'))) by (rewrite FI2, FI3; reflexivity).
  pose proof HW' as (_ & HREGS & _). destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
  pose proof (LINV_leaveA (XA spb Fr) w' XO HW' HP') as LF. cbv zeta in LF.   (* [N6a] the leave facts at LINV *)
  destruct LF as (_ & _ & _ & _ & _ & _ & Pin & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in Pin, Pout.
  rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl. cbn [Z.of_nat] in Rpl.
  destruct (Z.eq_dec (is_mode s_a) MEM) as [EM|NM].
  - rewrite (inf_loop_MEM fl (W0 s_a zc)) in EL.
    2:{ unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
    2:{ cbn [W0 w_c icall_of_zcall ic_avail_in]. unfold ZIface.zlength. lia. }
    2:{ cbn [W0 w_c icall_of_zcall ic_avail_out zc_avail_out zi_zcallPA]. lia. }
    injection EL as <- <-. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc W0 w_c w_r
      icall_of_zcall ic_avail_in ic_next_in ic_avail_out ic_next_out ic_total_out ic_total_in ic_outbuf ic_input ir_put
      ir_in ir_ret zc_strm zc_avail_out zi_zcallPA].
    rewrite arr_len_of_list in LI |- *. cbn [zc_input zi_zcallPA] in LI. rewrite LI. unfold Z_MEM_ERROR, Z_OK.
    repeat split; try lia; try reflexivity; try (intros E; discriminate E); try (rewrite Z.add_0_r; symmetry; apply wrap64_id; lia).
  - assert (HBK : BK aout to (W0 s_a zc)).
    { unfold BK, caseA, W0. cbn [w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out zc_strm zc_avail_out zi_zcallPA]. unfold arr_make. rewrite arr_len_init.
      pose proof topA_INV as (_ & _ & HMF). pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM.
      split; [reflexivity|]. unfold s_entry. destruct (Z.eqb_spec (is_mode s_a) TYPE) as [E|E]; cbn [is_mode iset_mode];
        (split; [unfold TYPEDO, MEM in *; lia|]); (split; [unfold TYPEDO, SYNC, MEM in *; lia|]); left; split; reflexivity. }
    pose proof (inf_loop_bk fl aout to (W0 s_a zc) HW0 HBK HPHI) as HB. rewrite EL in HB. destruct HB as (_ & HBK' & HRET).
    destruct stop as [|rc]; cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc].
    + destruct HFI as (FI1 & _ & _ & _). cbn [zc_strm zi_zcallPA] in FI1.   (* [       ] the leave arm's full FI *)
      destruct w' as [s' c' r']. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r] in *.
      destruct
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.final_leave_factsMA
        s' c' r' ti to aout (proj1 (proj2 HW')) HBK' FI1 EIN) as (F1' & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      rewrite F1', F2, F3, F4, F5, F6, F7. repeat split; try lia; try exact EIN; try (intros; reflexivity).
    + destruct HRET as [ERC _]. destruct (HRST ERC) as (R1 & R2 & R3 & R4 & R5).
      destruct HBK' as (_ & _ & _ & BC). rewrite R1, R2, R3, R4, R5.
      assert (ETO : ic_total_out (w_c w') = to).
      { destruct BC as [(A1 & _)|(A1 & _)]; [exact A1|]. rewrite A1, R5, Z.add_0_r. apply wrap64_id. ul. }
      rewrite ETO. rewrite ERC. unfold Z_NEED_DICT, Z_OK. repeat split; try lia; try exact EIN; try (intros E; discriminate E); try (rewrite Z.add_0_r; symmetry; apply wrap64_id; lia).
Qed.

Lemma topA_hasw_iff2 : forall spb Fr w', PATG (XA spb Fr) w' -> (w = None <-> is_window_blk (w_s w') = None).
Proof.
  intros spb Fr w' (_ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW) & _). unfold XA, ipX in Pwin, PHW. cbn [ixP ix_hasw Z_infl_defs.ix_hasw] in Pwin, PHW.
  pose proof topA_hasw_iff as [HI1 HI2]. split.
  - intros E. rewrite E in HI1. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)).
    rewrite E in Pwin. discriminate Pwin.
  - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
Qed.

(* [N4]/[N6] the stream after a call that does not ask, at any LINV case (the kit's top_succ_noaskL, at w) *)
Lemma topA_succ_noask : forall spb Fr stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ix_ok (XA spb Fr) -> LINV (XA spb Fr) w' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl stop w' =
    false ->
  PATIq (w_s (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl
    stop w')) /\ (w = None <-> is_window_blk (w_s
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w')) =
    None)
  /\ (hasw = true -> is_wbits (w_s
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w')) =
    is_wbits s_a).
Proof.
  intros spb Fr stop w' EL HW' XO HP' HASK. first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  destruct
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_succ_noaskL ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
              LCL LUC RNO (topA_LVL spb Fr XO) stop w' EL HW' HPp HASK) as (A1 & A2 & A3).
  assert (EWW : w = None <-> wP = None) by (unfold wP; destruct w; split; intros E; first [discriminate E| reflexivity]).
  split; [apply PATIq_intro; [exact A1| apply bkB_fin; exact (LINV_bk _ _ HP')]|]. split; [rewrite EWW; exact A2|].   (* [pc-inflate B port] bk_ok *)
  intros HH. assert (NE' : wP <> None) by (unfold wP; destruct w; [discriminate| discriminate HH]).
  rewrite (A3 NE'). exact (proj2 (topA_wb HH)).
Qed.

(* [N4] the post chunks at the post stream's window size equal the pre ones when the call grants no window *)
Lemma topA_post_chunks : forall spb Fr stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ix_ok (XA spb Fr) -> LINV (XA spb Fr) w' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl stop w' =
    false ->
  i_chunksN w As (i_wszPA fl inp x aout) = i_chunksN w As WS.
Proof.
  intros spb Fr stop w' EL HW' XO HP' HASK.
  assert (EQ : hasw = true -> i_wszPA fl inp x aout = WS).
  { intros HH. first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
    pose proof
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_noask ra
      (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
                  LCL LUC RNO HIREL (topA_LVL spb Fr XO) stop w' (wans_g (gwb []) true) EL HW' HPp HASK) as EM.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_step_eq
      aout fl s_a x inp (gwb []) true _ _ _ _ HIREL HATY topA_ZC eq_refl EM) as (s_c' & EZI & HIREL' & _).
    destruct (topA_succ_noask spb Fr stop w' EL HW' XO HP' HASK) as (_ & _ & EWB).
    unfold i_wszPA, i_wszA. rewrite EZI. cbn [fst iz_s]. rewrite (IREL_wbitsA _ _ HIREL').
    rewrite (EWB HH). reflexivity. }
  unfold i_chunksN. destruct w as [Aw|] eqn:EW; [| reflexivity].
  rewrite (EQ eq_refl). reflexivity.
Qed.

Definition segs_above_b (segs : list Segment) (bot : Z) : bool := forallb (fun seg => bot <=? Z.of_N (seg_base seg)) segs.

Variable R : zrepsA.
Hypothesis ER : Zlib_iface.zr_iA R =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA.

Definition FINPOST (Σ' : rts RT) (wn : option Z) (ms : machine_state) : Prop :=
  let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp x aout true in
  exists (m' : mem) (p1' p2' : list byte) (ni' : Z),
    ret_stF ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
    /\ rt_after RT Σ' usp lo m m'
    /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) usp ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As WS)) m m'
    /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN wn As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs.

Lemma topA_iw : forall spb Fr stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ix_ok (XA spb Fr) -> LINV (XA spb Fr) w' ->
  zi_wantsPA fl inp x aout =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl stop w'.
Proof.
  intros spb Fr stop w' EL HW' XO HP'. first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_stepPA fl
    s_a x inp aout (gwb []) true HIREL HATY topA_ZC) as (_ & _ & _ & _ & EWW). cbv zeta in EWW.
  rewrite EWW.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl stop
    w') eqn:EA.
  - (* [N4]/[N6] an ask is at PATG *)
    destruct
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_asked_PATG ra
      (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl stop
      w' HW' HPp EA) as (-> & HPG).
    rewrite
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_ask ra
      (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
      LCL LUC RNO HIREL w' _ EL HW' HPG EA). cbn [snd andb].
    reflexivity.
  - rewrite
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_noask ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl LCL
    LUC RNO HIREL (topA_LVL spb Fr XO) stop w' _ EL HW' HPp EA). reflexivity.
Qed.

(* pc-inflate            (route W, F): the window the call grants has the 32 KB size at the narrow (wbits 15) rep *)
(* [N4] the window the call grants has the size 1 << wbits of the leave's state, which is the post stream's i_wszA *)
Lemma topA_wsz : forall spb Fr w', inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG (XA spb Fr) w' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave w' =
    true ->
  i_wszPA fl inp x aout = iwsz (w_s (lv_w w')).
Proof.
  intros spb Fr w' EL HW' HP' HASK. first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  unfold i_wszPA, i_wszA.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_ask ra (wz
    usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl LCL LUC
    RNO HIREL w' (wans_g (gwb []) true) EL HW' HPp HASK) as EM.
  cbn [wans_g] in EM.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_step_eq
    aout fl s_a x inp (gwb []) true _ _ _ _ HIREL HATY topA_ZC eq_refl EM) as (s_c' & EZI & HIREL' & _).
  rewrite EZI. cbn [fst iz_s]. rewrite (IREL_wbitsA _ _ HIREL').
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts
    ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
    LCL LUC _ HW' HPp) as (WF1 & _ & _ & RO & ROP & RP & _).
  pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _ & _) & _). cbn [w_r w_s] in POB.
  destruct (Zr_inflate_top_rgM.s_blk_facts (w_s (lv_w w')) 6%N [] (ic_outbuf (w_c w')) (ir_put (w_r w'))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o w') WF1
    ltac:(clear - RO RNO RTI; lia)
              ltac:(intros jj Hj; apply POB; clear - Hj ROP RO RNO RTI; unfold
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in
                *; lia)) as (F1 & F2 & _).
  cbv zeta in F2. rewrite F2. reflexivity.
Qed.

Lemma topA_noask_fin : forall spb Fr stop w' K Σ4 ms,
  inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ATY (w_s w') -> LINV (XA spb Fr) w' ->
  (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl stop w' =
    false -> ix_ok (XA spb Fr) ->
  (forall a, K a -> CP (XA spb Fr) a) -> (forall a, CP (XA spb Fr) a -> (hasw = true -> ~ (Awl <= a < Awl + WS)) -> K a) ->
  rt_live RT Σ4 = rt_live RT Σ ->
  IFINA RT (XA spb Fr) L K
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl stop w')
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w') Σ4
    ms ->
  FINPOST Σ4 w ms.
Proof.
  intros spb Fr stop w' K Σ4 ms EL HW' HT' HP' HRST HASK XO KCP CPK LV4 (m' & RS & HMF & ART4).
  first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_noask ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl LCL
    LUC RNO HIREL (topA_LVL spb Fr XO) stop w' (wans_g (gwb []) true) EL HW' HPp HASK) as EM.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_stepPA fl
    s_a x inp aout (gwb []) true HIREL HATY topA_ZC) as (s_c' & EZI & HIREL' & HATY' & EWW). cbv zeta in EZI, HIREL',
    HATY', EWW. rewrite EM in EZI, HIREL', HATY', EWW. cbn [fst snd] in EZI, HIREL', HATY', EWW.
  destruct (topA_cfacts spb Fr stop w' EL HW' XO HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). cbv zeta in *.
  destruct (topA_succ_noask spb Fr stop w' EL HW' XO HP' HASK) as (HPQ' & HIFF' & _).
  pose proof (LINV_leaveA (XA spb Fr) w' XO HW' HP') as LF. cbv zeta in LF.   (* [N6a] the leave facts at LINV *)
  destruct LF as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_rest0 ix_rest0] in Pout.
  assert (ECF : w_c
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w') =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w').
  { destruct stop; cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c];
    [|reflexivity]. destruct (lv_cond fl
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r w'));
    reflexivity. }
  assert (ERF : w_r
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop w') =
    w_r w').
  { destruct stop; cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w];
    [|reflexivity]. destruct (lv_cond fl
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r w'));
    reflexivity. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w fl stop
    w') as [s_f c_f r_f] eqn:EFW. cbn [w_s w_c w_r] in *. subst c_f r_f.
  destruct HMF as (STK' & IR' & ZSH' & IN' & OUT' & MI' & AGK & WM').
  cbn [XA ipX ix_sp ix_lo ix_L ix_rest0 ix_m0 ix_live ix_cfr il_S il_NO w_c w_r w_s ix_ra ix_gp ix_tp ix_s0 ix_s1 ix_s2 ix_s3 ix_s4 ix_s5 ix_s6 ix_s7 ix_s8 ix_s9 ix_s10 ix_s11] in *.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct ENV as (HA & _).
  destruct topA_room as (RLO & RWR & RAs & RAw & RSq & _). destruct INC as (INpc & PC1 & PC2). unfold zlength in LCL, LUC.
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  assert (UARR : u8arr asegs m Q (to_bytes old)) by (split; [exact UBYT| apply (wr_at_sub m Q aout); [exact RWR| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  pose proof UARR as UM.
  pose proof (fs_size_nonneg sk) as FSN.

  assert (ELOB : ir_put (w_r w') <= arr_len (ic_outbuf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w'))).
  { rewrite C8. rewrite Pout. clear - LR C4 C5 RNO RTI. lia. }
  pose proof (room_joinRA m' Q old aout
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')
    (ir_put (w_r w')) ltac:(clear - C4 C5 RNO RTI; lia) LUC ELOB ltac:(unfold iout in OUT'; cbn [il_NO] in OUT'; exact
    OUT')) as UJ.

  destruct (izs_to_pubA m' _ _ (proj1 IR')) as ((q1 & q2 & PUB') & ZQ'). cbn [il_S il_NI il_NO] in PUB'.

  (* [N4] the post window link, for the post chunks at the post stream's size *)
  assert (HWC : match w with Some Aw0 => is_window_blk s_f <> None /\ Aw0 = Awl | None => is_window_blk s_f = None end).
  { destruct w as [Aw0|] eqn:EW.
    - destruct HW as [_ EAw]. split; [intros E; pose proof (proj2 HIFF' E) as E'; discriminate E'| exact EAw].
    - exact (proj1 HIFF' eq_refl). }
  assert (ESL : ZIface.zlength (arr_slice (ic_outbuf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')) 0
    (ic_next_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
    stop w'))) = ic_next_out
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')) by
    (apply zlength_slice; lia).
  unfold FINPOST, Input.receive, Spatial.holds, Private.shadow. unfold the_zapi. cbn [i_total_in i_total_out zinst z_isize z_wsize].
  rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
  change (Prelim.zlength (arr_slice (ic_outbuf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')) 0
    (ic_next_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
    stop w'))))
    with (ZIface.zlength (arr_slice (ic_outbuf
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')) 0
      (ic_next_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
      stop w')))).
  rewrite ESL. rewrite arr_len_of_list in LI. rewrite LI.
  exists m', q1, q2, (P + ic_next_in
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c stop w')).
  split.
  {
    replace (wint (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc
      fl stop w')) with (wz
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl stop
      w')) by (unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity).
    rewrite <- (Z_to_bv_bv_unsigned sp). exact RS. }
  split. { split; [exact ART4| split; [exact MI'| split; [exact WM'|]]]. rewrite Z_to_bv_bv_unsigned in STK'. exact STK'. }
  split.
  {
    intros a Ha Ho. cbn [app map fst snd outside] in Ho.
    apply AGK. apply CPK.
      + split; [cbn [XA ipX ix_live ix_cfr ix_sp]; rewrite Z_to_bv_bv_unsigned; exact Ha|]. unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite ?LR.
        unfold ZS_SIZEOF in Ho. destruct Ho as (H1 & H2 & H3).
        assert (HAs : ~ As <= bv_unsigned a < As + ZI_SIZE).
        { clear - H3 RNO RTI. unfold i_chunksN in H3. destruct w; cbn [app map fst snd outside] in H3; tauto. }
        clear - H1 H2 HAs RNO RTI. repeat split; lia.
      + intros HH. destruct Ho as (_ & _ & H3). destruct w as [Aw0|]; [| discriminate HH]. destruct HW as [_ ->].
        cbn [i_chunksN app map fst snd outside] in H3. exact (proj1 H3). }
  split. { rewrite C1, C3 in PUB'. first [exact PUB' | rewrite <- C5; exact PUB' | rewrite C5; exact PUB' | rewrite <- C5 in PUB'; exact PUB']. }
  split. { first [unfold ZIface.zlength in *; lia | lia]. }
  split. { rewrite ER. change S with (il_S L).
           apply (zr_iA_post m' L s_f); [split; [exact ZQ'| exact (proj2 IR')]| exact HIREL'| exact HATY'| exact HPQ'| reflexivity| exact HWC]. }
  rewrite C5. exact (proj1 UJ).
Qed.

Lemma topA_ask_fin : forall spb Fr w' Aw junk Σ4 ms (s_f : inflate_state) (c_f : icall),
  inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> ATY (w_s w') -> PATG (XA spb Fr) w' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave w' =
    true -> ix_ok (XA spb Fr) -> Z.of_nat (length junk) = iwsz (w_s (lv_w w')) ->
  rt_live RT Σ4 = (Aw, iwsz (w_s (lv_w w'))) :: rt_live RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_frames RT Σ4 = rt_frames RT Σ ->

  s_f = updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (@Some ZProg.blk 6%N)) (iarr_u8_of (gwb junk) 0 (iwsz (w_s (lv_w w')))))
                  (ic_outbuf (w_c w')) (ir_put (w_r w'))
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o
                    w') ->
  c_f = w_c (lv_w w') ->
  IFINA RT (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw (iwsz (w_s (lv_w w'))))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl SLeave w')
    (mkW s_f c_f (w_r w')) Σ4 ms ->
  FINPOST Σ4 (Some Aw) ms.
Proof.
  intros spb Fr w' Aw junk Σ4 ms s_f c_f EL HW' HT' HP' HASK XO LJ LV4 ESP4 EFR4 ESF ECF HIF.
  first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.

  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_ask ra (wz
    usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl LCL LUC
    RNO HIREL w' (Some (6%N, gwb junk)) EL HW' HPp HASK) as EM.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_step_eq
    aout fl s_a x inp (gwb junk) true _ _ _ _ HIREL HATY topA_ZC eq_refl EM) as (s_c' & EZI & HIREL' & HATY'). clear EM.
  destruct (topA_cfacts spb Fr SLeave w' EL HW' XO (or_introl HP') I) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  assert (EFC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_c
    SLeave w' = w_c (lv_w w')) by reflexivity. rewrite EFC in C1, C2, C3, C4, C5, C6, C7, C8. clear EFC.
  pose proof (lvw_more w') as (Ews & _ & Ewb & Emd & _ & _ & _ & _ & _ & Eno & Eob & Ein).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts
    ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
    LCL LUC _ HW' HPp) as (WF1 & _ & _ & RO & ROP & RP & _).
  pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _ & _) & _). cbn [w_r] in POB.
  destruct (Zr_inflate_top_rgM.s_blk_facts (w_s (lv_w w')) 6%N junk (ic_outbuf (w_c w')) (ir_put (w_r w'))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o w') WF1
    ltac:(clear - RO RNO RTI; lia)
              ltac:(intros jj Hj; apply POB; clear - Hj ROP RO RNO RTI; unfold
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in
                *; lia)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (Zr_inflate_top_rgM.lvw_fields w') as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  (* [N6] a gzip stream's check stays a crc32 value across the leave (W5N top_succ_noask's HCK0) *)
  assert (HCK0 : Zg_infl_defs.GZF (is_flags (w_s w')) -> 0 <= is_check (w_s (lv_w w')) < 2^32).
  { intros GZ. pose proof HP' as HP1. destruct HP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB1 & _ & POL1 & _) & _).
    clear - GZ HP' POB1 POL1 RP RNO RTI. destruct w' as [s' c' r']. cbn [w_s w_c w_r] in *.
    apply Zr_inflate_top_rgM.lvw_check_gz; [exact GZ| exact (Zr_inflate_top_rgM.PATG_gz_check _ s' c' r' (PATG_P _ _ HP') GZ)| exact POL1| lia| exact POB1]. }
  lazymatch type of HATY' with ATY ?sf =>
    assert (HPQ' : PATIq sf)
      by (apply PATIq_intro; [apply
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.PATIq_of_PATG_w
        _ w' sf HPp
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.wbX_range inp x
        s_a aout));
          [rewrite F1; exact G1| rewrite F2; exact G2| rewrite F3; exact G3| rewrite F4; exact G4| left; rewrite F5; exact G5
          | rewrite F6; exact G6| rewrite F7; exact G7| exact F8
          | intros GZ; rewrite (proj1 (Zr_inflate_top_rgM.updw_core_cb _ _ _ _)); cbn [is_check iset_window iset_window_blk]; exact (HCK0 GZ)]
          | apply (bkB_of (w_s w')); [| exact (LINV_bk _ _ (or_introl HP'))];   (* [pc-inflate B port] bk_ok *)
            split; [rewrite (proj1 (bkB_updw _ _ _ _))| rewrite (proj2 (bkB_updw _ _ _ _))];
            cbn [is_back is_mode iset_window iset_window_blk]; [exact (proj1 (bkB_lvw w'))| exact (proj2 (bkB_lvw w'))]]) end.

  rewrite <- ESF in HIREL', HATY', HPQ', F1, F2, F3, F4, F5, F6, F7, F8, F9.
  rewrite <- ECF in EZI, HIREL', C1, C2, C3, C4, C5, C6, C7, C8, Eno. clear ESF ECF Eob Ein.
  destruct HIF as (m' & RS & HMF & ART4).
  destruct HMF as (STK' & IR' & ZSH' & IN' & OUT' & MI' & AGK & WM'). destruct IR' as [IZS IST']. cbn [w_s w_c w_r] in IZS, IST', OUT'.
  cbn [XA ipX ix_sp ix_lo ix_L ix_rest0 ix_m0 ix_live ix_cfr il_S il_NO ix_ra ix_gp ix_tp ix_s0 ix_s1 ix_s2 ix_s3 ix_s4 ix_s5 ix_s6 ix_s7 ix_s8 ix_s9 ix_s10 ix_s11]
    in RS, STK', IZS, IST', ZSH', IN', OUT', AGK, WM'.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in RO, ROP.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct ENV as (HA & _).
  destruct topA_room as (RLO & RWR & RAs & RAw & RSq & _). destruct INC as (INpc & PC1 & PC2). unfold zlength in LCL, LUC.
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  assert (UARR : u8arr asegs m Q (to_bytes old)).
  { split; [exact UBYT|]. clear - RWR LUC RNO RTI. apply (wr_at_sub m Q aout); [exact RWR| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]. }
  pose proof UARR as UM.
  pose proof (fs_size_nonneg sk) as FSN.

  pose proof (af_live_range RT AF Σ4 m' Aw (iwsz (w_s (lv_w w'))) ART4 ltac:(rewrite LV4; left; reflexivity)) as (AW0 & AWLO & _).
  assert (NCL : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> ~ (Aw <= a < Aw + iwsz (w_s (lv_w w')))).
  { intros a Ha. destruct ENV as (_ & _ & _ & LO1 & LO2 & _).
    pose proof (af_live_range RT AF Σ4 m' Aw (iwsz (w_s (lv_w w'))) ART4 ltac:(rewrite LV4; left; reflexivity)) as (_ & AW1 & AW2). rewrite ESP4 in AW1.
    destruct Ha as [H|[H|[(p & n & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    - clear - H AW1 LO1 LO2 RNO RTI. unfold ZA_STACK in LO2. lia.
    - pose proof (client_static_range a H) as CR. clear - CR AW2 RNO RTI. unfold SEGTOP_A in *. lia.
    - pose proof (af_live_disj RT AF Σ4 m' Aw (iwsz (w_s (lv_w w'))) p n [] (rt_live RT Σ) ART4 ltac:(rewrite LV4; reflexivity) Hin) as D. clear - D H RNO RTI. lia.
    - rewrite <- EFR4 in Hin. pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ4 m' f k ART4 Hin))) Aw (iwsz (w_s (lv_w w'))) ltac:(rewrite LV4; left; reflexivity)) as D.
      clear - D H RNO RTI. lia.
    - rewrite <- EFR4 in Hin. pose proof (proj1 (af_fshadow_apart RT AF Σ4 m' f k ART4 Hin) Aw (iwsz (w_s (lv_w w'))) ltac:(rewrite LV4; left; reflexivity)) as D.
      clear - D H RNO RTI. lia. }

  assert (ELOB : ir_put (w_r w') <= arr_len (ic_outbuf c_f)).
  { rewrite C8. pose proof HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_rest0 ix_rest0] in Pout. rewrite Pout. clear - LR RP RNO RTI; lia. }
  pose proof (room_joinRA m' Q old aout c_f (ir_put (w_r w')) ltac:(clear - RP RNO RTI; lia) LUC ELOB
                ltac:(unfold iout in OUT'; cbn [il_NO] in OUT'; exact OUT')) as UJ.

  destruct (izs_to_pubA m' _ _ IZS) as ((q1 & q2 & PUB') & ZQ'). cbn [il_S il_NI il_NO] in PUB'.

  assert (ESL : ZIface.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f)) = ic_next_out c_f) by (apply zlength_slice; clear - C4 RNO RTI; lia).
  unfold FINPOST, Input.receive, Spatial.holds, Private.shadow. unfold the_zapi. cbn [i_total_in i_total_out zinst z_isize z_wsize].
  rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
  change (Prelim.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f))) with (ZIface.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f))).
  rewrite ESL. rewrite arr_len_of_list in LI. rewrite LI.
  exists m', q1, q2, (P + ic_next_in c_f).
  split.
  {
    replace (wint (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc
      fl SLeave w')) with (wz
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl SLeave
      w')) by (unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by (clear; lia); reflexivity).
    rewrite <- (Z_to_bv_bv_unsigned sp). exact RS. }
  split. { split; [exact ART4| split; [exact MI'| split; [exact WM'|]]]. rewrite Z_to_bv_bv_unsigned in STK'. exact STK'. }
  split.
  {
    intros a Ha Ho. cbn [app map fst snd outside] in Ho.
    apply AGK. split.
      + split; [cbn [XA ipX ix_live ix_cfr ix_sp]; rewrite Z_to_bv_bv_unsigned; exact Ha|]. unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite ?LR.
        unfold ZS_SIZEOF in Ho. destruct Ho as (H1 & H2 & H3).
        assert (HAs : ~ As <= bv_unsigned a < As + ZI_SIZE).
        { clear - H3 RNO RTI. unfold i_chunksN in H3. destruct w; cbn [app map fst snd outside] in H3; tauto. }
        clear - H1 H2 HAs RNO RTI. repeat split; lia.
      + apply NCL. exact Ha. }
  split. { rewrite C1, C3 in PUB'. first [exact PUB' | rewrite <- C5; exact PUB' | rewrite C5; exact PUB' | rewrite <- C5 in PUB'; exact PUB']. }
  split. { first [unfold ZIface.zlength in *; lia | lia]. }
  split. { rewrite ER. change S with (il_S (il_setw L Aw)).
           apply (zr_iA_post m' (il_setw L Aw) s_f); [split; [exact ZQ'| exact IST']| exact HIREL'| exact HATY'| exact HPQ'| reflexivity
                                                     | split; [rewrite F9; discriminate| reflexivity]]. }
  rewrite C5. exact (proj1 UJ).
Qed.

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.

(* [N4]/[N6] the window link at the loop's exit, at any LINV case *)
Lemma topA_hasw_iffL : forall spb Fr w', LINV (XA spb Fr) w' -> (w = None <-> is_window_blk (w_s w') = None).
Proof.
  intros spb Fr w' HP. first [pose proof (LINV_P _ _ HP) as HPp| pose proof (PATG_P _ _ HP) as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  assert (EWW : w = None <-> wP = None) by (unfold wP; destruct w; split; intros E; first [discriminate E| reflexivity]).
  rewrite EWW. destruct HPp as [H|[H|H]].
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_hasw_iff
    ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w'
    H).
  - pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_w0 ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w' H) as
    E.
    destruct H as (_ & _ & _ & _ & _ & P6 & _). split; intros _; [exact P6| exact E].
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_hasw_iff_z
    ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w'
    H).
Qed.
Lemma topA_hasw3 : forall spb Fr w', LINV (XA spb Fr) w' -> is_window_blk (w_s w') <> None -> hasw = true.
Proof. intros spb Fr w' HP NE. destruct (topA_hasw_iffL spb Fr w' HP) as [A B]. destruct w; [reflexivity| exfalso; exact (NE (A eq_refl))]. Qed.
Lemma topA_hasw4 : forall spb Fr w', LINV (XA spb Fr) w' -> is_window_blk (w_s w') = None -> w = None.
Proof. intros spb Fr w' HP E. exact (proj2 (topA_hasw_iffL spb Fr w' HP) E). Qed.

(* [N4] when the leave runs updatewindow, the post stream's window size is the leave state's 1 << wbits *)
Lemma topA_wszL : forall spb Fr w', inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> ix_ok (XA spb Fr) -> LINV (XA spb Fr) w' ->
  lv_cond fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r w') =
    true ->
  i_wszPA fl inp x aout = iwsz (w_s (lv_w w')).
Proof.
  intros spb Fr w' EL HW' XO HP' EC. first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl
    SLeave w') eqn:HASK.
  - destruct
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_asked_PATG ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl SLeave
    w' HW' HPp HASK) as (_ & HPG).
    rewrite <- (topXP_eq spb Fr) in HPG. first [apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ HP')) in HPG| apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ (or_introl HP'))) in HPG].
    exact (topA_wsz spb Fr w' EL HW' HPG HASK).
  - pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_model_noask ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
                  LCL LUC RNO HIREL (topA_LVL spb Fr XO) SLeave w' (wans_g (gwb []) true) EL HW' HPp HASK) as EM.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.zi_step_eq
      aout fl s_a x inp (gwb []) true _ _ _ _ HIREL HATY topA_ZC eq_refl EM) as (s_c' & EZI & HIREL' & _).
    unfold i_wszPA, i_wszA. rewrite EZI. cbn [fst iz_s]. rewrite (IREL_wbitsA _ _ HIREL').
    cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w]. rewrite
      EC. cbn [w_s]. rewrite is_wbits_updw_core. reflexivity.
Qed.

Lemma topA_stmt : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun c => exists (Σ' : rts RT) (w' : option Z), ASTA RT Σ' PMc (FINPOST Σ' w') c
       /\ (if i_wantsPA_fl fl inp x aout w then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszPA fl inp x aout) ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp x aout w then mcost (i_wszPA fl inp x aout) else 0)
          <= rt_credit RT Σ').
Proof.
  intros. intros T cf Hcf Hk.
  apply (topA_loop t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf). intros cf1 (Σ2 & spb & Fr & Hc1 & XO & HS & FR2 & LV2 & SP2 & VS2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf1 Hc1) as (ms1 & HLP & Hc1'). clear Hc1.
  destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
  pose proof HLP as (HST & HW' & HA' & HP'). cbn [fst snd] in HST, HW', HA', HP'. clear HLP.
  assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
  { destruct stop as [|rc]; [exact I|].
    destruct HST as (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x24 & x26 & x28 & x29 & x30 & x31 & F' & fc' & m' & _ & _ & _ & H). exact H. }
  destruct (topA_cfacts spb Fr stop w' EL HW' XO HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  pose proof (topA_iw spb Fr stop w' EL HW' XO HP') as EIW.
  pose proof HS as (LVx & FRSx & SP0x).
  destruct topA_lens as (LI & LR). destruct topA_live as (INs & INb & LVw & _).
  first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_gen ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
                LCL LUC (topA_LVL spb Fr XO) _ HW' HPp)
    as (RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB). unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in RO, ROP.
  pose proof (LINV_leaveA (XA spb Fr) w' XO HW' HP') as LF. cbv zeta in LF.   (* [N6a] the leave facts at LINV *)
  destruct LF as (_ & LWB & _ & _ & _ & _ & Pin & _).
  pose proof (lvw_more w') as (_ & _ & _ & _ & _ & _ & _ & _ & Er & _).
  assert (EIL : iwsz (w_s (lv_w w')) = iwsz (w_s w')) by (unfold iwsz; rewrite
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w');
    reflexivity).
  (* [N4] with a window the leave state's window size is the stream's WS *)
  assert (EIW' : is_window_blk (w_s w') <> None -> iwsz (w_s w') = WS).
  { intros NE. unfold iwsz. rewrite (LWB NE). cbn [XA ipX ix_wb]. rewrite (proj2 (topA_wb (topA_hasw3 spb Fr w' HP' NE))). reflexivity. }
  assert (RIN : 0 <= ir_in (w_r w') < 2^31).
  { rewrite C9, Pin. cbn [XA ipX ixP Z_infl_defs.ix_input]. rewrite LI. clear - RTI RNO; lia. }
  assert (PRw : 0 <= ir_put (w_r w') <= Z.of_nat (length (ix_rest0 (XA spb Fr)))).
  { cbn [XA ipX ix_rest0]. rewrite LR. exact RP. }
  assert (LVI2 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact He).
  assert (CHw : forall e, In e (ichunks L (w_s w')) -> In e (rt_live RT Σ)).
  { intros e He. rewrite ichunks_unfold in He. cbn [il_Aw il_As] in He. destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
    - pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh. rewrite (EIW' ltac:(first [discriminate| rewrite EB; discriminate])) in He.
      destruct He as [<-|[<-|[]]]; [destruct (LVw Hh) as (wl1 & wl2 & EW1 & _); rewrite EW1; apply in_or_app; right; left; reflexivity| exact INs].
    - destruct He as [<-|[]]. exact INs. }
  destruct stop as [|rc].
  -
    pose proof (leaveA_front RT AF ADLER32 (XA spb Fr) w' Σ2 ms1 HST XO HS HW' HA' HP' C9 ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia)) as W.
    walk_cps W cf1 Hc1' Σ2. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (x11 & x12 & H2) & Hc2'). clear Hc2.
    change (ix_flush (XA spb Fr)) with fl in H2.
    rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_cond_v
      fl (w_s w') (w_c w') (w_r w') ltac:(clear - RO RNO RTI; lia)) in H2.
    change (s_rest (w_s w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w') in H2.
      change (c_rest (w_c w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') in H2.
    destruct (lv_cond fl
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r
      w')) eqn:EC.
    +
      assert (LVM2 : Z.of_nat (length (rt_live RT Σ2)) + 1 <= LIVE_MAX) by (rewrite LV2; exact LVM).
      pose proof (topA_wszL spb Fr w' EL HW' XO HP' EC) as EWSZ.
      assert (CRED2 : mcost (iwsz (w_s (lv_w w'))) <= rt_credit RT Σ2) by (rewrite EWSZ in CRED; clear - CR2 CRED RNO RTI; lia).
      assert (UCH' : updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 (wz usp)) by (rewrite Z_to_bv_bv_unsigned; exact UCH).
      assert (Pwin' : is_window_blk (w_s (lv_w w')) <> None -> ix_hasw (XA spb Fr) = true).
      { intros NE. rewrite EWB in NE. exact (topA_hasw3 spb Fr w' HP' NE). }
      assert (PHW' : ix_hasw (XA spb Fr) = true -> is_window_blk (w_s (lv_w w')) <> None).
      { cbn [XA ipX ix_hasw]. intros Hh E. rewrite EWB in E. pose proof (topA_hasw4 spb Fr w' HP' E) as Ew. rewrite Ew in Hh. discriminate Hh. }
      (* [N4] the window facts of the leave state: PATG or PATGz (PATG0 never runs updatewindow) *)
      assert (WF1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_leave2.WFACTS (w_s (lv_w
        w'))).
      { destruct HPp as [H|[H|H]].
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout
          fl LCL LUC _ HW' H)).
        - exfalso. rewrite
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_lvcond0 ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w'
          H) in EC.
          discriminate EC.
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_z
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain
          aout fl LCL LUC _ HW' H)). }
      pose proof WF1 as (Hwb & Hws & Hwn & Hwh & _).
      assert (PWB : is_window_blk (w_s (lv_w w')) <> None -> is_wbits (w_s (lv_w w')) = ix_wb (XA spb Fr)).
      { intros NE. rewrite EWB in NE. rewrite
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w').
        exact (LWB NE). }
      assert (RO' : 0 <= ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) < 2^31) by (rewrite Er; clear - RO RNO RTI; lia).
      assert (ROP' : ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) <= ir_put (w_r (lv_w w'))) by (rewrite Er; exact ROP).
      assert (ENO' : ic_next_out (w_c (lv_w w')) = ir_put (w_r (lv_w w'))) by (rewrite Er; exact ENO).
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RR1 : Z.of_nat (length (ix_rest0 (XA spb Fr))) < 2^31) by (cbn [XA ipX ix_rest0]; rewrite LR; clear - RNO RTI; lia).
      pose proof (leaveA_call_cps RT AF PMc FDO MST UPDW (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 XO HS eq_refl UCH' LVM2 CRED2
                    Pwin' PHW' Hwb PWB Hws Hwn Hwh RO' ROP' ENO' PR2 RR1 H2) as WC.
      apply (WC T cf2 Hc2'). clear WC. intros cf3 (Σ3 & Aw & sw & ow & Hc3 & HM & LV3 & FR3 & SP3 & VS3 & CR3).
      destruct (ASTA_unpack RT Σ3 _ _ cf3 Hc3) as (ms3 & H3 & Hc3'). clear Hc3.
      rewrite EWB in HM, CR3.
      assert (FRS3 : rt_frames RT Σ3 = ix_frames (XA spb Fr)) by (rewrite FR3; exact FRSx).
      assert (SP03 : rt_sp0 RT Σ3 = ix_sp0 (XA spb Fr)) by (rewrite SP3; exact SP0x).
      assert (LVI3 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (LVI2 e He)).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
      destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
      *
        destruct HM as (EAw & Esw & Eow). subst Aw sw ow. cbn [app] in LV3.
        pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh.
        assert (HASK :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = false) by (unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
          no_window; rewrite EC, EWB; reflexivity).
        assert (EWS2 : iwsz (w_s (lv_w w')) = WS) by (rewrite EIL; exact (EIW' ltac:(first [discriminate| rewrite EB; discriminate]))).
        assert (CHL : forall e, In e (ichunks (il_setw L Awl) (w_s (mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, EWB, iwsz_updw_core, EWS2 in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2. destruct He as [<-|[<-|[]]]; [destruct (LVw Hh) as (wl1 & wl2 & EW1 & _); rewrite EW1; apply in_or_app; right; left; reflexivity| exact INs]. }
        pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (il_setw L Awl) (CPW (XA spb Fr) Awl (iwsz (w_s (lv_w w')))) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & Hc4 & FR4 & LV4 & SP4 & VS4 & CR4).
        apply Hk. exists Σ4, w. unfold i_wantsPA_fl; rewrite EIW, HASK. cbn [andb].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_noask_fin spb Fr SLeave w' (CPW (XA spb Fr) Awl (iwsz (w_s (lv_w w')))) Σ4 ms EL HW' HA' HP' I HASK XO (fun a H => proj1 H)
                   ltac:(intros a Ha Hr; split; [exact Ha| rewrite EWS2; exact (Hr Hh)])
                   ltac:(rewrite LV4, LV3, LV2; reflexivity)).
          cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w].
            rewrite EC. unfold
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o.
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity. rewrite EOB in H4. exact H4. }
        split; [reflexivity|]. split; [rewrite LV4, LV3, LV2, (topA_post_chunks spb Fr SLeave w' EL HW' XO HP' HASK); exact LVE|].
        split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|]. split; [rewrite VS4, VS3; exact VS2|].
        clear - CR2 CR3 CR4 RNO RTI. lia.
      *
        destruct HM as ((junk & LJ & Esw) & Eow). subst sw ow.
        pose proof (topA_hasw4 spb Fr w' HP' EB) as Ew.
        assert (HASK :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = true) by (unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
          no_window; rewrite EC, EWB; reflexivity).
        (* [N4]/[N6] an ask is at PATG *)
        destruct
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_asked_PATG
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl
          SLeave w' HW' HPp HASK) as (_ & HPG).
        rewrite <- (topXP_eq spb Fr) in HPG. first [apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ HP')) in HPG| apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ (or_introl HP'))) in HPG].
        assert (CHL : forall e, In e (ichunks (il_setw L Aw) (w_s (mkW (updw_core (Z_updwin.s_fresh (w_s (lv_w w')) 6%N junk) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, is_window_blk_fresh, iwsz_updw_core, iwsz_fresh in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2. cbn [app]. destruct He as [<-|[<-|[]]]; [left; reflexivity| right; exact INs]. }
        pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw (iwsz (w_s (lv_w w')))) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & Hc4 & FR4 & LV4 & SP4 & VS4 & CR4).
        apply Hk. exists Σ4, (Some Aw). unfold i_wantsPA_fl; rewrite EIW, HASK, Ew. cbn [andb].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_ask_fin spb Fr w' Aw junk Σ4 ms _ _ EL HW' HA' HPG HASK XO LJ ltac:(rewrite LV4, LV3, LV2; reflexivity) ltac:(rewrite SP4, SP3; exact SP2) FR4 eq_refl eq_refl).
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity.
          replace (ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r
            w'))) (w_r w')) with
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl
            SLeave w') in H4 by reflexivity.
          assert (ELVO : ir_out (w_r w') - ir_left (w_r w') =
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o w') by
            reflexivity.
          rewrite (s_fresh_unfold (w_s (lv_w w')) 6%N junk), EOB, ELVO in H4. exact H4. }
        split; [exists Aw; reflexivity|]. split; [rewrite LV4, LV3, LV2, EWSZ, LVE, Ew; reflexivity|]. split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|]. split; [rewrite VS4, VS3; exact VS2|].
        rewrite EWSZ. clear - CR2 CR3 CR4 RNO RTI. lia.
    +
      assert (HASK :
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
        w' = false) by (unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked; rewrite
        EC; reflexivity).
      pose proof (ILTA_of_ILVA RT (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 H2) as H3.
      assert (CHL : forall e, In e (ichunks (ix_L (XA spb Fr)) (w_s (lv_w w'))) -> In e (rt_live RT Σ2)).
      { intros e He. rewrite ichunks_unfold in He. rewrite EWB, EIL in He. rewrite LV2. apply CHw. rewrite ichunks_unfold. exact He. }
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
      pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (ix_L (XA spb Fr)) (CP (XA spb Fr)) (lv_w w') Σ2 ms2 XO FRSx SP0x (fun a H => H) LVI2 CHL eq_refl PR2
                    ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia) RI RH' ROu RL' RR H3) as WT.
      apply (WT T cf2 Hc2'). clear WT. intros cf3 (Σ3 & Hc3 & FR3 & LV3 & SP3 & VS3 & CR3).
      apply Hk. exists Σ3, w. unfold i_wantsPA_fl; rewrite EIW, HASK. cbn [andb].
      split.
      { eapply ASTA_conseq; [exact Hc3|]. intros ms H4.
        apply (topA_noask_fin spb Fr SLeave w' (CP (XA spb Fr)) Σ3 ms EL HW' HA' HP' I HASK XO (fun a H => H) (fun a H _ => H) ltac:(rewrite LV3, LV2; reflexivity)).
        cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_w]. rewrite
          EC.
        change (ix_flush (XA spb Fr)) with fl in H4. rewrite Er in H4. exact H4. }
      split; [reflexivity|]. split; [rewrite LV3, LV2, (topA_post_chunks spb Fr SLeave w' EL HW' XO HP' HASK); exact LVE|].
      split; [exact FR3|]. split; [rewrite SP3; exact SP2|]. split; [rewrite VS3; exact VS2|].
      clear - CR2 CR3 RNO RTI. lia.
  -
    pose proof (IRETT_of_IRET RT (XA spb Fr) rc w' Σ2 ms1 HST) as H1.
    assert (CHL : forall e, In e (ichunks (ix_L (XA spb Fr)) (w_s w')) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact (CHw e He)).
    pose proof (epilogueA_cps RT AF PMc MST (XA spb Fr) (ix_L (XA spb Fr)) (CP (XA spb Fr)) rc w' Σ2 ms1 XO FRSx SP0x (fun a H => H) LVI2 CHL eq_refl PRw H1) as WE.
    apply (WE T cf1 Hc1'). clear WE. intros cf2 (Σ3 & Hc3 & FR3 & LV3 & SP3 & VS3 & CR3).
    apply Hk. exists Σ3, w. unfold i_wantsPA_fl; rewrite EIW. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked andb].
    split.
    { eapply ASTA_conseq; [exact Hc3|]. intros ms H4.
      exact (topA_noask_fin spb Fr (SRet rc) w' (CP (XA spb Fr)) Σ3 ms EL HW' HA' HP' HRST eq_refl XO (fun a H => H) (fun a H _ => H) ltac:(rewrite LV3, LV2; reflexivity) H4). }
    split; [reflexivity|]. split; [rewrite LV3, LV2, (topA_post_chunks spb Fr (SRet rc) w' EL HW' XO HP' eq_refl); exact LVE|].
    split; [exact FR3|]. split; [rewrite SP3; exact SP2|]. split; [rewrite VS3; exact VS2|].
    clear - CR2 CR3 RNO RTI. lia.
Qed.

Lemma topA_split : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  i_wantsPA_fl fl inp x aout w = true ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (zcall_atD_w RT PMc (i_wszPA fl inp x aout) (fun PMc' Aw c => let w' := Some Aw in exists (Σ' : rts RT), ASTA RT Σ' PMc' (FINPOST Σ' w') c
       /\ (if i_wantsPA_fl fl inp x aout w then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszPA fl inp x aout) ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp x aout w then mcost (i_wszPA fl inp x aout) else 0)
          <= rt_credit RT Σ')).
Proof using All.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HWANT. intros T cf Hcf Hk.
  apply (topA_loop t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf). intros cf1 (Σ2 & spb & Fr & Hc1 & XO & HS & FR2 & LV2 & SP2 & VS2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf1 Hc1) as (ms1 & HLP & Hc1'). clear Hc1.
  destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
  pose proof HLP as (HST & HW' & HA' & HP'). cbn [fst snd] in HST, HW', HA', HP'. clear HLP.
  assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
  { destruct stop as [|rc]; [exact I|].
    destruct HST as (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x24 & x26 & x28 & x29 & x30 & x31 & F' & fc' & m' & _ & _ & _ & H). exact H. }
  destruct (topA_cfacts spb Fr stop w' EL HW' XO HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  pose proof (topA_iw spb Fr stop w' EL HW' XO HP') as EIW.
  pose proof HS as (LVx & FRSx & SP0x).
  destruct topA_lens as (LI & LR). destruct topA_live as (INs & INb & LVw & _).
  first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_gen ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
                LCL LUC (topA_LVL spb Fr XO) _ HW' HPp)
    as (RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB). unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in RO, ROP.
  pose proof (LINV_leaveA (XA spb Fr) w' XO HW' HP') as LF. cbv zeta in LF.   (* [N6a] the leave facts at LINV *)
  destruct LF as (_ & LWB & _ & _ & _ & _ & Pin & _).
  pose proof (lvw_more w') as (_ & _ & _ & _ & _ & _ & _ & _ & Er & _).
  assert (EIL : iwsz (w_s (lv_w w')) = iwsz (w_s w')) by (unfold iwsz; rewrite
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w');
    reflexivity).
  (* [N4] with a window the leave state's window size is the stream's WS *)
  assert (EIW' : is_window_blk (w_s w') <> None -> iwsz (w_s w') = WS).
  { intros NE. unfold iwsz. rewrite (LWB NE). cbn [XA ipX ix_wb]. rewrite (proj2 (topA_wb (topA_hasw3 spb Fr w' HP' NE))). reflexivity. }
  assert (RIN : 0 <= ir_in (w_r w') < 2^31).
  { rewrite C9, Pin. cbn [XA ipX ixP Z_infl_defs.ix_input]. rewrite LI. clear - RTI RNO; lia. }
  assert (PRw : 0 <= ir_put (w_r w') <= Z.of_nat (length (ix_rest0 (XA spb Fr)))).
  { cbn [XA ipX ix_rest0]. rewrite LR. exact RP. }
  assert (LVI2 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact He).
  assert (CHw : forall e, In e (ichunks L (w_s w')) -> In e (rt_live RT Σ)).
  { intros e He. rewrite ichunks_unfold in He. cbn [il_Aw il_As] in He. destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
    - pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh. rewrite (EIW' ltac:(first [discriminate| rewrite EB; discriminate])) in He.
      destruct He as [<-|[<-|[]]]; [destruct (LVw Hh) as (wl1 & wl2 & EW1 & _); rewrite EW1; apply in_or_app; right; left; reflexivity| exact INs].
    - destruct He as [<-|[]]. exact INs. }
  destruct stop as [|rc].
  -
    pose proof (leaveA_front RT AF ADLER32 (XA spb Fr) w' Σ2 ms1 HST XO HS HW' HA' HP' C9 ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia)) as W.
    walk_cps W cf1 Hc1' Σ2. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (x11 & x12 & H2) & Hc2'). clear Hc2.
    change (ix_flush (XA spb Fr)) with fl in H2.
    rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_cond_v
      fl (w_s w') (w_c w') (w_r w') ltac:(clear - RO RNO RTI; lia)) in H2.
    change (s_rest (w_s w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w') in H2.
      change (c_rest (w_c w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') in H2.
    destruct (lv_cond fl
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r
      w')) eqn:EC.
    +
      assert (LVM2 : Z.of_nat (length (rt_live RT Σ2)) + 1 <= LIVE_MAX) by (rewrite LV2; exact LVM).
      pose proof (topA_wszL spb Fr w' EL HW' XO HP' EC) as EWSZ.
      assert (CRED2 : mcost (iwsz (w_s (lv_w w'))) <= rt_credit RT Σ2) by (rewrite EWSZ in CRED; clear - CR2 CRED RNO RTI; lia).
      assert (UCH' : updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 (wz usp)) by (rewrite Z_to_bv_bv_unsigned; exact UCH).
      assert (Pwin' : is_window_blk (w_s (lv_w w')) <> None -> ix_hasw (XA spb Fr) = true).
      { intros NE. rewrite EWB in NE. exact (topA_hasw3 spb Fr w' HP' NE). }
      assert (PHW' : ix_hasw (XA spb Fr) = true -> is_window_blk (w_s (lv_w w')) <> None).
      { cbn [XA ipX ix_hasw]. intros Hh E. rewrite EWB in E. pose proof (topA_hasw4 spb Fr w' HP' E) as Ew. rewrite Ew in Hh. discriminate Hh. }
      (* [N4] the window facts of the leave state: PATG or PATGz (PATG0 never runs updatewindow) *)
      assert (WF1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_leave2.WFACTS (w_s (lv_w
        w'))).
      { destruct HPp as [H|[H|H]].
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout
          fl LCL LUC _ HW' H)).
        - exfalso. rewrite
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_lvcond0 ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w'
          H) in EC.
          discriminate EC.
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_z
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain
          aout fl LCL LUC _ HW' H)). }
      pose proof WF1 as (Hwb & Hws & Hwn & Hwh & _).
      assert (PWB : is_window_blk (w_s (lv_w w')) <> None -> is_wbits (w_s (lv_w w')) = ix_wb (XA spb Fr)).
      { intros NE. rewrite EWB in NE. rewrite
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w').
        exact (LWB NE). }
      assert (RO' : 0 <= ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) < 2^31) by (rewrite Er; clear - RO RNO RTI; lia).
      assert (ROP' : ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) <= ir_put (w_r (lv_w w'))) by (rewrite Er; exact ROP).
      assert (ENO' : ic_next_out (w_c (lv_w w')) = ir_put (w_r (lv_w w'))) by (rewrite Er; exact ENO).
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RR1 : Z.of_nat (length (ix_rest0 (XA spb Fr))) < 2^31) by (cbn [XA ipX ix_rest0]; rewrite LR; clear - RNO RTI; lia).
      (* item (4): the window, before leave's call: present = no allocation, closed by the premise *)
      destruct (is_window_blk (w_s w')) as [b0|] eqn:EB0.
      { exfalso.
        assert (HASK0 :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = false)
          by (unfold
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
            no_window; rewrite EC, EWB; reflexivity).
        revert HWANT. unfold i_wantsPA_fl. rewrite EIW, HASK0. cbn [andb]. intros HW0; discriminate HW0. }
      pose proof (leaveA_call_split RT AF MCPY PMc FDO MST (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 XO HS eq_refl UCH' LVM2 CRED2
                    Pwin' PHW' Hwb PWB Hws Hwn Hwh RO' ROP' ENO' PR2 RR1 H2 ltac:(first [exact EWB | rewrite EWB; exact EB0])) as WC.
      apply (WC T cf2 Hc2'). clear WC. intros cf3z HZ3. apply Hk.
      (* r3: the leave state's window size is the call's, i_wszPA (EWSZ) *)
      apply (zcall_atD_w_eqn RT PMc _ _ _ _ (eq_sym EWSZ)).
      eapply zcall_atD_w_seq; [| exact HZ3].
      intros PMc0 Aw FDO0 MST0. clear Hk T.
      intros T cf3 HL3 Hk. cbv beta in HL3. destruct HL3 as (Σ3 & sw & ow & Hc3 & HM & LV3 & FR3 & SP3 & VS3 & CR3).
      destruct (ASTA_unpack RT Σ3 _ _ cf3 Hc3) as (ms3 & H3 & Hc3'). clear Hc3.
      rewrite EWB in HM, CR3. rewrite ?EB0 in HM, CR3. cbn iota in HM, CR3.
      assert (FRS3 : rt_frames RT Σ3 = ix_frames (XA spb Fr)) by (rewrite FR3; exact FRSx).
      assert (SP03 : rt_sp0 RT Σ3 = ix_sp0 (XA spb Fr)) by (rewrite SP3; exact SP0x).
      assert (LVI3 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (LVI2 e He)).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
        destruct HM as ((junk & LJ & Esw) & Eow). subst sw ow.
        pose proof (topA_hasw4 spb Fr w' HP' EB0) as Ew.
        assert (HASK :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = true) by (unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
          no_window; rewrite EC, EWB; reflexivity).
        (* [N4]/[N6] an ask is at PATG *)
        destruct
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_asked_PATG
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl
          SLeave w' HW' HPp HASK) as (_ & HPG).
        rewrite <- (topXP_eq spb Fr) in HPG. first [apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ HP')) in HPG| apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ (or_introl HP'))) in HPG].
        assert (CHL : forall e, In e (ichunks (il_setw L Aw) (w_s (mkW (updw_core (Z_updwin.s_fresh (w_s (lv_w w')) 6%N junk) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, is_window_blk_fresh, iwsz_updw_core, iwsz_fresh in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2. cbn [app]. destruct He as [<-|[<-|[]]]; [left; reflexivity| right; exact INs]. }
        pose proof (leaveA_tail_cps RT AF PMc0 MST0 (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw (iwsz (w_s (lv_w w')))) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & Hc4 & FR4 & LV4 & SP4 & VS4 & CR4).
        apply Hk. cbv beta zeta. exists Σ4. unfold i_wantsPA_fl; rewrite EIW, HASK, Ew. cbn [andb].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_ask_fin spb Fr w' Aw junk Σ4 ms _ _ EL HW' HA' HPG HASK XO LJ ltac:(rewrite LV4, LV3, LV2; reflexivity) ltac:(rewrite SP4, SP3; exact SP2) FR4 eq_refl eq_refl).
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity.
          replace (ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r
            w'))) (w_r w')) with
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl
            SLeave w') in H4 by reflexivity.
          assert (ELVO : ir_out (w_r w') - ir_left (w_r w') =
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o w') by
            reflexivity.
          rewrite (s_fresh_unfold (w_s (lv_w w')) 6%N junk), EOB, ELVO in H4. exact H4. }
        split; [exists Aw; reflexivity|]. split; [rewrite LV4, LV3, LV2, EWSZ, LVE, Ew; reflexivity|]. split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|]. split; [rewrite VS4, VS3; exact VS2|].
        rewrite EWSZ. clear - CR2 CR3 CR4 RNO RTI. lia.
    +
      assert (HASK :
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
        w' = false) by (unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked; rewrite
        EC; reflexivity).
      exfalso. revert HWANT. unfold i_wantsPA_fl. rewrite EIW, HASK. cbn [andb]. intros HW0; discriminate HW0.
  -
    exfalso. revert HWANT. unfold i_wantsPA_fl. rewrite EIW. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked andb].
      intros HW0; discriminate HW0.
Qed.
Lemma topA_loopT : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun cf => exists Σ2 spb Fr, (forall mo, ARTM RT Σ mo -> ARTM RT Σ2 mo) /\ ASTA RT Σ2 PMc (LPOSTL RT (XA spb Fr) Σ2 (inf_loop ivar_ref fl (W0 s_a zc))) cf
       /\ ix_ok (XA spb Fr) /\ IΣ RT (XA spb Fr) Σ2
       /\ rt_frames RT Σ2 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_vsh RT Σ2 = rt_vsh RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ2).
Proof.
  intros. intros T cf Hcf Hk.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct topA_lay as (LAY & ST & ZQ).
  destruct ENV as (HA & MI & STK & LOW & ROOM & TOP & AL16 & SP0 & FRM & CEIL). destruct SOK as (S8' & _ & ACC).
  destruct INC as (INpc & PC1 & PC2). destruct topA_room as (RLO & RWR & RAs & RAw & RSq & _). unfold zlength in LCL, LUC.
  pose proof LAY as ((As0 & As16 & AsH & AsT) & (S0 & S8 & SH & ST0) & _). cbn [il_S il_As ii_top haII] in As0, As16, AsH, AsT, S0, S8, SH, ST0.
  pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof topA_INV as (HCORE & [HB1 HB2] & HMF).
  pose proof (proj1 (af_acc_live RT AF Σ m pc kc HA (INb _ INpc))) as WRc.
  assert (CARR : u8arr asegs m P (to_bytes inp)).
  { destruct PC1 as [(EP0 & EA0)|PC1a].   (* [NULL] next_in = NULL: the input is empty *)
    - assert (EI0 : inp = []) by (destruct inp as [|b inp']; [reflexivity| cbn [length] in LCL; lia]).
      rewrite EI0, EP0. apply u8arr_nilA. lia.
    - split; [exact CBYT| apply (wr_at_sub m pc kc); [exact WRc| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]. }
  pose proof (iin_of_inpA m P inp CARR CRNG) as HIN. assert (LIN1 : ZIface.zlength inp = ain) by (unfold ZIface.zlength; lia).
  assert (UARR : u8arr asegs m Q (to_bytes old)) by (split; [exact UBYT| apply (wr_at_sub m Q aout); [exact RWR| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  pose proof UARR as UM.
  assert (MCN : 0 <= mcost (i_wszPA fl inp x aout)) by (unfold mcost, i_wszPA, i_wszA; match goal with |- context [2 ^ ?e <=? 64512] => pose proof (Z.pow_nonneg 2 e ltac:(lia)); destruct (2 ^ e <=? 64512) end; lia).
  apply (ipro_cpsT (ALLOC := default_allocator) RT AF SM0 Σ PMc ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp
    lo fl sf sk L s_a zc rest0 hasw wbK FDO MST HA MI STK
           ltac:(ul) ltac:(ul) ltac:(ul) AL16 LOW FRM LAY) with (t0 := t0) (t1 := t1) (t2 := t2)
        (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (T := T) (c := cf).
  - eapply izs_of_pubA; [| exact ZQ| reflexivity| reflexivity].
    cbn [il_S il_NI il_NO icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out zc_strm zc_avail_out zi_zcallPA].
    rewrite !Z.add_0_r. cbn [zc_input zi_zcallPA] in LIN1. rewrite LIN1. exact PUB.
  - exact ST.
  - cbn [il_S]. apply (zsh_of_acc m S 14 S8 ltac:(lia) ltac:(ul)). change (8 * Z.of_nat 14) with ZS_SIZEOF. exact ACC.
  - cbn [il_NI]. exact HIN.
  - cbn [il_NO]. rewrite Z_infl_defs.iout_bytes_0. exact UM.
  - cbn [il_As]. exact INs.
  - exact INsf.
  - cbn [il_S]. exact SF1.
  - cbn [il_S]. exact SF2.
  - cbn [il_Aw]. intros HH. destruct (LVw HH) as (wl1 & wl2 & EW1 & _). rewrite EW1. apply in_or_app. right. left. reflexivity.
  - intros NE. apply (proj2 topA_hasw_iff). exact NE.
  - intros NE. exact (proj2 (topA_wb (proj2 topA_hasw_iff NE))).   (* [N4b-A] HWBL: with a window the call bits are the window's *)
  - pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in *. lia.
  - lia.
  - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcallPA] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - exact topA_xok.
  - exact Hcf.
  - intros cf1 (Σ1 & spb & Fr & TR1 & Hc1 & XO & HS & FRS1 & LV1 & SP1 & VS1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & HL & Hc1'). clear Hc1.
    destruct (topA_W0 spb Fr) as (HW0 & HPHI & HT & HP).
    (* [AMEND-6] the frame kept the credit (CR1), so the loop's one credit need, 0 <= credit, is CRED's *)
    assert (LCB : 0 <= rt_credit RT Σ1) by (clear - CR1 CRED MCN; lia).
    apply (LOOPL (XA spb Fr) (W0 s_a zc) Σ1 PMc ms1 FDO MST eq_refl HL XO HS HW0 HT HP HPHI LCB T cf1 Hc1').   (* the loop at LINV, free frames *)
    intros cf2 (Σ2 & (LV2 & FRS2 & SP2 & CR2) & Hc2). apply Hk. exists Σ2, spb, Fr.
    split; [intros mo Hmo; exact (proj2 (proj2 CR2) mo (TR1 mo Hmo))|].
    split; [exact Hc2|]. split; [exact XO|]. split; [exact (IΣ_same RT _ Σ1 Σ2 _ HS (conj LV2 (conj FRS2 (conj SP2 CR2))))|].
    rewrite LV2, FRS2, SP2. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [rewrite (proj1 CR2); exact VS1|].
    clear - CR1 CR2. lia.
Qed.

Lemma topA_splitT : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  i_wantsPA_fl fl inp x aout w = true ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (zcall_atD_wT RT Σ PMc (i_wszPA fl inp x aout) (fun ΣW PMc' Aw c => let w' := Some Aw in exists (Σ' : rts RT), (forall mo, ARTM RT ΣW mo -> ARTM RT Σ' mo) /\ ASTA RT Σ' PMc' (FINPOST Σ' w') c
       /\ (if i_wantsPA_fl fl inp x aout w then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszPA fl inp x aout) ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if i_wantsPA_fl fl inp x aout w then mcost (i_wszPA fl inp x aout) else 0)
          <= rt_credit RT Σ')).
Proof using All.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HWANT. intros T cf Hcf Hk.
  apply (topA_loopT t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf). intros cf1 (Σ2 & spb & Fr & TRL & Hc1 & XO & HS & FR2 & LV2 & SP2 & VS2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf1 Hc1) as (ms1 & HLP & Hc1'). clear Hc1.
  destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
  pose proof HLP as (HST & HW' & HA' & HP'). cbn [fst snd] in HST, HW', HA', HP'. clear HLP.
  assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
  { destruct stop as [|rc]; [exact I|].
    destruct HST as (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x24 & x26 & x28 & x29 & x30 & x31 & F' & fc' & m' & _ & _ & _ & H). exact H. }
  destruct (topA_cfacts spb Fr stop w' EL HW' XO HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  pose proof (topA_iw spb Fr stop w' EL HW' XO HP') as EIW.
  pose proof HS as (LVx & FRSx & SP0x).
  destruct topA_lens as (LI & LR). destruct topA_live as (INs & INb & LVw & _).
  first [pose proof (LINV_P _ _ HP') as HPp| pose proof (PATG_P _ _ HP') as HPp]. rewrite (topXP_eq spb Fr) in HPp.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_gen ra
    (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout fl
                LCL LUC (topA_LVL spb Fr XO) _ HW' HPp)
    as (RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB). unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o in RO, ROP.
  pose proof (LINV_leaveA (XA spb Fr) w' XO HW' HP') as LF. cbv zeta in LF.   (* [N6a] the leave facts at LINV *)
  destruct LF as (_ & LWB & _ & _ & _ & _ & Pin & _).
  pose proof (lvw_more w') as (_ & _ & _ & _ & _ & _ & _ & _ & Er & _).
  assert (EIL : iwsz (w_s (lv_w w')) = iwsz (w_s w')) by (unfold iwsz; rewrite
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w');
    reflexivity).
  (* [N4] with a window the leave state's window size is the stream's WS *)
  assert (EIW' : is_window_blk (w_s w') <> None -> iwsz (w_s w') = WS).
  { intros NE. unfold iwsz. rewrite (LWB NE). cbn [XA ipX ix_wb]. rewrite (proj2 (topA_wb (topA_hasw3 spb Fr w' HP' NE))). reflexivity. }
  assert (RIN : 0 <= ir_in (w_r w') < 2^31).
  { rewrite C9, Pin. cbn [XA ipX ixP Z_infl_defs.ix_input]. rewrite LI. clear - RTI RNO; lia. }
  assert (PRw : 0 <= ir_put (w_r w') <= Z.of_nat (length (ix_rest0 (XA spb Fr)))).
  { cbn [XA ipX ix_rest0]. rewrite LR. exact RP. }
  assert (LVI2 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact He).
  assert (CHw : forall e, In e (ichunks L (w_s w')) -> In e (rt_live RT Σ)).
  { intros e He. rewrite ichunks_unfold in He. cbn [il_Aw il_As] in He. destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
    - pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh. rewrite (EIW' ltac:(first [discriminate| rewrite EB; discriminate])) in He.
      destruct He as [<-|[<-|[]]]; [destruct (LVw Hh) as (wl1 & wl2 & EW1 & _); rewrite EW1; apply in_or_app; right; left; reflexivity| exact INs].
    - destruct He as [<-|[]]. exact INs. }
  destruct stop as [|rc].
  -
    pose proof (leaveA_front RT AF ADLER32 (XA spb Fr) w' Σ2 ms1 HST XO HS HW' HA' HP' C9 ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia)) as W.
    walk_cps W cf1 Hc1' Σ2. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (x11 & x12 & H2) & Hc2'). clear Hc2.
    change (ix_flush (XA spb Fr)) with fl in H2.
    rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_cond_v
      fl (w_s w') (w_c w') (w_r w') ltac:(clear - RO RNO RTI; lia)) in H2.
    change (s_rest (w_s w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w') in H2.
      change (c_rest (w_c w') (w_r w')) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') in H2.
    destruct (lv_cond fl
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_S0 w')
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_C0 w') (w_r
      w')) eqn:EC.
    +
      assert (LVM2 : Z.of_nat (length (rt_live RT Σ2)) + 1 <= LIVE_MAX) by (rewrite LV2; exact LVM).
      pose proof (topA_wszL spb Fr w' EL HW' XO HP' EC) as EWSZ.
      assert (CRED2 : mcost (iwsz (w_s (lv_w w'))) <= rt_credit RT Σ2) by (rewrite EWSZ in CRED; clear - CR2 CRED RNO RTI; lia).
      assert (UCH' : updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 (wz usp)) by (rewrite Z_to_bv_bv_unsigned; exact UCH).
      assert (Pwin' : is_window_blk (w_s (lv_w w')) <> None -> ix_hasw (XA spb Fr) = true).
      { intros NE. rewrite EWB in NE. exact (topA_hasw3 spb Fr w' HP' NE). }
      assert (PHW' : ix_hasw (XA spb Fr) = true -> is_window_blk (w_s (lv_w w')) <> None).
      { cbn [XA ipX ix_hasw]. intros Hh E. rewrite EWB in E. pose proof (topA_hasw4 spb Fr w' HP' E) as Ew. rewrite Ew in Hh. discriminate Hh. }
      (* [N4] the window facts of the leave state: PATG or PATGz (PATG0 never runs updatewindow) *)
      assert (WF1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_leave2.WFACTS (w_s (lv_w
        w'))).
      { destruct HPp as [H|[H|H]].
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain aout
          fl LCL LUC _ HW' H)).
        - exfalso. rewrite
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_lvcond0 ra
          (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl w'
          H) in EC.
          discriminate EC.
        - exact (proj1
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_wfacts_z
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl ain
          aout fl LCL LUC _ HW' H)). }
      pose proof WF1 as (Hwb & Hws & Hwn & Hwh & _).
      assert (PWB : is_window_blk (w_s (lv_w w')) <> None -> is_wbits (w_s (lv_w w')) = ix_wb (XA spb Fr)).
      { intros NE. rewrite EWB in NE. rewrite
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lvw_wbits w').
        exact (LWB NE). }
      assert (RO' : 0 <= ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) < 2^31) by (rewrite Er; clear - RO RNO RTI; lia).
      assert (ROP' : ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) <= ir_put (w_r (lv_w w'))) by (rewrite Er; exact ROP).
      assert (ENO' : ic_next_out (w_c (lv_w w')) = ir_put (w_r (lv_w w'))) by (rewrite Er; exact ENO).
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RR1 : Z.of_nat (length (ix_rest0 (XA spb Fr))) < 2^31) by (cbn [XA ipX ix_rest0]; rewrite LR; clear - RNO RTI; lia).
      (* item (4): the window, before leave's call: present = no allocation, closed by the premise *)
      destruct (is_window_blk (w_s w')) as [b0|] eqn:EB0.
      { exfalso.
        assert (HASK0 :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = false)
          by (unfold
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
            no_window; rewrite EC, EWB; reflexivity).
        revert HWANT. unfold i_wantsPA_fl. rewrite EIW, HASK0. cbn [andb]. intros HW0; discriminate HW0. }
      pose proof (leaveA_call_splitT RT AF MCPY PMc FDO MST (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 XO HS eq_refl UCH' LVM2 CRED2
                    Pwin' PHW' Hwb PWB Hws Hwn Hwh RO' ROP' ENO' PR2 RR1 H2 ltac:(first [exact EWB | rewrite EWB; exact EB0])) as WC.
      apply (WC T cf2 Hc2'). clear WC. intros cf3z HZ3. apply Hk.
      (* r3: the leave state's window size is the call's, i_wszPA (EWSZ) *)
      apply (zcall_atD_wT_pre RT Σ2 Σ PMc _ _ _ TRL).
      apply (zcall_atD_wT_eqn RT Σ2 PMc _ _ _ _ (eq_sym EWSZ)).
      eapply zcall_atD_wT_seq; [| exact HZ3].
      intros ΣW PMc0 Aw FDO0 MST0. clear Hk T.
      intros T cf3 HL3 Hk. cbv beta in HL3. destruct HL3 as (Σ3 & sw & ow & TR3 & Hc3 & HM & LV3 & FR3 & SP3 & VS3 & CR3).
      destruct (ASTA_unpack RT Σ3 _ _ cf3 Hc3) as (ms3 & H3 & Hc3'). clear Hc3.
      rewrite EWB in HM, CR3. rewrite ?EB0 in HM, CR3. cbn iota in HM, CR3.
      assert (FRS3 : rt_frames RT Σ3 = ix_frames (XA spb Fr)) by (rewrite FR3; exact FRSx).
      assert (SP03 : rt_sp0 RT Σ3 = ix_sp0 (XA spb Fr)) by (rewrite SP3; exact SP0x).
      assert (LVI3 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (LVI2 e He)).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
        destruct HM as ((junk & LJ & Esw) & Eow). subst sw ow.
        pose proof (topA_hasw4 spb Fr w' HP' EB0) as Ew.
        assert (HASK :
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
          w' = true) by (unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked,
          no_window; rewrite EC, EWB; reflexivity).
        (* [N4]/[N6] an ask is at PATG *)
        destruct
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.top_asked_PATG
          ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x wP As lo s_a Awl aout fl
          SLeave w' HW' HPp HASK) as (_ & HPG).
        rewrite <- (topXP_eq spb Fr) in HPG. first [apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ HP')) in HPG| apply (fun H => PATG_of_P _ _ H (LINV_bk _ _ (or_introl HP'))) in HPG].
        assert (CHL : forall e, In e (ichunks (il_setw L Aw) (w_s (mkW (updw_core (Z_updwin.s_fresh (w_s (lv_w w')) 6%N junk) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, is_window_blk_fresh, iwsz_updw_core, iwsz_fresh in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2. cbn [app]. destruct He as [<-|[<-|[]]]; [left; reflexivity| right; exact INs]. }
        pose proof (leaveA_tail_cpsT RT AF PMc0 MST0 (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw (iwsz (w_s (lv_w w')))) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - RFL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & TR4 & Hc4 & FR4 & LV4 & SP4 & VS4 & CR4).
        apply Hk. cbv beta zeta. exists Σ4. unfold i_wantsPA_fl; rewrite EIW, HASK, Ew. cbn [andb].
          split; [intros mo Hmo; exact (TR4 mo (TR3 mo Hmo))|].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_ask_fin spb Fr w' Aw junk Σ4 ms _ _ EL HW' HA' HPG HASK XO LJ ltac:(rewrite LV4, LV3, LV2; reflexivity) ltac:(rewrite SP4, SP3; exact SP2) FR4 eq_refl eq_refl).
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity.
          replace (ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r
            w'))) (w_r w')) with
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.fin_rc fl
            SLeave w') in H4 by reflexivity.
          assert (ELVO : ir_out (w_r w') - ir_left (w_r w') =
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.lv_o w') by
            reflexivity.
          rewrite (s_fresh_unfold (w_s (lv_w w')) 6%N junk), EOB, ELVO in H4. exact H4. }
        split; [exists Aw; reflexivity|]. split; [rewrite LV4, LV3, LV2, EWSZ, LVE, Ew; reflexivity|]. split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|]. split; [rewrite VS4, VS3; exact VS2|].
        rewrite EWSZ. clear - CR2 CR3 CR4 RNO RTI. lia.
    +
      assert (HASK :
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked fl SLeave
        w' = false) by (unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked; rewrite
        EC; reflexivity).
      exfalso. revert HWANT. unfold i_wantsPA_fl. rewrite EIW, HASK. cbn [andb]. intros HW0; discriminate HW0.
  -
    exfalso. revert HWANT. unfold i_wantsPA_fl. rewrite EIW. cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_topM_rgA.asked andb].
      intros HW0; discriminate HW0.
Qed.

End TOPA.

(* item (4): the rgR region form on the arm that allocates the window, split at the window malloc *)
Section StmtS.
Variable RT : rt_sig.
Variable R : zrepsA.
Definition inflate_rgD_splitS : Prop :=
  forall (fl : Z) (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z),
  0 <= fl <= 6 ->
  vmgrow_stable PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  Zlib_iface.zr_iA R m S (i_chunksN w As (i_wszA is)) is -> rt_live RT Σ = i_chunksN w As (i_wszA is) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->   (* [                  ,           s1] the 1.4 chain: finite or wild *)
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q ->
  in_chunk base Q aout ->   (* [                  ,           s1] the 1.4 room (B): a live chunk *)
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  let wants := i_wantsPA_fl fl inp is aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ ->
  i_wantsPA_fl fl inp is aout w = true ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (zcall_atD_w RT PMc (i_wszPA fl inp is aout) (fun PMc' Aw cf => let w' := Some Aw in exists (Σ' : rts RT) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       ASTA RT Σ' PMc' (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN w' As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (i_wszPA fl inp is aout) else 0) <= rt_credit RT Σ')).
End StmtS.

Theorem inflate_rgD_split : forall RT (AF : art_facts RT), stack_malloc_contractVF RT 0 -> updatewindow_cpsG RT -> adler32_specA ->
  memcpy_icontractV RT e_asan_memcpy ->
  (forall fl, 0 <= fl <= 6 -> loopL_okA RT fl) ->
  forall R : zrepsA, Zlib_iface.zr_iA R =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA -> inflate_rgD_splitS RT R.
Proof.
  intros RT AF SM0 UPDW ADLER32 MCPY LOOPF R RD. unfold inflate_rgD_splitS.
  intros fl Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w base inp old is aout p1 p2 lo.
  intros RFL FDO MST -> -> -> PUB ZR LVE SOK ENV UCH CBYT CRNG INCP UBYT LUC U0 ROOM SEPCU (T1 & _) T4 (N2 & N4) (O1 & O1').
  destruct (room_to_INU RT Σ m base S P Q aout (or_introl ROOM)) as (pu & ku & INU' & NUL).
  assert (INCP' : exists pc kc, (0 < P \/ P = 0 /\ zlength inp = 0) /\ In (pc, kc) base
                                /\ (P = 0 /\ zlength inp = 0 \/ pc <= P) /\ P + zlength inp <= pc + kc).
  { destruct INCP as [(EP & EL0)|(PP & (pc & kc & INpc & PC1 & PC2))].
    - (* next_in = NULL: not the frame arm (its 0 < P), so the room is a live chunk, borrowed as the input chunk *)
      destruct (NUL ltac:(lia)) as (INpu & PU1 & PU2).
      exists pu, ku. split; [right; split; assumption|]. split; [exact INpu|]. split; [left; split; assumption|].
      rewrite EP, EL0. clear - PU1 PU2 U0 N2. lia.
    - exists pc, kc. split; [left; exact PP|]. split; [exact INpc|]. split; [right; exact PC1| exact PC2]. }
  destruct INCP' as (pc & kc & C0' & INpc & PCC1 & PCC2).
  cbv zeta. intros LVM CRED HWANT.
  pose proof (LOOPF fl RFL) as LOOPL.
  pose proof ZR as ZR0. rewrite RD in ZR0. destruct ZR0 as (L0 & s_a & ECH & ES0 & HZQ & HIREL & HATY & HPQ).
  assert (EWS : i_wszA is = iwsz s_a) by (unfold i_wszA, iwsz; rewrite (IREL_wbitsA s_a is HIREL); reflexivity).
  rewrite EWS in ECH, LVE. rewrite EWS.
  pose proof SOK as (_ & (sf & sk & INsf & SF1 & SF2) & _). unfold ZS_SIZEOF in SF2.
  assert (ZN : 0 <= zlength inp) by (unfold zlength; lia).
  unfold the_zapi in *. cbn [i_total_in i_total_out zinst] in *.
  destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc] eqn:EI.
  eapply cps_conseq.
  { exact (topA_split RT AF SM0 UPDW MCPY ADLER32 fl RFL LOOPL Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q As w base inp old is p1 p2 lo L0 s_a sf sk pc kc pu ku (zlength inp) aout
             FDO MST PUB (eq_sym ECH) ES0 HZQ HIREL HATY HPQ LVE SOK INsf SF1 SF2 ENV UCH CBYT CRNG eq_refl C0' (conj INpc (conj PCC1 PCC2)) UBYT LUC U0 INU'
             SEPCU (conj T1 (conj ZN T4)) (conj N2 N4) (conj O1 O1') LVM CRED R RD t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HWANT). }
  { intros c Hc. rewrite Z_to_bv_bv_unsigned. exact Hc. }
  intros c HZ. eapply zcall_atD_w_mono; [| exact HZ]. clear c HZ. intros PMc' Aw c. cbv beta zeta.
  intros (Σ' & HA & HW & HL & HF & HS & HC).
  unfold FINPOST, Input.receive, Spatial.holds, Private.shadow in HA. unfold the_zapi in HA. cbn [i_total_in i_total_out zinst] in HA. rewrite EI in HA.
  destruct (ASTA_unpack RT Σ' _ _ c HA) as (ms & (m' & p1' & p2' & ni' & H7) & Hc'). clear HA.
  unfold i_wszPA in HL. rewrite EI in HL. cbn [fst] in HL.
  exists Σ', p1', p2', ni'. cbv beta iota.
  split; [| split; [exact HW| split; [exact HL| split; [exact HF| split; [exact HS| exact HC]]]]].
  eapply ASTA_conseq; [exact Hc'|]. intros ms0 <-. exists m'. exact H7.
Qed.

Section StmtST.
Variable RT : rt_sig.
Variable R : zrepsA.
Definition inflate_rgD_splitST : Prop :=
  forall (fl : Z) (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z),
  0 <= fl <= 6 ->
  vmgrow_stable PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  Zlib_iface.zr_iA R m S (i_chunksN w As (i_wszA is)) is -> rt_live RT Σ = i_chunksN w As (i_wszA is) ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  updw_chw m (stack_top_of (rt_sp0 RT Σ)) ZA_UPDW_RA ra s0 sp ->   (* [                  ,           s1] the 1.4 chain: finite or wild *)
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q ->
  in_chunk base Q aout ->   (* [                  ,           s1] the 1.4 room (B): a live chunk *)
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  let wants := i_wantsPA_fl fl inp is aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ ->
  i_wantsPA_fl fl inp is aout w = true ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (zcall_atD_wT RT Σ PMc (i_wszPA fl inp is aout) (fun ΣW PMc' Aw cf => let w' := Some Aw in exists (Σ' : rts RT) (p1' p2' : list byte) (ni' : Z),
         (forall mo, ARTM RT ΣW mo -> ARTM RT Σ' mo) /\
       let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       ASTA RT Σ' PMc' (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ Input.receive
              (fun i b t o c z => rw_cells asegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.shadow in_live (Zlib_iface.zr_iA R) (Zlib_iface.zr_iA_frame R) S (i_chunksN w' As (i_wszA is')) is') m'
              P (zlength inp) ni' ai' (i_total_in za is') Q (zlength bs) ao' (i_total_out za is')
              (fun xs => bytes_at asegs m' Q (to_bytes xs)) zstore old bs) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksN w' As (i_wszA is') ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (i_wszPA fl inp is aout) else 0) <= rt_credit RT Σ')).
End StmtST.

Theorem inflate_rgD_splitT : forall RT (AF : art_facts RT), stack_malloc_contractVF RT 0 -> updatewindow_cpsG RT -> adler32_specA ->
  memcpy_icontractV RT e_asan_memcpy ->
  (forall fl, 0 <= fl <= 6 -> loopL_okA RT fl) ->
  forall R : zrepsA, Zlib_iface.zr_iA R =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_zriA.zr_iA -> inflate_rgD_splitST RT R.
Proof.
  intros RT AF SM0 UPDW ADLER32 MCPY LOOPF R RD. unfold inflate_rgD_splitST.
  intros fl Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q As w base inp old is aout p1 p2 lo.
  intros RFL FDO MST -> -> -> PUB ZR LVE SOK ENV UCH CBYT CRNG INCP UBYT LUC U0 ROOM SEPCU (T1 & _) T4 (N2 & N4) (O1 & O1').
  destruct (room_to_INU RT Σ m base S P Q aout (or_introl ROOM)) as (pu & ku & INU' & NUL).
  assert (INCP' : exists pc kc, (0 < P \/ P = 0 /\ zlength inp = 0) /\ In (pc, kc) base
                                /\ (P = 0 /\ zlength inp = 0 \/ pc <= P) /\ P + zlength inp <= pc + kc).
  { destruct INCP as [(EP & EL0)|(PP & (pc & kc & INpc & PC1 & PC2))].
    - (* next_in = NULL: not the frame arm (its 0 < P), so the room is a live chunk, borrowed as the input chunk *)
      destruct (NUL ltac:(lia)) as (INpu & PU1 & PU2).
      exists pu, ku. split; [right; split; assumption|]. split; [exact INpu|]. split; [left; split; assumption|].
      rewrite EP, EL0. clear - PU1 PU2 U0 N2. lia.
    - exists pc, kc. split; [left; exact PP|]. split; [exact INpc|]. split; [right; exact PC1| exact PC2]. }
  destruct INCP' as (pc & kc & C0' & INpc & PCC1 & PCC2).
  cbv zeta. intros LVM CRED HWANT.
  pose proof (LOOPF fl RFL) as LOOPL.
  pose proof ZR as ZR0. rewrite RD in ZR0. destruct ZR0 as (L0 & s_a & ECH & ES0 & HZQ & HIREL & HATY & HPQ).
  assert (EWS : i_wszA is = iwsz s_a) by (unfold i_wszA, iwsz; rewrite (IREL_wbitsA s_a is HIREL); reflexivity).
  rewrite EWS in ECH, LVE. rewrite EWS.
  pose proof SOK as (_ & (sf & sk & INsf & SF1 & SF2) & _). unfold ZS_SIZEOF in SF2.
  assert (ZN : 0 <= zlength inp) by (unfold zlength; lia).
  unfold the_zapi in *. cbn [i_total_in i_total_out zinst] in *.
  destruct (zi_inflatePA fl inp is aout true) as [[[[is' ai'] ao'] bs] rc] eqn:EI.
  eapply cps_conseq.
  { exact (topA_splitT RT AF SM0 UPDW MCPY ADLER32 fl RFL LOOPL Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q As w base inp old is p1 p2 lo L0 s_a sf sk pc kc pu ku (zlength inp) aout
             FDO MST PUB (eq_sym ECH) ES0 HZQ HIREL HATY HPQ LVE SOK INsf SF1 SF2 ENV UCH CBYT CRNG eq_refl C0' (conj INpc (conj PCC1 PCC2)) UBYT LUC U0 INU'
             SEPCU (conj T1 (conj ZN T4)) (conj N2 N4) (conj O1 O1') LVM CRED R RD t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HWANT). }
  { intros c Hc. rewrite Z_to_bv_bv_unsigned. exact Hc. }
  intros c HZ. eapply zcall_atD_wT_mono; [| exact HZ]. clear c HZ. intros ΣW PMc' Aw c. cbv beta zeta.
  intros (Σ' & TRW & HA & HW & HL & HF & HS & HC).
  unfold FINPOST, Input.receive, Spatial.holds, Private.shadow in HA. unfold the_zapi in HA. cbn [i_total_in i_total_out zinst] in HA. rewrite EI in HA.
  destruct (ASTA_unpack RT Σ' _ _ c HA) as (ms & (m' & p1' & p2' & ni' & H7) & Hc'). clear HA.
  unfold i_wszPA in HL. rewrite EI in HL. cbn [fst] in HL.
  exists Σ', p1', p2', ni'. cbv beta iota.
  split; [exact TRW|].
  split; [| split; [exact HW| split; [exact HL| split; [exact HF| split; [exact HS| exact HC]]]]].
  eapply ASTA_conseq; [exact Hc'|]. intros ms0 <-. exists m'. exact H7.
Qed.
