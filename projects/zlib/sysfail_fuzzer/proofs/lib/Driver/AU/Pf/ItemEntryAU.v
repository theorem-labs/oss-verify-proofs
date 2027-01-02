(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemInputPostsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFlushPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_buf SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Definition depth:=GzPutSAU.GZFWRITE_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
 GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
 GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.
Section Entry.
  Context {rc : runConstT}.
  Lemma pre : forall librep hp AI RESV F FB RNG (d : ds44) s m c LA LBL errv sv fc,
    SAU_A53_state.ctx53 RESV F FB sv -> fpA F RNG -> A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    write_blocks44 librep -> dinv d -> d_alloc_n d + 32 < 2^31 -> GzCallInstSAU.gzc_rt_cellsA m ->
    GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU m (w44 RATP_A) -> frm0 fc ->
    write_prekit44 AI RESV depth GzPutSAU.GZFWRITE_TICKS_AU (ac_L F) RNG m s d (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB))
      (w44 ItemInputPostsAU.wrote45) (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F).
  Proof.
    intros librep hp AI RESV F FB RNG d s m c LA LBL errv sv fc (OK & ESP & _ & _ & RSV) FP MO LR DI BUD RT4 PIN FR.
    assert (D : 0 < depth /\ depth <= ARM_STACK_A-SAU_DS_FRAME) by (split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity). destruct D as [DP DB]. pose proof (proj1 OK) as AL.
    assert (SA : ac_s1 F mod 16 = 0) by (unfold SAU_DS_FRAME in ESP; Z.div_mod_to_equations; lia).
    assert (PR := GzArmCallSAU.minv_gz_call_preA RESV librep hp AI RtCellsA.rt_cellsA (fun _ H => H)
      F FB RNG d s m c LA LBL errv (ac_s1 F) depth GzPutSAU.GZFWRITE_TICKS_AU (w44 ItemInputPostsAU.wrote45) fc
      OK ESP FP MO (fun m0 d0 ps la lb L => proj2 (LR m0 d0 ps la lb L)) DI ltac:(change (d_alloc_n d+26<2^31);lia) RSV DP ltac:(lia) (Z.le_refl _) SA
      ltac:(vm_compute; reflexivity) FR (GzCallAU.gz_locale_pin_okA _ _ _ _ PIN)).
    unfold write_prekit44. unfold GzCallAU.gz_call_preA, GzCallAU.gz_dpreA in PR |- *.
    destruct PR as [(HE & LB & ND & AUX & AB & SYS & EP & SC & LO & MI & RT & G & SZ & SW & FP0 & ER) XP].
    split; [|exact XP]. repeat first [assumption | split].
  Qed.
End Entry.
