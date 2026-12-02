(*                               (for       ,           ;                                ): PROOF of the PLAIN site
                                      (        , md5                                 ), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.minvc_reframe_h_r2_proof (   ). The plain twin of          's DU proof
   (same form). The proof is the 11-15 one, w2 D17b/DP/Sp/A_sitesHP.v l.141-177 (minvc_reframe_h, plain-tactic source), word for
   word except: the Section law LR_FRAME (A_sitesHP.v l.64) is the statement's premise AMU_frame; pactx_ok has the C1 7th
   conjunct (PKC); the frame helpers are the r2 plain ones of                                (md5             ,        
   arena_chain_frame, scratch_ok_frame, wbelow_scratchW,                , stdout_file_frame, bytes_at_block_frame,
   stdout_ptr_cells_frame, prelro_cells0_frame, In_lib_arena, arena_chain_blocks_of, wbelow_outside, wbelow_disjoint,
   to_bytes_length), RHEAP_frame_proof / RHEAP_block_range_proof of D17b/DP/RMalloc_ifaceP and rauxv_ok_frame of
   D17b/DP/RMallocTree. Closed over librep / hp (no Section hypothesis).
   Print Assumptions minvc_reframe_h_r2_proof: kernel primitives only (see the .DONE note; the check file is separate). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import minvc_reframe_h_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Proof.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Theorem minvc_reframe_h_r2_proof : minvc_reframe_h_r2_stmt librep hp.
  Proof.
    unfold minvc_reframe_h_r2_stmt.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR' AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK BAND' MU WM WB MI' ST' V' REL' WF' EAR EA ET EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (AMU_frame m m' d' (pws c') LA LBL LR'); [| unfold arena_blocks_of; rewrite EA; exact (arena_chain_blocks_of _ _ _ _ CH)].
             intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End Proof.
