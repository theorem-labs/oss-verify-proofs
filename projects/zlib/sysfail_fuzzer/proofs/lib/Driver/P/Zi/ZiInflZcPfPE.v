(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InfcLoop InfcCall InflatePad InfcWb0 InflateCarrier.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts ZcErrnoPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP HookGP HookGPE ZiInflProofHkPE ZiInflHkPE ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflZcPE HookGPEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookZaP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ZiInflZcPfPE.
  Context {rc : runConstT}.

   
  Lemma zi_hook_postE_of_D : ZiInflZcPE.zi_hook_postE_of_D_stmt.
  Proof using.
    intros L X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' HE HP.
    unfold ZiInflProofHkPE.zi_hook_postD, ZiStmt2DPE.zi_hook_post_e in HP.
    destruct HP as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                    & nb & NL & fr & LBL' & EMS & BRK & F0 & RC & ED & AN & NBI & NBD & LR1 & LR2 & FRM & RH & SO & AEF
                    & MI & STK & ERR & AUX & RP & PP).
    pose proof (ZcErrnoPost.zc_post_errno L d d' (nb ++ fold_right blk_remove (d_blocks d) fr) (d_alloc_n d') errv HE ED)
      as ZP.
    cbv zeta in ZP. destruct ZP as (_ & D2 & D3 & D4 & D5 & D6 & D7 & D8).
    unfold ZiStmtZcE.zi_hook_postE.
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact BRK|]. split; [exact F0|]. split; [exact RC|].
    split; [exact D2|]. split; [exact D3|].
    split; [rewrite D5; exact AN|]. split; [rewrite D5; exact NBI|]. split; [exact NBD|].
    split; [exact LR1|]. split; [exact LR2|]. split; [exact FRM|]. split; [exact RH|]. split; [exact SO|].
    split; [unfold aef_cells; rewrite D7, D5, D8; exact AEF|].
    split; [exact MI|]. split; [exact STK|].
    split; [rewrite <- D4; exact ERR|]. split; [exact AUX|]. split; [exact RP|].
    rewrite D6. exact PP.
  Qed.

   
  Lemma inflate_stmtP_zc_of_hooks : ZiInflZcPE.inflate_stmtP_zc_of_hooks_stmt.
  Proof using.
    intros G D.
    pose proof (ZiInflHkPE.infl_stmt_at0 (hi := ZiStmtHkP.HI_ZC) (fun _ => Z_to_bv 64 DslZlibS.ENOMEM)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflBind6p.LOOP6p fx)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.Callee6cBp.crc32_run6pj_rl fx
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.ROM6p
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.rom_local6p_ok)
                  InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
                  InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
                  G D (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkPE.infl_stmt_at, ZiInflHkPE.infl_stmt_pu, ZiInflHkPE.pu_ok in H0.
    unfold ZiStmtZcE.inflate_stmtP_zc.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ
           OUT OCAP OPL OUTR OAB FLR ODJ E0.
    apply ZHooksSFacts.zliftZC_implM_of.
    eapply implM_mono;
      [exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab pv flush inp outp out_cap errv inb z ist hd junk
                 PRE CB0 SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ
                 OUT OCAP OPL OUTR OAB FLR ODJ E0)|].
    intros [[[ist' zr] hd'] d'] st' ms' HP. cbn [fst snd] in HP |- *.
    eapply (zi_hook_postE_of_D _ _ _ _ _ _ _ errv); [exact HE| exact HP].
  Qed.

   
  Theorem dinf0_zcPE : ZiStmtZcE.inflate_stmtP_zc.
  Proof using.
    exact (inflate_stmtP_zc_of_hooks
             (HookGPEProof.zalloc_hook_granted_gE_zc (ZcHookZaP.zc_zalloc_granted_ok RF_mallocE.rmalloc_spec_e))
             (HookGPEProof.zalloc_hook_denied_gE_zc ZcHookZaP.zc_zalloc_denied_ok)).
  Qed.
End ZiInflZcPfPE.
