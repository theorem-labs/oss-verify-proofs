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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RHeapHdr4Proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflZcPfPE ZiInflHkPEQ ZiStmtZcEQ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ZiInflZcPEQ.
  Context {rc : runConstT}.


  Lemma inflate_stmtP_zcQ_of_hooks :
    HookGPE.zalloc_hook_granted_gE ZiStmtHkP.HI_ZC ->
    HookGPE.zalloc_hook_denied_gE ZiStmtHkP.HI_ZC (fun _ => Z_to_bv 64 DslZlibS.ENOMEM) ->
    ZiStmtZcEQ.inflate_stmtP_zcQ.
  Proof using.
    intros G D.
    pose proof (ZiInflHkPEQ.infl_stmt_at0Q (hi := ZiStmtHkP.HI_ZC) (fun _ => Z_to_bv 64 DslZlibS.ENOMEM)
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RHeapHdr4Proof.rheap_hdr4_spec
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.InflBind6p.LOOP6p fx)
                  (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P.Callee6cBp.crc32_run6pj_rl fx
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.ROM6p
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.rom_local6p_ok)
                  InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof
                  InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
                  G D (fun s C => InflateCarrier.car_lxs s C)) as H0.
    unfold ZiInflHkPEQ.infl_stmt_atQ, ZiInflHkPEQ.infl_stmt_puQ, ZiInflHkPEQ.pu_okQ in H0.
    unfold ZiStmtZcEQ.inflate_stmtP_zcQ.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 HE SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
           OUT OCAP OPL OUTR OAB FLR ODJ E0.
    apply ZHooksSFacts.zliftZC_implM_of.
    eapply implM_mono;
      [exact (H0 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab pv flush inp outp out_cap errv inb z ist hd junk
                 PRE CB0 SR HAT H3 HF HR HRA HFP CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ
                 OUT OCAP OPL OUTR OAB FLR ODJ E0)|].
    intros [[[ist' zr] hd'] d'] st' ms' HP. cbn [fst snd] in HP |- *.
    eapply (ZiInflZcPfPE.zi_hook_postE_of_D _ _ _ _ _ _ _ errv); [exact HE| exact HP].
  Qed.


  Theorem dinf0_zcPEQ : ZiStmtZcEQ.inflate_stmtP_zcQ.
  Proof using.
    exact (inflate_stmtP_zcQ_of_hooks
             (HookGPEProof.zalloc_hook_granted_gE_zc (ZcHookZaP.zc_zalloc_granted_ok RF_mallocE.rmalloc_spec_e))
             (HookGPEProof.zalloc_hook_denied_gE_zc ZcHookZaP.zc_zalloc_denied_ok)).
  Qed.
End ZiInflZcPEQ.
