(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP AddrPS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateCarDef InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcCall InflatePad InfcWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflCtx6p InflHdLoopp Callee6cp InflBind6p Callee6cBp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawP HookRawPE HookRawPEProof HookRawPProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqH InflateIeqHW InflateHpTie.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflPE ZiInflFaPfPE ZiInflTopHPE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiInflClosePE.
  Context {rc : runConstT}.

   
  Theorem infl_stmt_at_hp_e :
    (forall fx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
    (forall fx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) ->
    InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
    InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
    HookRawPE.zalloc_hook_grantedE -> HookRawP.zalloc_hook_denied ->
    forall hp, hp <> 0 -> ZiInflPE.infl_stmt_at_e hp.
  Proof using.
    intros HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG ZAD hp HP0.
    unfold ZiInflPE.infl_stmt_at_e.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk
           PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0.
    pose proof (InflateCarrier.car_lxs ist CARi) as LXi.
    destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) as [sz|] eqn:ASK.
    - destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:AEB.
      + exact (ZiInflTopHPE.infl_D_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                 HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
                 PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                 OUTR OAB FLR ODJ E0 LXi ASK AEB).
      + exact (ZiInflTopHPE.infl_G_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
                 HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
                 PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
                 OUTR OAB FLR ODJ E0 LXi ASK AEB).
    - exact (ZiInflTopHPE.infl_R_hp d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd junk hp
               HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC (InflateHpTie.seq_hlenq ist) (InflateHpTie.idisp_hl flush) HP0
               PRE CB0 SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL
               OUTR OAB FLR ODJ E0 LXi ASK).
  Qed.

   
  Theorem inflate_stmtP_e_ok : @ZiStmt2DPE.inflate_stmtP_e rc ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp.
  Proof using.
    apply ZiInflPE.infl_stmt_split_e. intros hp. destruct (Z.eq_dec hp 0) as [->|HP0].
    - exact ZiInflFaPfPE.infl_fa0_e.
    - exact (infl_stmt_at_hp_e (fun fx => @InflBind6p.HLOOP6p fx)
               (fun fx => @Callee6cBp.crc32_run6pj_rl fx CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
               InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc
               InfcCall.postc InfcWb0.askwb HookRawPEProof.zalloc_hook_grantedE_closed HookRawPProof.zalloc_hook_denied_ok hp HP0).
  Qed.
End ZiInflClosePE.
