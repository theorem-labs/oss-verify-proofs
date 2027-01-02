(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.                                                                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiBackStmtDU ZiBackRepU ZiBackInitUE ZiBackEndU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require DecodeUbsan LibraryUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zib_libDUSU.                              
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZibProofSU.
  Context {rc : runConstT}.

                                                             
  Theorem brep_laws_SU : brep_laws brep_infU.
  Proof using.
    split.
    - intros m m' L S w ist (G & WB & j0 & j1 & jp & j3 & j3' & j4 & C & LN) AG.
      split; [exact G|]. split; [exact WB|]. exists j0, j1, jp, j3, j3', j4. split; [| exact LN].
      eapply rw_cells_agree; [exact C|]. intros x Hx. apply AG.
      destruct G as (blk & HL & ES & ROOM). unfold ISTATE_SIZE, SIZEOF_inflate_state in ROOM.
      rewrite bstate_cells_size in Hx.
      exists (is_self_blk ist), blk. split; [rewrite inf_blks_back by exact WB; left; reflexivity|]. split; [exact HL|].
      unfold HookU.HOOK_HDR in ES. lia.
    - intros m L L' S w ist (G & WB & C) AG.
      split; [| split; [exact WB| exact C]].
      destruct G as (blk & HL & ES & ROOM). exists blk. split; [| split; [exact ES| exact ROOM]].
      rewrite AG; [exact HL|]. rewrite inf_blks_back by exact WB. left. reflexivity.
  Qed.

                                              
  Lemma init_brk : forall (d : DS) (st : PState) zstrm0 wb Q ms,
    implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st Q ms ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
      (fun r st' ms' => Q r st' ms' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried) ms.
  Proof using.
    intros d st zstrm0 wb Q ms HI T0.
    exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
             psegsUS req_fa G0 _ d st Q ms HI T0).
  Qed.
  Lemma end_brk : forall (d : DS) (st : PState) (ist : inflate_state) (z : zstrm) Q ms,
    implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) st Q ms ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) st
      (fun r st' ms' => Q r st' ms' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried) ms.
  Proof using.
    intros d st ist z Q ms HI T0.
    exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
             psegsUS req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d st Q ms HI T0).
  Qed.

                                                 
  Theorem zib_init_SU : inflateBackInit_stmtSU brep_infU.
  Proof using.
    unfold inflateBackInit_stmtSU.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv
           HP CBR LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS P8 PP PHI SPV PAB WP WB.
    pose proof (ZiBackInitUE.inflateBackInit_okUE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo ab pv w wb errv HP CBR LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG
                  IDS ZS P8 PP PHI SPV PAB WP WB) as OK.
    apply init_brk in OK; [| exact CBR].
    assert (EPC : U_INFLATEBACKINIT_ = ZiBackStmtDU.U_INFLATEBACKINIT_) by reflexivity. rewrite EPC.
    eapply implM_mono; [exact OK|].
    intros [[[os z1] rcv] d'] st' ms' [PO CB2]. cbv beta iota in PO |- *.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL
                    & EMS & FRM' & ED & AN & NBR & ND & LR & HP' & SO & AEF' & MI' & ST' & ERR' & AUX' & RP & RNG & OSM).
    exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', FR', fc', m', nb, NL.
    split; [exact EMS|]. split; [exact FRM'|]. split; [exact ED|]. split; [exact AN|]. split; [exact NBR|]. split; [exact ND|].
    split; [exact LR|]. split; [exact HP'|]. split; [exact CB2|]. split; [exact SO|]. split; [exact AEF'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
    split; [exact RP|]. split; [exact RNG|].
    destruct os as [ist|]; [| exact OSM].
    destruct OSM as (RC & PERM & WS & WN & SN & S & j1 & j2 & GR & ZC & BR).
    split; [exact RC|]. split; [exact PERM|]. split; [exact WS|]. split; [exact WN|]. split; [exact SN|].
    exists S, j1, j2. split; [exact GR|]. split; [exact ZC| exact BR].
  Qed.

                                               
  Theorem zib_end_SU : inflateBackEnd_stmtSU.
  Proof using.
    unfold inflateBackEnd_stmtSU.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv S
           errv j1 j2 ist z blk HP CBR LR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM BM SE ZC PV8 PV0 PVZ SPV PVA.
    pose proof (ZiBackEndU.inflateBackEnd_ok RF_free_spec.rfree_spec_proof d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6
                  a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv S errv j1 j2 ist z blk
                  HP LR AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM BM SE ZC PV8 PV0 PVZ SPV PVA) as OK.
    apply end_brk in OK; [| exact CBR].
    assert (EPC : U_INFLATEBACKEND = ZiBackStmtDU.U_INFLATEBACKEND) by reflexivity. rewrite EPC.
    eapply implM_mono; [exact OK|].
    intros [[z' rcv] d'] st' ms' [PO CB2]. cbv beta iota in PO |- *.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
                    & EMS & FRM' & RC & ED & LR' & HP' & SO & AEF' & MI' & ST' & ERR' & AUX' & ZC' & RP).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [exact EMS|]. split; [exact FRM'|]. split; [exact RC|]. split; [exact ED|]. split; [exact LR'|].
    split; [exact HP'|]. split; [exact CB2|]. split; [exact SO|]. split; [exact AEF'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
    split; [exact ZC'| exact RP].
  Qed.

                                                 
  Theorem zib_libDUSU_proof : zib_libDUSU_stmt.
  Proof using.
    exact (LibraryUbsan.assemble brep_laws_SU
      (Total.verified (LibraryUbsan.initialize zib_init_SU))
      DecodeUbsan.verified
      (Total.verified (LibraryUbsan.finish zib_end_SU))).
  Qed.
End ZibProofSU.
