(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Release Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPProof.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section ZcHookP.
  Context {rc : runConstT}.

  Definition zc_zfree_raw : Prop :=
    forall (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
      RHEAP st LB m -> In (p, A, n) LB ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
      implM psegsS (raw_free p) st
        (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR (ret_pc ra) fc None m' (seg_rom psegsS)
           /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
           /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
           /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_zcfree) fc None m (seg_rom psegsS)).
End ZcHookP.

Section P.
  Context {rc : runConstT}.
   
  Hypothesis FREE' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (p : bptr) (A n lo B : Z) (errv : word),
    RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegsS m (errno_addr tp) [C4 errv] -> mem_inv psegsS m -> tp = Z_to_bv 64 RATP -> a0 = Z_to_bv 64 A ->
    implM psegsS (raw_free p) s (rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB p lo B errv m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_free) fc None m (seg_rom psegsS)).

   
  Theorem zc_zfree_raw_proof : zc_zfree_raw.
  Proof.
    unfold zc_zfree_raw. intros until n. intros HP IN ERR AUX MI ST ATL LOSP SPAB AB TP.
    assert (RG : rblock_range A n) by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP IN)).
    destruct RG as (RA1 & RA2 & RA3 & RA4 & RA5).
    apply HookRawPProof.implM_prefix'.
    unfold HOOK_STACK_P in LOSP.
    pose proof (@ATOP_lo rc) as AL.
    zstep. zstep.
    apply evt_done.
    eapply implM_mono.
    { eapply (FREE' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB p A n lo ab errv).
      + exact HP.
      + exact IN.
      + exact AUX.
      + lia.
      + exact ST.
      + exact ATL.
      + unfold RFREE_STACK. lia.
      + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR.
      + exact MI.
      + exact TP.
      + reflexivity. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & HEAP2).
    subst ms'.
    do 16 eexists.
    split; [reflexivity|]. split; [exact HEAP2|]. split; [exact SOE|].
    split; [exact MI2|]. split; [exact ST2|].
    split.
    { rewrite TP in ERR2. unfold errno_addr in ERR2. rewrite unsigned_lit in ERR2 by (unfold RATP; lia).
      unfold RATP in ERR2. exact ERR2. }
    split; [exact AUX2|].
    intros a Ha HC _. apply HPR; [exact Ha| exact HC].
  Qed.
End P.

Section Discharge.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

  Theorem release_machine : zc_zfree_raw.
  Proof. apply zc_zfree_raw_proof. intros. unfold rfree_stmt in FREE. eapply FREE; eassumption. Qed.

  Definition release_valid (t : Release.Direct.site) : Prop.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Binders.read_pre ty. Defined.
  Definition release_start (t : Release.Direct.site) : machine_state.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Release.Direct.read_start ty. Defined.
  Definition release_post (t : Release.Direct.site) (r : Release.Direct.result) : Prop.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Release.Direct.read_post ty r. Defined.

  Definition release_layout : Release.Spec.layout :=
    Release.Direct.image psegsS rclient_addr release_start release_valid release_post ltac:(Release.Direct.frame).

  Theorem release_contract : Release.Spec.contract release_layout.
  Proof.
    apply Release.Spec.lift.
    - intros t [Heap [Member _]]. apply Release.Direct.remove_one.
      + exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ Heap).
      + exact Member.
    - intros t V. pose proof release_machine as Run.
      hnf in Run. Premises.apply_premises Run V.
  Qed.

  Theorem zc_zfree_raw_ok : zc_zfree_raw.
  Proof. intros until n. Release.Direct.invoke release_contract st LB lo ab errv p A n. Qed.
End Discharge.
