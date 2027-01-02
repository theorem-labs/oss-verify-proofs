(*                      (for       ,         R3.4 /     /     /    ): PROOF of the shared site zinl_mallocO_r2
   (statement                                 md5         , by          ; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_mallocO_r2, unchanged). r2          PLAIN pin            
           , lps          
   Route: the 11-15 proof D17b/DP/Sp/P_zinlO.v l.106-154 (zinl_mallocO, w2 plain-tactic source), same steps. The 11-15
   Section hypothesis MALLOC : rmalloc_stmt (P_zinlO.v l.75) is the statement's first premise. The monadic helpers
   implM_prefix / implM_getD / implM_modify_ret are the built DP/Sp/PSpMD's (the statement imports it).
   The machine walk is tramp_alloc_raw_malloc+0x0 (j malloc) on the r2 plain image (DPImg), then MALLOC. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** 11-15 P_zinlO.v l.95-154 (zinl_mallocO), its Section hypothesis MALLOC as the statement's premise *)
Theorem zinl_mallocO_r2_proof {rc : runConstT} : zinl_mallocO_r2_stmt.
Proof.
  unfold zinl_mallocO_r2_stmt. intros MALLOC.
  intros until x31. intros HP AUX SPB B47 ST CEIL LO ERR MI NR LV0 LOK.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold ZINL_STACK_P, RMALLOC_STACK in LO. unfold RERRNO in ERR. unfold wz.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
  change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
  change (DSL_ARENA_HDR DslZlib.Lz) with 16%N. unfold P_RAW_MALLOC.
  (* the monadic head: getD, then the two cap tests, both passed *)
  apply implM_getD. cbv beta zeta.
  destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
  { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
  destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK'].
  { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
  cbv beta iota zeta.
  (* tramp_alloc_raw_malloc: j malloc *)
  apply implM_prefix. zstep. apply evt_done.
  replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
  eapply implMD_bind with (Q1 := fun p s' ms' =>
      rmalloc_post x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc st LB (16 + n) lo B m (fst p) s' ms'
      /\ snd p = d).
  { eapply implMD_liftP.
    - unfold rmalloc_stmt in MALLOC.
      eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB (16 + n) lo B errv);
        rewrite ?(unsigned_lit sp) by lia.
      + exact HP.
      + exact AUX.
      + lia.
      + exact ST.
      + exact CEIL.
      + unfold RMALLOC_STACK. lia.
      + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace ((addr! (AddrP.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrP.d_builtin_tls + 0x24)) by reflexivity. exact ERR.
      + exact MI.
      + reflexivity.
      + reflexivity.
      + lia.
    - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
  cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
  destruct r as [p|]; [| apply implMD_unr].
  destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
  destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
  rewrite ?(unsigned_lit sp) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
  replace ((addr! (AddrP.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrP.d_builtin_tls + 0x24)) in ERR2 by reflexivity.
  apply implM_modify_ret. apply evt_done.
  unfold zinl_mal_postO. exists t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, m2, errv2, p, A.
  split; [reflexivity|]. split; [reflexivity|].
  unfold zinl_malP, RERRNO.
  split; [exact MI2|]. split; [exact ST2|]. split; [exact ERR2|]. split; [exact AUX2|]. split; [exact HPR|].
  split; [exact FAE|]. split; [exact SOE|]. split; [exact BR|]. split; [exact HEAP2|]. exists junkb. exact BLK.
Qed.

Print Assumptions zinl_mallocO_r2_proof.
