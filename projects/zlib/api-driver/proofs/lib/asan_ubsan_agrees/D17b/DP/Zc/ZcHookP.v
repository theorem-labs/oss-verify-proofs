(** *                zlib's zcfree on the plain image, in HookRawP's raw zfree form (unit-d; the P twin of
    DU/Zc/ZcHookU.zc_zfree_raw, for deflateEnd / inflateEnd at the zc hook kind on P).
    zcfree(opaque, ptr) (2 insns): mv a0,a1; j free. One [raw_free p] of the block at ptr (zc blocks have no header).
    The form is HookRawP.zfree_hook_raw's at f_zcfree with a1 = A. Section P proves it from free's contract (a Section
    hypothesis, as HookRawPProof); Section Discharge instantiates it. Every address is the table's (AddrP), qualified. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof.   (* implM_prefix' *)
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
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
      implM psegs (raw_free p) st
        (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR (ret_pc ra) fc None m' (seg_rom psegs)
           /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
           /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
           /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrP.f_zcfree) fc None m (seg_rom psegs)).
End ZcHookP.

Section P.
  Context {rc : runConstT}.
  (** free's contract at the table's entry (HookRawPProof's FREE') *)
  Hypothesis FREE' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (p : bptr) (A n lo B : Z) (errv : word),
    RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP -> a0 = Z_to_bv 64 A ->
    implM psegs (raw_free p) s (rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB p lo B errv m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrP.f_free) fc None m (seg_rom psegs)).

  (** ** zcfree: mv a0,a1; j free *)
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

  Theorem zc_zfree_raw_ok : zc_zfree_raw.
  Proof. apply zc_zfree_raw_proof. intros. unfold rfree_stmt in FREE. eapply FREE; eassumption. Qed.
End Discharge.
