(*                  , zlib 1.4: the plain image's inflateSync AFTER its call of inflateReset returned
   (inflateSync + 0x204 .. the ret;                P inflateSync), as one evt lemma generic in the post, so
   DP/Zi/ZiSyncP's found path takes it under ZcLift.zliftD_seq and both texts build side by side.
   The code: sd s3,16(s0) total_in ; sd s5,40(s0) total_out ; li a0,-1 ; sw s4,28(s1) flags ; beq s4,a0 ->
   li a0,0 | lw a0,16(s1) ; and a0,a0,-5 ; then lw a1,68(s1) wbits ; sw a0,16(s1) wrap ; bnez a1 -> | ld a1,88(s1)
   window ; beqz a1 -> (the zfree call between is dead: wbits = 0 has no window) ; li a0,15 ; sw a0,68(s1) ; then
   li a1,0 ; sw s2,8(s1) TYPE ; the epilogue (seven ld, add sp,sp,64, mv a0,a1, ret). NEW. *)
(*                      (      G10, r2): decimal addresses: 3 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 3 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* bf / bt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU ZiReset2Rep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiSyncLemP ZiSyncFinP.

(** hide a hypothesis from the stepper's side conditions (lia splits on every mod in context) *)
Local Ltac hidec H := let T := type of H in change (hide T) in H.

Section SyncTail.
  Context {rc : runConstT}.

  (** From the reset's return (pc = inflateSync + 0x204, sp 64 under the caller's, s0 = strm, s1 = state, s2 = TYPE,
      s3 = the searched total_in, s4 = the old flags, s5 = the old total_out; the caller's ra, s0 .. s5 in the frame)
      to the ret. [K] is what holds there: the memory after the six stores represents (sync14_fin fl st3) with the
      two totals put back; a0 = a1 = 0 (Z_OK); every other register is the entry's *)
  Lemma sync_tail14 : forall (Q : machine_state -> Prop) (m3 : mem) (L : N -> option block) (HA : Z -> option Z)
      (pv S W h lo fl : Z) (z3 : zstrm) (st3 : inflate_state) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s3w s5w : word) (junk : list byte),
    ZiRepP.srep_inf_at m3 L HA pv z3 st3 S W h ->
    mem_inv psegs m3 -> stk psegs m3 lo (bv_unsigned sp + -64) ->
    rw_cells psegs m3 (bv_unsigned sp + -64) [CB 8 junk; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
    S + 7176 <= bv_unsigned sp + -64 -> (pv + 112 <= bv_unsigned sp + -64 \/ bv_unsigned sp <= pv) ->
    (is_wbits st3 = 0 -> W = 0) ->
    -2^31 <= fl < 2^31 ->
    (forall (mF : mem) (ms' : machine_state),
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (ret_pc ra) fc None mF (seg_rom psegs) ->
       munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
       wmono psegs m3 mF -> mem_inv psegs mF -> stk psegs mF lo (bv_unsigned sp) ->
       ZiRepP.srep_inf_at mF L HA pv
         (ZIface.zs_set_total_in (bv_unsigned s3w) (ZIface.zs_set_total_out (bv_unsigned s5w) z3)) (sync14_fin fl st3) S W h ->
       Q ms') ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x204)%Z))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S)
               a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 16191) s3w (Z_to_bv 64 fl) s5w s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x204)%Z))) fc None m3 (seg_rom psegs)).
  Proof.
    intros Q m3 L HA pv S W h lo fl z3 st3 FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s3w s5w junk SAt MI ST FRc ATL LOSP SF PVF WZ FLR K.
    pose proof (@ATOP_lo rc) as AL.
    pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & APt & IV).
    destruct WRb as (WRS & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in WRS.
    pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
    pose proof ZS as (_ & _ & _ & _ & TIN3 & TOUT3 & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
    destruct APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
    (* the struct's cells the tail reads and writes *)
    pose proof (IS6P.is6_mode _ _ _ _ SC) as CMD. pose proof (IS6P.is6_flags _ _ _ _ SC) as CFL.
    pose proof (IS6P.is6_wrap _ _ _ _ SC) as CWR. pose proof (IS6P.is6_wbits _ _ _ _ SC) as CWB.
    pose proof (IS6P.is6_window _ _ _ _ SC) as CWN.
    cbn [is_mode is_flags is_wrap is_wbits iset_head ISLayout.q_window] in CMD, CFL, CWR, CWB, CWN.
    assert (MDC : rw_cells psegs m3 (S + 8) [C4 (Z_to_bv 64 (is_mode st3))]) by (eapply ZiKillP.cell_rw_C4; [exact CMD| exact WRS| lia| lia]).
    assert (FLC : rw_cells psegs m3 (S + 28) [C4 (Z_to_bv 64 (is_flags st3))]) by (eapply ZiKillP.cell_rw_C4; [exact CFL| exact WRS| lia| lia]).
    assert (WRC : rw_cells psegs m3 (S + 16) [C4 (Z_to_bv 64 (is_wrap st3))]) by (eapply ZiKillP.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    assert (WBC : rw_cells psegs m3 (S + 68) [C4 (Z_to_bv 64 (is_wbits st3))]) by (eapply ZiKillP.cell_rw_C4; [exact CWB| exact WRS| lia| lia]).
    assert (WNC : rw_cells psegs m3 (S + 88) [C8 (Z_to_bv 64 W)]) by (eapply ZiKillP.cell_rw_C8; [exact CWN| exact WRS| lia| lia]).
    assert (RWR : -2^31 <= is_wrap st3 < 2^31) by (unfold ZiRepP.isk_ranges in RG; tauto).
    assert (RWB : 0 <= is_wbits st3 < 2^32) by (unfold ZiRepP.isk_ranges in RG; tauto).
    assert (KW : W <> 0 -> is_wbits st3 <> 0) by (intros WNZ W0; exact (WNZ (WZ W0))).
    pose proof (bv_unsigned_in_range _ s3w) as R3. change (bv_modulus 64) with (2^64) in R3.
    pose proof (bv_unsigned_in_range _ s5w) as R5. change (bv_modulus 64) with (2^64) in R5.
    clear CMD CFL CWR CWB CWN SC ZS RG IV WRS.
    assert (SAth : hide (ZiRepP.srep_inf_at m3 L HA pv z3 st3 S W h)) by exact SAt. clear SAt.
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3) as MU.
    pose proof (wmono_refl psegs m3) as WM.
    (* sd s3,16(s0) total_in ; sd s5,40(s0) total_out ; li a0,-1 ; sw s4,28(s1) flags *)
    zstep. zstep. zstep. zstep.
    (* both arms of the flags test meet at +0x230 with the new wrap in a0 (only its low 32 bits are stored) *)
    match goal with |- evt ?sg ?Q0 (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (BODY4 : forall a0v : word, bv_unsigned a0v mod 2^32 = sync14_w fl st3 mod 2^32 ->
                evt sg Q0 (MS (bvmap_set (10%bv : reg) a0v R) FF (Z_to_bv 64 (symaddr ((SymR2P.s_inflateSync + 0x230)%Z))) fcc rv mm ro))
    end.
    { intros a0v EA. hidec EA.
      (* lw a1,68(s1) wbits ; sw a0,16(s1) wrap ; bnez a1 *)
      zstep. zstep. zstep. if_cases KB; zify_cond KB.
      - (* wbits <> 0: li a1,0 ; sw s2,8(s1) TYPE *)
        assert (KB0 : is_wbits st3 <> 0) by (intros E; apply KB; apply (proj2 (sx32_u0 _ RWB)); exact E).
        assert (E15 : w15 (is_wbits st3) = is_wbits st3) by (unfold w15; rewrite (proj2 (Z.eqb_neq _ _) KB0); reflexivity).
        rewrite <- E15 in WBC.
        zstep. zstep.
        match type of MU with munch _ _ ?mm => first [is_var mm | set (mF := mm) in *] end.
        (* ld ra,56(sp) ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; ld s5 ; add sp,sp,64 ; mv a0,a1 ; ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FRc ST (bv_unsigned sp). zstep. zstep. zstep.
        apply evt_done.
        unfold hide in EA, SAth.
        eapply K; [reflexivity| exact MU| exact WM| exact MI| exact ST|].
        rewrite <- (Z_to_bv_bv_unsigned s3w) in TIN3. rewrite <- (Z_to_bv_bv_unsigned s5w) in TOUT3.
        eapply (srep_at_fin m3 _ L HA pv z3 st3 S W h fl (bv_unsigned s3w) (bv_unsigned s5w) a0v SAth MU WM KW FLR R3 R5 EA);
          eassumption.
      - (* ld a1,88(s1) window ; beqz a1 (taken: no window) ; li a0,15 ; sw a0,68(s1) *)
        assert (KB0 : is_wbits st3 = 0) by exact (proj1 (sx32_u0 _ RWB) KB).
        pose proof (WZ KB0) as W00.
        zstep. zstep. if_cases KN; zify_cond KN.
        all: try (exfalso; apply KN; rewrite W00; reflexivity).
        zstep. zstep.
        assert (E15 : w15 (is_wbits st3) = 15) by (unfold w15; rewrite KB0; reflexivity).
        rewrite <- E15 in WBC.
        (* li a1,0 ; sw s2,8(s1) TYPE *)
        zstep. zstep.
        match type of MU with munch _ _ ?mm => first [is_var mm | set (mF := mm) in *] end.
        (* ld ra,56(sp) ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; ld s5 ; add sp,sp,64 ; mv a0,a1 ; ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FRc ST (bv_unsigned sp). zstep. zstep. zstep.
        apply evt_done.
        unfold hide in EA, SAth.
        eapply K; [reflexivity| exact MU| exact WM| exact MI| exact ST|].
        rewrite <- (Z_to_bv_bv_unsigned s3w) in TIN3. rewrite <- (Z_to_bv_bv_unsigned s5w) in TOUT3.
        eapply (srep_at_fin m3 _ L HA pv z3 st3 S W h fl (bv_unsigned s3w) (bv_unsigned s5w) a0v SAth MU WM KW FLR R3 R5 EA);
          eassumption. }
    (* beq s4,a0 *)
    zstep. if_cases KF; zify_cond KF.
    - (* flags = -1: li a0,0 *)
      zstep. eapply BODY4. unfold sync14_w. rewrite (flags_m1 fl FLR KF). reflexivity.
    - (* lw a0,16(s1) wrap ; and a0,a0,-5 ; j *)
      zstep. rewrite (Stdio_pure.sx32_small (is_wrap st3)) by lia. zstep. zstep. eapply BODY4.
      assert (FLn : fl <> -1) by (intros E; apply KF; rewrite E; reflexivity).
      unfold sync14_w. rewrite (proj2 (Z.eqb_neq _ _) FLn). apply and5_mod.
  Qed.
End SyncTail.
