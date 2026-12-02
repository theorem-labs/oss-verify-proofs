(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZSeqSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiResetU ZiReset2Rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem ZiApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiSyncLemP ZiSyncFinP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiSyncLemU ZiSyncFinU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Local Ltac hidec H := let T := type of H in change (hide T) in H.

Section SyncTailU.
  Context {rc : runConstT}.

  

  Lemma sync_tail14U : forall (Q : machine_state -> Prop) (m3 : mem) (L : N -> option block) (HA : Z -> option Z)
      (pv S W h lo fl : Z) (z3 : zstrm) (st3 : inflate_state) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s2w s4w : word) (junk : list byte),
    ZiRepU.srep_inf_at m3 L HA pv z3 st3 S W h ->
    mem_inv psegsUS m3 -> stk psegsUS m3 lo (bv_unsigned sp + -64) ->
    rw_cells psegsUS m3 (bv_unsigned sp + -64) [CB 16 junk; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
    S + 7176 <= bv_unsigned sp + -64 -> (pv + 112 <= bv_unsigned sp + -64 \/ bv_unsigned sp <= pv) ->
    (is_wbits st3 = 0 -> W = 0) ->
    -2^31 <= fl < 2^31 ->
    (forall (mF : mem) (ms' : machine_state),
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (ret_pc ra) fc None mF (seg_rom psegsUS) ->
       munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
       wmono psegsUS m3 mF -> mem_inv psegsUS mF -> stk psegsUS mF lo (bv_unsigned sp) ->
       ZiRepU.srep_inf_at mF L HA pv
         (ZIface.zs_set_total_in (bv_unsigned s2w) (ZIface.zs_set_total_out (bv_unsigned s4w) z3))
         (ZiSyncFinP.sync14_fin fl st3) S W h ->
       Q ms') ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x28c))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2
               (Z_to_bv 64 pv) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
               s2w (Z_to_bv 64 fl) s4w s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x28c))) fc None m3 (seg_rom psegsUS)).
  Proof.
    intros Q m3 L HA pv S W h lo fl z3 st3 FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s2w s4w junk SAt MI ST FRc ATL LOSP SF PVF WZ FLR K.
    pose proof (@ATOP_lo rc) as AL.
    pose proof SAt as (ZS & _ & SC & _ & _ & RG & _ & WRb & APt & IV).
    destruct WRb as (WRS & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS.
    pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI.
    pose proof ZS as (_ & _ & _ & _ & TIN3 & TOUT3 & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
    destruct APt as (APS & APW). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
     
    pose proof (IS6.is6_mode _ _ _ _ SC) as CMD. pose proof (IS6.is6_flags _ _ _ _ SC) as CFL.
    pose proof (IS6.is6_wrap _ _ _ _ SC) as CWR. pose proof (IS6.is6_wbits _ _ _ _ SC) as CWB.
    pose proof (IS6.is6_window _ _ _ _ SC) as CWN.
    cbn [is_mode is_flags is_wrap is_wbits iset_head ISLayout.q_window] in CMD, CFL, CWR, CWB, CWN.
    assert (MDC : rw_cells psegsUS m3 (S + 8) [C4 (Z_to_bv 64 (is_mode st3))]) by (eapply ZiUpdU.cell_rw_C4; [exact CMD| exact WRS| lia| lia]).
    assert (FLC : rw_cells psegsUS m3 (S + 28) [C4 (Z_to_bv 64 (is_flags st3))]) by (eapply ZiUpdU.cell_rw_C4; [exact CFL| exact WRS| lia| lia]).
    assert (WRC : rw_cells psegsUS m3 (S + 16) [C4 (Z_to_bv 64 (is_wrap st3))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    assert (WBC : rw_cells psegsUS m3 (S + 68) [C4 (Z_to_bv 64 (is_wbits st3))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWB| exact WRS| lia| lia]).
    assert (WNC : rw_cells psegsUS m3 (S + 88) [C8 (Z_to_bv 64 W)]) by (eapply ZiUpdU.cell_rw_C8; [exact CWN| exact WRS| lia| lia]).
    assert (RWR : -2^31 <= is_wrap st3 < 2^31) by (unfold ZiRepU.isk_ranges in RG; tauto).
    assert (RWB : 0 <= is_wbits st3 < 2^32) by (unfold ZiRepU.isk_ranges in RG; tauto).
    assert (KW : W <> 0 -> is_wbits st3 <> 0) by (intros WNZ W0; exact (WNZ (WZ W0))).
    pose proof (bv_unsigned_in_range _ s2w) as R3. change (bv_modulus 64) with (2^64) in R3.
    pose proof (bv_unsigned_in_range _ s4w) as R5. change (bv_modulus 64) with (2^64) in R5.
    clear CMD CFL CWR CWB CWN SC ZS RG IV WRS.
    assert (SAth : hide (ZiRepU.srep_inf_at m3 L HA pv z3 st3 S W h)) by exact SAt. clear SAt.
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3) as MU.
    pose proof (wmono_refl psegsUS m3) as WM.
     
    zstep. zstep. zstep. zstep.
     
    match goal with |- evt ?sg ?Q0 (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (BODY4 : forall a0v : word, bv_unsigned a0v mod 2^32 = ZiSyncFinP.sync14_w fl st3 mod 2^32 ->
                evt sg Q0 (MS (bvmap_set (10%bv : reg) a0v R) FF (Z_to_bv 64 (addr! (AddrUS.f_inflateSync + 0x2b8))) fcc rv mm ro))
    end.
    { intros a0v EA. hidec EA.
       
      zstep. zstep. zstep. if_cases KB; zify_cond KB.
      -  
        assert (KB0 : is_wbits st3 <> 0) by (intros E; apply KB; apply (proj2 (ZiSyncLemP.sx32_u0 _ RWB)); exact E).
        assert (E15 : ZiSyncLemP.w15 (is_wbits st3) = is_wbits st3)
          by (unfold ZiSyncLemP.w15; rewrite (proj2 (Z.eqb_neq _ _) KB0); reflexivity).
        rewrite <- E15 in WBC.
        zstep. zstep. zstep. zstep.
        match type of MU with munch _ _ ?mm => first [is_var mm | set (mF := mm) in *] end.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FRc ST (bv_unsigned sp). zstep. zstep.
        apply evt_done.
        unfold hide in EA, SAth.
        eapply K; [reflexivity| exact MU| exact WM| exact MI| exact ST|].
        rewrite <- (Z_to_bv_bv_unsigned s2w) in TIN3. rewrite <- (Z_to_bv_bv_unsigned s4w) in TOUT3.
        eapply (srep_at_finU m3 _ L HA pv z3 st3 S W h fl (bv_unsigned s2w) (bv_unsigned s4w) a0v SAth MU WM KW FLR R3 R5 EA);
          eassumption.
      -  
        assert (KB0 : is_wbits st3 = 0) by exact (proj1 (ZiSyncLemP.sx32_u0 _ RWB) KB).
        pose proof (WZ KB0) as W00.
        zstep. zstep. if_cases KN; zify_cond KN.
        all: try (exfalso; apply KN; rewrite W00; reflexivity).
        zstep. zstep.
        assert (E15 : ZiSyncLemP.w15 (is_wbits st3) = 15) by (unfold ZiSyncLemP.w15; rewrite KB0; reflexivity).
        rewrite <- E15 in WBC.
         
        zstep. zstep. zstep. zstep.
        match type of MU with munch _ _ ?mm => first [is_var mm | set (mF := mm) in *] end.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FRc ST (bv_unsigned sp). zstep. zstep.
        apply evt_done.
        unfold hide in EA, SAth.
        eapply K; [reflexivity| exact MU| exact WM| exact MI| exact ST|].
        rewrite <- (Z_to_bv_bv_unsigned s2w) in TIN3. rewrite <- (Z_to_bv_bv_unsigned s4w) in TOUT3.
        eapply (srep_at_finU m3 _ L HA pv z3 st3 S W h fl (bv_unsigned s2w) (bv_unsigned s4w) a0v SAth MU WM KW FLR R3 R5 EA);
          eassumption. }
     
    zstep. if_cases KF; zify_cond KF.
    -  
      zstep. eapply BODY4. unfold ZiSyncFinP.sync14_w. rewrite (ZiSyncLemP.flags_m1 fl FLR KF). reflexivity.
    -  
      zstep. rewrite (Stdio_pure.sx32_small (is_wrap st3)) by lia. zstep. zstep. eapply BODY4.
      assert (FLn : fl <> -1) by (intros E; apply KF; rewrite E; reflexivity).
      unfold ZiSyncFinP.sync14_w. rewrite (proj2 (Z.eqb_neq _ _) FLn). apply ZiSyncLemP.and5_mod.
  Qed.
End SyncTailU.
