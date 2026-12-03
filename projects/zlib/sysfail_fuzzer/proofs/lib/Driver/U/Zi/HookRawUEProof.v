(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU HookRawUProof HookRawUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AllocationScheduleWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
                                                                                                                    
                                                                 
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Section PE.
  Context {rc : runConstT}.
                                                                                     
  Hypothesis MALLOCE' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocTree.mem) (s : PState) (LB : list block) (n lo B : Z) (errv : word),
    RHEAP s LB m -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells psegsUS m (errno_addr tp) [C4 errv] -> mem_inv psegsUS m -> tp = Z_to_bv 64 RATP ->
    a0 = Z_to_bv 64 n -> 0 <= n < 2^32 ->
    implM psegsUS (raw_malloc n) s (rmalloc_post_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m errv)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_malloc) fc None m (seg_rom psegsUS)).

  Theorem zalloc_hook_grantedE_proof : zalloc_hook_grantedE.
  Proof.
    unfold zalloc_hook_grantedE. intros until errv. intros PRE HI HS HN BIT NBU.
    destruct PRE as (HP & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG).
    apply implM_prefix'.
    unfold HOOK_STACK_U in LOSP.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AddrUS.d_fa_n, AddrUS.d_fa_n + 4)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (fa_n_cell mm) as [fan FAN] end.
    zstep. zstep. zstep.
    zstep.                           
    eapply evt_cut.
    { eapply DENY; [exact AR | exact NC | exact EL | exact EXT | exact SCH | lia | apply sched_ext_ok; exact CFG | exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_fa_zalloc_hook + 0x2c))))
      with (Z_to_bv 64 (addr! (AddrUS.f_fa_zalloc_hook + 0x2c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    unfold PAEF_BLOCK in MUD, NCD.
    assert (ST2 : stk psegsUS mD lo (bv_unsigned sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (ERR2 : rw_cells psegsUS mD (addr! RERRNO) [C4 errv]) by (eapply rw_cells_transport; [exact ERR| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegsUS mD (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]) by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?A ?cs =>
      assert (EL2 : rw_cells psegsUS mD A cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?A ?cs =>
      assert (EXT2 : rw_cells psegsUS mD A cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| rewrite ?segUA11_cs_CB4096; cbn; lia]) end.
    pose proof (munch_app2 _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegsUS _ _ _ WM WMD) as WMA.
    match type of FR0 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegsUS mD A cs) by (eapply rw_cells_transport; [exact FR0| exact MUD| exact WMD| cbn; lia]) end.
    rewrite BIT. cbn [Z.b2z].
                                                                                                     
    zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !(mulhu32 size items) by lia.
    apply evt_done.
    set (RQ := req_fa items size).
    set (SP' := Z_to_bv 64 (bv_unsigned sp + -32)).
    assert (HQ : 0 <= RQ < 2^32) by (unfold RQ, req_fa; unfold HOOK_HDR in HN; nia).
    assert (USP : bv_unsigned SP' = bv_unsigned sp - 32) by (unfold SP'; rewrite unsigned_lit by lia; lia).
                                                                            
    assert (HPD : RHEAP st LB mD).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUA| exact WMA|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
      constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
      constructor; [cbn [fst snd]; right; left; lia| constructor]. }
    assert (AUXD : rauxv_ok mD ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MUA| exact WMA|]. unfold RAUXV_CELL. cbn [app fst snd].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    eapply implM_mono.
    { eapply (MALLOCE' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB RQ lo ab errv).
      + exact HPD.
      + exact AUXD.
      + lia.
      + rewrite USP. exact ST2.
      + exact ATL.
      + rewrite USP. unfold RMALLOC_STACK. lia.
      + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR2.
      + exact MID.
      + exact TP.
      + unfold RQ, req_fa. f_equal. lia.
      + exact HQ. }
    cbv beta. intros r s' ms' PO. destruct r as [q|]; [| exact I].
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2 & errv2
                    & EMS & MI2 & ST3 & ERR3 & AUX2 & HPR & FAE & SOE & RR & EKE & MOE).
                                                                                                       
    assert (EQe : errv2 = errv) by (cbn [rmalloc_errno_e] in EKE; destruct EKE as [E| [U _]]; [exact E| exfalso; exact (NBU U)]).
    destruct RR as (A & junk2 & EA0 & BR & HEAP2 & BLK & _).
    subst ms' a0m.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_fa_zalloc_hook + 0x4c)))) with (Z_to_bv 64 (addr! (AddrUS.f_fa_zalloc_hook + 0x4c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    rewrite USP in HPR. unfold SP' in *.
    match type of FR2 with rw_cells _ _ ?FA ?cs =>
      assert (FR3 : rw_cells psegsUS m2 FA cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact FR2| left; lia]) end.
    rewrite USP in ST3.
                                                                                                               
    assert (ERR3' : rw_cells psegsUS m2 (addr! RERRNO) [C4 errv2]).
    { rewrite TP in ERR3. unfold errno_addr in ERR3. rewrite unsigned_lit in ERR3 by (unfold RATP; lia).
      unfold RATP in ERR3. exact ERR3. }
    clear ERR3.
    assert (AR3 : rw_cells psegsUS m2 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
      by (eapply rheap_pres_rw_cells; [exact HPR| exact AR2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]).
    match type of NCD with rw_cells _ _ ?X ?cs => assert (NC3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact NCD| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EL2 with rw_cells _ _ ?X ?cs => assert (EL3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EL2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EXT2 with rw_cells _ _ ?X ?cs => assert (EXT3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EXT2| rewrite ?segUA11_cs_CB4096; right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    pose proof (munch_refl [(A, A + 8)] m2) as MU2. pose proof (wmono_refl psegsUS m2) as WM2.
                                                             
    zstep. br_f Br. clear Br. zstep. zstep. rewrite (land15_mod16 A) by lia. br_f G1. clear G1.
    apply rw_cells_split_CB with (k := 8%nat) in BLK; [| unfold RQ, req_fa in *; lia].
    destruct BLK as [HDR BODY].
    assert (RQ32 : 32 <= RQ) by (unfold RQ, req_fa; nia).
                                                               
    assert (IS0 : 0 <= items * size) by nia.
    apply rw_cells_split_CB with (k := 24%nat) in BODY; [| unfold RQ, req_fa in *; lia].
    destruct BODY as [_ BODY].
    replace (A + Z.of_nat 8 + Z.of_nat 24) with (A + 32) in BODY by lia.
    replace (Z.to_nat RQ - 8 - 24)%nat with (Z.to_nat (items * size)) in BODY by (unfold RQ, req_fa; lia).
    zstep. zstep.                                            
                                                                           
    zstep. br_f G2. clear G2. zstep.
    zstep. zstep. zstep. release_frame FR3 ST3 (bv_unsigned sp). zstep.
    zstep.
    apply evt_done.
    do 17 eexists. exists A.
    split; [reflexivity|].
    split; [exact (MOE NBU)|].
    split; [exact FRM|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q, A, RQ).
      split; [left; reflexivity| cbn; lia]. }
    split; [exact SOE|].
    split; [rewrite Z.mul_comm; exact HDR|].
    split; [eexists; unfold HOOK_HDR; exact BODY|].
    split.
    { unfold aef_cells, dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
    split; [exact MI2|]. split; [exact ST3|]. split; [unfold RERRNO; rewrite <- EQe; exact ERR3'|].
    split.
    { eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor]. }
    eapply rpres_trans.
    { eapply rpres_of_munch; [exact MUA| exact WMA|].
      intros a Ha HC HX. unfold hook_X, PAEF_BLOCK in HX.
      cbn [outside app].
      destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
      - lia.
      - lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    eapply rpres_trans.
    { intros a Ha HC HX. apply HPR; [exact Ha|].
      destruct HC as [HSP|[HIM|HB]]; [left; lia| right; left; exact HIM| right; right; exact HB]. }
    eapply rpres_of_munch; [exact MU2| exact WM2|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I].
    destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
    + lia.
    + lia.
    + pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP2) as ND. cbn in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
      assert (NE : blk_id (q, A, RQ) <> blk_id b).
      { intros E0. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E0| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP2 (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn in DJ. lia.
  Qed.
End PE.

                                                             
Section DischargeE.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt_e.

  Theorem zalloc_hook_grantedE_ok : zalloc_hook_grantedE.
  Proof. apply zalloc_hook_grantedE_proof. intros. unfold rmalloc_stmt_e in MALLOC. eapply MALLOC; eassumption. Qed.
End DischargeE.
