(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzWrite_m GzRunFacts GzWriteRunPf GzMallocCalleeS GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzOpenS ZliftSKitP GzWriteDS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzErrorRun GzPathS GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzWriteDS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initWalkSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzMallocCalleeP GzFreeCalleeP GzErrLocP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initKit2SP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Gz_initDir0SP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

Section GzInitProofP.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
   
  Hypothesis GZE : @GzErrLocP.loc_error_stmtD rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
                     CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC str_out GzWriteDS.GZERROR_DEPTH_P.
   
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres
                       CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                       CC.gzc_bmap GzRepsC.gz_defrepC AddrPS.f_deflateInit2_ ZdStmtDP.P_ZLIB_VERSION_STR
                       ZdStmtDP.ZD_STACK_P.

  Theorem gz_init_proofP_loc :
    @GzWriteDS.gz_init_stmtD rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
      CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    unfold GzWriteDS.gz_init_stmtD.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g lo B Ha0 HWH HSZ PRE.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof HWH as HWH0.
    destruct HWH as (HMD & Hrep & HHV & HWI & HHEAP).
    destruct HWI as (WW & HNX). pose proof WW as (WK & WX).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    unfold GW.gz_init_z, GzWrite_m.gz_init_m. cbv zeta.
    rewrite (GzWriteRunPf.land_2want (gz_want g)), (GzWriteRunPf.land_want (gz_want g)) by lia_c.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof (gzi_state_below st LB LBL m d p g HR Hrep HHEAP) as PB.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & HBF & HMD2 & HAP).
    pose proof (SysCellsP.sys_cells_wf psegsS AddrPS.d_fabsent m _ HSYS) as SWd.
    set (W := gz_want g) in *.
    pose (Q1 := fun (r : option (Prog.blk * (Z -> Z)) * DS) (s1' : PState) (ms1 : machine_state) =>
      exists m1 : mem,
        Frame.munch [(SP + -16, SP)] m m1 /\ Frame.wmono psegsS m m1 /\ mem_inv psegsS m1
        /\ stk psegsS m1 lo (SP + -16) /\ rw_cells psegsS m1 (SP + -16) [C8 s0; C8 ra]
        /\ exists (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m2 : mem)
                  (LBL1 : list block) (aa : Z),
             ms1 = MS (mkR (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1 (wz aa) ua1 ua2 ua3 ua4 ua5 ua6 ua7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                      F1 (ret_pc (wz GI_20)) fc1 None m2 (seg_rom psegsS)
             /\ GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok (wz (SP + -16)) tp LB LBL (fun _ => False) lo m1 s1' (snd r) m2 LBL1
                  fc1 B
             /\ GzMallocCalleeS.malloc_res psegsS (2 * W) d LBL (fst r) aa (snd r) LBL1 m2).
    refine (GLS.gzl_seq raw_malloc raw_free psegsS (option (Prog.blk * (Z -> Z))) (Z * gzst) ZHooksD.G0
              (fun hk => ZHooksS.gh_malloc hk (2 * W)) _ d 1 1 6 6 (gz_blks g)
              (fun ri kept => match ri with None => kept = gz_blks g | Some (bi, _) => kept = gz_blks g ++ [bi] end)
              (fun ri => match ri with None => gz_blks g | Some (bi, _) => gz_blks g ++ [bi] end)
              (fun _ => GzWriteRun.wrel g) st Q1 _ _ SWd _ _ _ _ _).
    -  
      apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
        split; apply Z.leb_le; lia_c | reflexivity | intros t; reflexivity].
    -  
      destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0). pose proof WX as (XA & XB & XC).
      intros [[bi fi]|] kept HK; cbv beta iota.
      2: { apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_refl]. }
      unfold W. destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
      2: {
        apply Z.eqb_neq in D0. apply GzRunFacts.gz_runL_ret; [lia | lia |].
        unfold GzWriteRun.wrel. cbn [snd].
        split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
        - split; [|split].
          + unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
            split; [exact WMD|]. split; [lia_c|]. split; [lia_c|]. split; [exact WDR|]. split; [exact WSK|].
            split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
            split; [intros H; lia_c|]. intros _. split; [reflexivity|].
            split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                    split; [apply GzWriteRunPf.zlen_fresh; lia_c | apply GzWriteRunPf.byte_list_fresh]|].
            split; [left; split; [exact AV0 | left; reflexivity]|].
            split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia_c.
          + exact XA.
          + split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
        - eapply Permutation_trans; [| apply Permutation_refl].
          exact (GzWriteRunPf.blks_set_in g bi _ IN0). }
      apply Z.eqb_eq in D0.
      eapply (GzWriteRunPf.gz_runL_bindN 1 1 5 5)
        with (R1 := fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                    | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
          split; apply Z.leb_le; lia_c | reflexivity | intros t; reflexivity]. }
      intros [[bo fo]|] kept2 HK2; subst kept2.
      2: {
        eapply (GzWriteRunPf.gz_runL_bindN 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
          [lia | lia | lia | |].
        - eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k Pk; exact Pk].
        - intros [] kept3 Pk. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact Pk]. }
      eapply (GzWriteRunPf.gz_runL_bindN 5 5 0 0);
        [lia | lia | lia | apply GzWriteRunPf.gz_runL_wit_t, GzWriteRunPf.dinit14_runL |].
      intros [od zr] kept4 (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
      cbv beta in EQI.
      destruct od as [ds|].
      + destruct DRL as (-> & RC & CK & GH & HD & DV).
        apply GzSizeInv.deflateInit2_14_wcfg in EQI. unfold GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi.
        rewrite RC, Z.eqb_refl.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        unfold GzWriteRun.wrel. cbn [snd].
        split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
        * split; [|split].
          -- unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
             split; [exact WMD|]. split; [lia_c|]. split; [lia_c|]. split; [exact WDR|]. split; [exact WSK|].
             split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
             split; [intros H; lia_c|]. intros _. split; [reflexivity|].
             split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                     split; [apply GzWriteRunPf.zlen_fresh; lia_c | apply GzWriteRunPf.byte_list_fresh]|].
             split; [left; split; [exact AV0 | left; reflexivity]|].
             split; [intros H; lia_c|]. intros _.
             exists bo, (GzWrite_m.fresh_bytes fo (gz_want g)), (ZIface.zr_strm zr), ds, 0.
             split; [reflexivity|]. split; [apply GzWriteRunPf.zlen_fresh; lia_c|].
             split; [apply GzWriteRunPf.byte_list_fresh|].
             split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|].
             split; [reflexivity|].
             split; [lia_c|]. split; [lia_c|]. split; [lia_c | lia_c].
          -- exact XA.
          -- split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
        * cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
          apply GzWriteRunPf.blks_set_in. exact IN0.
      + eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
          [lia | lia | lia | |].
        * eapply GzWriteRunPf.free_perm_runL; [| intros k Pk; exact Pk].
          eapply Permutation_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
        * intros [] kept1 P1.
          eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
            [lia | lia | lia | |].
          -- eapply GzWriteRunPf.free_perm_runL; [| intros k Pk; exact Pk].
             eapply Permutation_trans; [exact P1 | apply Permutation_sym, Permutation_cons_append].
          -- intros [] kept2 P2.
             apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2].
    -  
      intros ri.
      repeat (cbv beta iota zeta;
              first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                    | intros ?]
                    | GzWriteRunPf.lfr1 ]).
    -  
      pose (Pc := fun ms' : machine_state => exists m1 : mem,
          Frame.munch [(SP + -16, SP)] m m1 /\ Frame.wmono psegsS m m1 /\ mem_inv psegsS m1
          /\ stk psegsS m1 lo (SP + -16) /\ rw_cells psegsS m1 (SP + -16) [C8 s0; C8 ra]
          /\ ms' = MS (mkR (wz GI_20) (wz (SP + -16)) gp tp t0 t1 t2 (wz p) s1 (wz (2 * W)) a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz AddrPS.f_tramp_malloc) fc None m1 (seg_rom psegsS)).
      apply (implM_evt psegsS _ st Q1 Pc).
      + replace sp with (wz SP) by (unfold SP; apply Z_to_bv_bv_unsigned).
        pose proof (GK.gzk_cells_nth psegsS m p _ 8%nat Hc ltac:(cbn [gz_cells length]; lia)) as CW.
        cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CW.
        change (Z.of_nat 44) with 44 in CW.
        pose proof gzi_depths as (DI16 & DIM).
        apply (gi_pro _ SP lo p W m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 HMI HSTK ltac:(clear - HLOD DI16; lia) ltac:(clear - PB; lia) ltac:(clear - PB AH; lia)
                 ltac:(clear - W2 W8; lia) ltac:(left; clear - PB HATL; lia) CW).
        intros m1 MU1 WM1 MI1 ST1 FR1. apply evt_done. exists m1.
        split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FR1|].
        reflexivity.
      + intros ms' (m1 & MU1 & WM1 & MI1 & ST1 & FR1 & ->).
        pose proof gzi_depths as (DI16 & DIM).
        assert (HPRE1 : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                          CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK 1 m1 st d LB LBL
                          (wz GI_20) (wz (SP + -16)) tp fc lo B).
        { apply (GK.gzk_cpre_lower psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                   CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                   CC.gzc_rheap_frame CC.gzc_rauxv_frame CC.gzc_sched_frame CC.gzc_sched_below CC.gzc_prelro_frame
                   gzi_tls_below
                   GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D 16 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK 1 m m1 st d LB LBL
                   ra (wz GI_20) sp tp fc lo B).
          - lia.
          - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK; lia.
          - lia.
          - unfold GzWriteDS.GZINIT_TICKS_D; lia.
          - exact PRE.
          - intros x Hx. apply MU1. cbn [outside]. split; [unfold SP; clear - Hx; lia| exact I].
          - intros a Ha HP. apply (DrvAgree.magree_of_munch psegsS _ m m1 MU1 WM1 a Ha). cbn [outside].
            split; [unfold SP; clear - HP; lia| exact I].
          - exact WM1.
          - exact MI1.
          - exact ST1.
          - rewrite Zminus_mod, HSP16. reflexivity.
          - unfold GI_20. vm_compute. reflexivity. }
        eapply implM_mono.
        { exact (GzMallocCalleeP.malloc_spec_zSP (wz GI_20) (wz (SP + -16)) gp tp t0 t1 t2 (wz p) s1 (wz (2 * W))
                   a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL (2 * W) lo B
                   ltac:(rewrite unsigned_lit by (clear - W2 W8; lia); reflexivity) ltac:(lia_c) HPRE1). }
        intros [ri d1] s1' ms1 (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F1 & fc1 & m2
                                 & LBL1 & aa & EM & CP & MR).
        exists m1. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FR1|].
        exists u0, u1, u2, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F1, fc1, m2, LBL1, aa.
        split; [exact EM|]. split; [exact CP| exact MR].
    -  
      intros ri d1 s1' ms1 (m1 & MU1 & WM1 & MI1 & ST1 & FR1 & (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7
                                                              & u3 & u4 & u5 & u6 & F1 & fc1 & m2 & LBL1 & aa & EM & CP & MR)).
      cbn [fst snd] in CP, MR.
        pose proof gzi_depths as (DI16 & DIM).
        assert (CP0 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                        CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL (fun _ => False) lo m st d m1 LBL
                        fc B).
        { replace (SP + -16) with (bv_unsigned sp - 16) in MU1, ST1, FR1 by (unfold SP; lia).
          exact (GKF.gzk_post_push psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                   CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                   CC.gzc_rheap_frame CC.gzc_rheap_below CC.gzc_rauxv_frame CC.gzc_sched_frame CC.gzc_sched_below
                   CC.gzc_rpres_stk GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D 16 m st d LB LBL ra sp tp fc lo B
                   m1 [C8 s0; C8 ra] ltac:(lia_c) PRE MU1 WM1 MI1 ST1 FR1 eq_refl). }
        assert (NXF : forall a, SP + -16 <= a < SP -> ~ GC.gz_xsys AddrPS.d_fabsent CC.gzc_sched_fp tp a).
        { intros a Ha.
          eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := CC.gzc_sched_below) (k := 16)
            (D := GzWriteDS.GZINIT_DEPTH_P) (TICKS := GzWriteDS.GZINIT_TICKS_D); [lia| exact PRE| unfold SP in Ha; lia]. }
        assert (FR2 : rw_cells psegsS m2 (SP + -16) [C8 s0; C8 ra]).
        { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
            (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CP| rewrite unsigned_lit by (clear - SPR HATL HLOD DI16 AL; lia); reflexivity| | exact FR1].
          intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
          split; [intros []|]. apply NXF. lia. }
        pose proof (stk_of_rw_cells psegsS m2 (SP + -16) _ FR2) as S2.
        replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S2 by reflexivity.
        replace (SP + -16 + 16) with SP in S2 by lia_c.
         
        pose proof CP0 as ((_ & _ & _ & RH1 & _) & _).
        assert (K01 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                        rw_cells psegsS m A cs -> rw_cells psegsS m1 A cs).
        { intros A cs HI C. apply (rw_cells_agree psegsS m m1 A cs C WM1). intros a Ha. apply MU1. cbn [outside].
          destruct (HI a Ha) as (k & Hk & Hr). destruct (CC.gzc_rheap_below st (LB ++ LBL) m k HR Hk) as (B0 & B1 & B2).
          assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; lia_c).
          rewrite HWA. split; [lia_c| exact I]. }
        assert (K12 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                        rw_cells psegsS m1 A cs -> rw_cells psegsS m2 A cs).
        { intros A cs HI C.
          eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys) (GZ_RPRES_BLK := CC.gzc_rpres_blk);
            [exact CP| exact RH1| exact HTP| | exact C].
          intros a Ha. split; [exact (HI a Ha)| intros []]. }
        assert (IBS : forall x, p <= x < p + 248 -> GC.gz_in_blks (LB ++ LBL) x)
          by (intros x Hx; exact (gzi_fp_in_blks LB LBL m d p g x Hrep HHEAP (or_introl Hx))).
        assert (SZC : Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
          by reflexivity.
        assert (HB0 : gz_bufs g = false) by (unfold gz_bufs; rewrite HSZ; reflexivity).
        pose proof (K12 _ _ ltac:(intros a Ha; apply IBS; rewrite SZC in Ha; exact Ha)
                      (K01 _ _ ltac:(intros a Ha; apply IBS; rewrite SZC in Ha; exact Ha) Hc)) as Hc2.
        destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
        pose proof (gzi_rest_keep m m2 LB LBL (DState.d_blocks d) p g pa ma ia oa ia oa
                      (fun A cs HI C => K12 A cs (fun a Ha => proj1 (HI a Ha)) (K01 A cs (fun a Ha => proj1 (HI a Ha)) C))
                      Hrest HAP HB0 STR0 IN0 OUT0) as Hrest2.
      destruct ri as [[bi fi]|].
      +  
        cbv beta iota.
        destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
        *  
          exact (Gz_initDir0SP.gzi_dir0 str_out GZ_STR_OUT_RO GZE DINIT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st
                   d LB LBL p g lo B m1 m2 d1 s1' ms1 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 LBL1 aa bi fi
                   HWH0 HSZ (proj1 (Z.eqb_eq _ _) D0) PRE MU1 WM1 MI1 ST1 FR1 EM CP MR).
        *  
          destruct MR as (EB & k & junk & ELB1 & EKA & EKS & ED1 & CB2). subst LBL1.
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d1 s1' _ _)).
          apply implM_ret.
          assert (RP28 : ret_pc (wz GI_20) = wz GI_20).
          { apply ret_pc_even; unfold GI_20; [split|]; vm_compute; first [discriminate | reflexivity]. }
          rewrite RP28 in EM. subst ms1.
          pose proof CP as ((MI2 & ST2x & _ & RHk & _) & _). rewrite unsigned_lit in ST2x by lia_c.
          pose proof HRG as HRG'. unfold gz_ranges, gz_s32, gz_u32, gz_s64 in HRG'.
          destruct HRG' as (RHV & RPO & RMD & RFD & RSZ & RWT & RDI & _).
          pose proof (GK.gzk_cells_nth psegsS m2 p _ 9%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CIN.
          pose proof (GK.gzk_cells_nth psegsS m2 p _ 11%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CDR.
          pose proof (GK.gzk_cells_nth psegsS m2 p _ 8%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CWN.
          pose proof (GK.gzk_cells_nth psegsS m2 p _ 26%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CNI.
          pose proof (GK.gzk_cells_nth psegsS m2 p _ 7%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CSZ.
          cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CIN, CDR, CWN, CNI, CSZ.
          change (Z.of_nat 48) with 48 in CIN. change (Z.of_nat 64) with 64 in CDR. change (Z.of_nat 44) with 44 in CWN.
          change (Z.of_nat 136) with 136 in CNI. change (Z.of_nat 40) with 40 in CSZ. rewrite AV0 in CNI.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RHk
                        ltac:(apply in_or_app; right; left; reflexivity)) as (KA0 & _ & _ & KA1 & _).
          rewrite EKA in KA0, KA1.
          apply Z.eqb_neq in D0.
           
          apply (gi_m1ok _ p aa (gz_direct g) (wz ia) m2 F1 fc1 (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 s1
                   ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                   ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) MI2 CIN CDR).
          intros m3 MU3 WM3 MI3 C3in C3dr.
          assert (K23 : forall A cs, rw_cells psegsS m2 A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                          (A + Z.of_nat (cells_size cs) <= p + 48 \/ p + 56 <= A) -> rw_cells psegsS m3 A cs).
          { intros A cs C HA HB HD. apply (rw_cells_agree psegsS m2 m3 A cs C WM3). intros a Ha.
            apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha HA HB PB AH; lia).
            split; [clear - Ha HD; lia| exact I]. }
          apply (gi_dir1 _ (gz_direct g) m3 F1 fc1 (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1
                   ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ltac:(lia_c) D0).
           
          apply (gi_set _ p W (wz (gz_size g)) (wz ni) m3 F1 fc1 (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 s1
                   (wz (gz_direct g)) ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                   ltac:(first [solve [clear - PB AH W2 W8 RSZ RWT RDI; lia] | lia_c])
                   ltac:(first [solve [clear - PB AH W2 W8 RSZ RWT RDI; lia] | lia_c])
                   ltac:(first [solve [clear - PB AH W2 W8 RSZ RWT RDI; lia] | lia_c]) MI3
                   (K23 _ _ CWN ltac:(clear - PB; lia) ltac:(cbn; clear; lia) ltac:(left; cbn; clear; lia))
                   (K23 _ _ CSZ ltac:(clear - PB; lia) ltac:(cbn; clear; lia) ltac:(left; cbn; clear; lia))
                   (K23 _ _ CNI ltac:(clear - PB; lia) ltac:(cbn; clear; lia) ltac:(right; clear; lia))).
          intros m4 MU4 WM4 MI4 C4sz C4ni.
          assert (FR4 : rw_cells psegsS m4 (SP + -16) [C8 s0; C8 ra]).
          { assert (FR3 : rw_cells psegsS m3 (SP + -16) [C8 s0; C8 ra]).
            { apply (rw_cells_agree psegsS m2 m3 _ _ FR2 WM3). intros a Ha.
              replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
              apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
            apply (rw_cells_agree psegsS m3 m4 _ _ FR3 WM4). intros a Ha.
            replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
            apply MU4. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| split; [lia_c| exact I]]. }
          assert (ST4c : stk psegsS m4 lo (SP + -16)).
          { apply (Frame.stk_transport_disjoint psegsS [(p + 40, p + 44); (p + 136, p + 144)] m3 m4 lo (SP + -16));
              [| exact MU4| exact WM4| cbn [disjoint_from fst snd]; split; [right; lia_c| split; [right; lia_c| exact I]]].
            apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo (SP + -16) ST2x MU3 WM3).
            cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
          apply (gi_epi40 _ SP lo ra s0 m4 F1 fc1 (wz GI_20) gp tp u0 u1 u2 (wz p) s1 (wz 0) (wz W) ua2
                   ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 MI4 ST4c ltac:(lia_c) FR4).
          intros ST4. apply evt_done.
          replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
          assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
          { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n DState.sd_t DState.sd_blocks].
            rewrite GzMallocCalleeP.m32_smallP; [reflexivity|]. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia. }
          assert (CP1 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL (fun a => False \/ False) lo m
                          s1' d1 m2 (k :: LBL) fc1 B).
          { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres) (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame)
              (GZ_RHEAP_BELOW := CC.gzc_rheap_below) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
              (GZ_RPRES_CLIENT := CC.gzc_rpres_client) (GZ_RPRES_LIST := CC.gzc_rpres_list)
              (GZ_RPRES_STK := CC.gzc_rpres_stk) (GZ_RPRES_TRANS := CC.gzc_rpres_trans)
              (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken) (GZ_SCHED_BELOW := CC.gzc_sched_below)
              (GZ_SCHED_FRAME := CC.gzc_sched_frame) (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16)
              (D := GzWriteDS.GZINIT_DEPTH_P) (TICKS := GzWriteDS.GZINIT_TICKS_D);
              [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity|
               lia| unfold GzWriteDS.GZINIT_TICKS_D in HANT; lia| | ].
            - replace (SP - 16) with (SP + -16) by lia. exact CP.
            - replace (SP - 16) with (SP + -16) by lia. exact S2. }
          assert (IBSk : forall x, p <= x < p + 248 -> GC.gz_in_blks (LB ++ k :: LBL) x).
          { intros x Hx. destruct (IBS x Hx) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
            apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
          pose proof CP1 as ((_ & ST2s & _ & _ & _ & _ & SC2 & EC2 & _) & _).
          assert (ST3s : stk psegsS m3 lo SP).
          { apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo SP ST2s MU3 WM3).
            cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
          pose proof (DrvAgree.magree_of_munch psegsS [(p + 48, p + 56)] m2 m3 MU3 WM3) as AGW3.
          assert (CP3 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                          (fun a => (False \/ False) \/ (p + 48 <= a < p + 56)) lo m s1' d1 m3 (k :: LBL) fc1 B).
          { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
              (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsys) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
              (GZ_RHEAP_TSYS := CC.gzc_rheap_tsys) (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_X := CC.gzc_rpres_x)
              (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsys) (GZ_SCHED_BELOW := CC.gzc_sched_below)
              (GZ_SCHED_DSTATE := CC.gzc_sched_dstate) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
              (GZ_TSYS_BELOW := CC.gzc_tsys_below) (d2 := d1).
            - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP1|].
              intros a Ha. left. exact Ha.
            - exact HTP.
            - exact HATL.
            - lia_c.
            - exact HSPB.
            - intros k2 Hk2. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
            - exact WM3.
            - exact MI3.
            - exact ST3s.
            - intros x Hs HX Ht. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply HX.
              split; [right; exact Hw| apply IBSk; lia].
            - eapply SysCellsP.sys_cells_magree; [exact AGW3| | exact SC2].
              intros a Ha. cbn [outside]. split; [| exact I]. intros Hw.
              apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))). left. exact Ha.
            - apply (DrvAgree.rw_cells_magree psegsS _ m2 m3 _ _ AGW3 EC2). intros a Ha.
              cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
              cbn [outside]. split; [| exact I]. intros Hw.
              apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))).
              rewrite <- HTP. right. left. exact Ha.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity. }
          pose proof CP3 as ((_ & _ & _ & _ & _ & _ & SC3 & EC3 & _) & _).
          assert (ST4s : stk psegsS m4 lo SP).
          { apply (Frame.stk_transport_disjoint psegsS [(p + 40, p + 44); (p + 136, p + 144)] m3 m4 lo SP ST3s MU4 WM4).
            cbn [disjoint_from fst snd]. split; [right; lia_c| split; [right; lia_c| exact I]]. }
          pose proof (DrvAgree.magree_of_munch psegsS [(p + 40, p + 44); (p + 136, p + 144)] m3 m4 MU4 WM4) as AGW4.
          assert (CP4 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                          (fun a => ((False \/ False) \/ (p + 48 <= a < p + 56))
                                    \/ (p + 40 <= a < p + 44 \/ p + 136 <= a < p + 144)) lo m s1' d1 m4 (k :: LBL) fc1 B).
          { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
              (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsys) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
              (GZ_RHEAP_TSYS := CC.gzc_rheap_tsys) (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_X := CC.gzc_rpres_x)
              (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsys) (GZ_SCHED_BELOW := CC.gzc_sched_below)
              (GZ_SCHED_DSTATE := CC.gzc_sched_dstate) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
              (GZ_TSYS_BELOW := CC.gzc_tsys_below) (d2 := d1).
            - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP3|].
              intros a Ha. left. exact Ha.
            - exact HTP.
            - exact HATL.
            - lia_c.
            - exact HSPB.
            - intros k2 Hk2. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
            - exact WM4.
            - exact MI4.
            - exact ST4s.
            - intros x Hs HX Ht. apply MU4. cbn [outside].
              split; [intros Hw; apply HX; split; [right; left; exact Hw| apply IBSk; lia]|].
              split; [intros Hw; apply HX; split; [right; right; exact Hw| apply IBSk; lia]| exact I].
            - eapply SysCellsP.sys_cells_magree; [exact AGW4| | exact SC3].
              intros a Ha. cbn [outside].
              split; [intros Hw; apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))); left; exact Ha|].
              split; [intros Hw; apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))); left; exact Ha|
                      exact I].
            - apply (DrvAgree.rw_cells_magree psegsS _ m3 m4 _ _ AGW4 EC3). intros a Ha.
              cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
              cbn [outside].
              split; [intros Hw; apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia)));
                      rewrite <- HTP; right; left; exact Ha|].
              split; [intros Hw; apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia)));
                      rewrite <- HTP; right; left; exact Ha| exact I].
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity. }
          eapply GKF.gzk_wpost with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP4| | | | ].
          ** intros a [[[[]|[]]|Hw]|[Hw|Hw]]; left; lia_c.
          ** intros x e Hx. left. rewrite ED1.
             cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
             destruct (N.eqb_spec bi x) as [Ebx|_]; [| exact Hx].
             exfalso.
             assert (LIN : forall bl, ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
             { induction bl as [|[b' pq] bl IH]; cbn; [discriminate|].
               destruct (N.eqb_spec b' x) as [->|_]; [intros _; left; reflexivity| intros H; right; exact (IH H)]. }
             pose proof (LIN _ Hx) as HIn. pose proof HIDS as (HID1 & _). rewrite Forall_forall in HID1.
             apply in_map_iff in HIn. destruct HIn as (y & Ey & Hy). pose proof (HID1 y Hy) as Hlt.
             rewrite Ey, <- Ebx, EB in Hlt. rewrite Z2N.id in Hlt by lia_c. lia_c.
          ** intros x e k' _ _ Hm. right. exact (LibBlkMap.bmap_In _ _ _ _ Hm).
          **  
             assert (DB1 : DState.d_blocks d1 = (bi, (blk_id k, 2 * W)) :: DState.d_blocks d) by (rewrite ED1; reflexivity).
             assert (FRB : ~ In bi (map fst (DState.d_blocks d))).
             { intros HIn. apply in_map_iff in HIn. destruct HIn as (y & Ey & Hy). pose proof HIDS as (HID1 & _).
               rewrite Forall_forall in HID1. pose proof (HID1 y Hy) as Hlt.
               rewrite Ey, EB in Hlt. rewrite Z2N.id in Hlt by lia_c. lia_c. }
             pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RHk) as NDk.
             rewrite map_app in NDk. cbn [map] in NDk. apply NoDup_remove_2 in NDk.
             assert (IDK : ~ In (blk_id k) (map blk_id LBL)) by (intros HI; apply NDk; apply in_or_app; right; exact HI).
             assert (KAP : aa + 2 * W <= p \/ p + 248 <= aa).
             { destruct HS as (ks & Hks & Aks & Sks). pose proof HHEAP as (_ & HIN & _).
               destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (ks' & Hks' & Iks).
               rewrite Hks in Hks'. injection Hks' as Eks. subst ks'.
               destruct (CC.gzc_rheap_disj s1' (LB ++ k :: LBL) m2 k ks RHk
                           ltac:(apply in_or_app; right; left; reflexivity)
                           ltac:(apply in_or_app; right; right; exact Iks)
                           ltac:(intros E; apply IDK; rewrite E; apply in_map; exact Iks)) as [HD|HD];
                 [left| right]; clear - HD Aks Sks EKA EKS; lia. }
             pose proof (Frame.wmono_trans psegsS m2 m3 m4 WM3 WM4) as WM24.
             assert (AG24 : forall a, 0 <= a < 2 ^ 64 -> ~ (p + 40 <= a < p + 44) -> ~ (p + 48 <= a < p + 56) ->
                              ~ (p + 136 <= a < p + 144) -> m4 (Mem.wa a) = m2 (Mem.wa a)).
             { intros a Ha N1 N2 N3.
               assert (WA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Ha; lia).
               transitivity (m3 (Mem.wa a)).
               - apply MU4. cbn [outside]. rewrite WA. split; [clear - N1; lia| split; [clear - N3; lia| exact I]].
               - apply MU3. cbn [outside]. rewrite WA. split; [clear - N2; lia| exact I]. }
             assert (C4in : rw_cells psegsS m4 (p + 48) [C8 (wz aa)]).
             { apply (rw_cells_agree psegsS m3 m4 _ _ C3in WM4). intros a Ha.
               replace (Z.of_nat (cells_size [C8 (wz aa)])) with 8 in Ha by reflexivity.
               apply MU4. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| split; [lia_c| exact I]]. }
             assert (CB4 : rw_cells psegsS m4 aa [CB (Z.to_nat (2 * W)) junk]).
             { apply (rw_cells_agree psegsS m2 m4 _ _ CB2 WM24). intros a Ha.
               cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by lia_c.
               apply AG24; clear - Ha KAP KA0 KA1 EKS AH; lia. }
             assert (K24 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                            GC.gz_in_blks (LB ++ LBL) a /\ ~ (p <= a < p + 248)) ->
                             rw_cells psegsS m2 A cs -> rw_cells psegsS m4 A cs).
             { intros A cs HI C. apply (rw_cells_agree psegsS m2 m4 A cs C WM24). intros a Ha.
               destruct (HI a Ha) as ((k' & Hk' & Hr) & HN).
               destruct (CC.gzc_rheap_below st (LB ++ LBL) m k' HR Hk') as (B0 & B1 & B2).
               apply AG24; lia_c. }
             pose proof (gzi_rest_keep m2 m4 LB LBL (DState.d_blocks d) p g pa ma ia oa ia oa K24 Hrest2 HAP HB0 STR0 IN0
                           OUT0) as Hrest4.
             exact (gzi_whandle_dir m2 m4 d d1 LBL k p aa W g bi fi junk pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                      pad1 pad2 zr1 zr2 eq_refl HMD HHV WW HSZ D0 HHEAP HS L1 L2 L3 L4 HRG Hrest4 HAP Hc2 WM24
                      (fun a Ha => AG24 a ltac:(lia_c)) C4sz C4in C4ni CB4 DB1 FRB IDK EKA EKS KAP).
      +  
        destruct MR as (EA & ELB & ED1). subst aa LBL1.
        assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
        { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n DState.sd_t].
          rewrite GzMallocCalleeP.m32_smallP; [reflexivity|].
          unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia. }
        assert (CP1 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                        CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL (fun a => False \/ False) lo m
                        s1' d1 m2 LBL fc1 B).
        { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres) (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame)
            (GZ_RHEAP_BELOW := CC.gzc_rheap_below) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
            (GZ_RPRES_CLIENT := CC.gzc_rpres_client) (GZ_RPRES_LIST := CC.gzc_rpres_list)
            (GZ_RPRES_STK := CC.gzc_rpres_stk) (GZ_RPRES_TRANS := CC.gzc_rpres_trans)
            (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken) (GZ_SCHED_BELOW := CC.gzc_sched_below)
            (GZ_SCHED_FRAME := CC.gzc_sched_frame) (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16)
            (D := GzWriteDS.GZINIT_DEPTH_P) (TICKS := GzWriteDS.GZINIT_TICKS_D);
            [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity|
             lia| unfold GzWriteDS.GZINIT_TICKS_D in HANT; lia| | ].
          - replace (SP - 16) with (SP + -16) by lia_c. exact CP.
          - replace (SP - 16) with (SP + -16) by lia_c. exact S2. }
        assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite ED1; exact SWd).
        assert (RP28 : ret_pc (wz GI_20) = wz GI_20).
        { apply ret_pc_even; unfold GI_20; [split|]; vm_compute; first [discriminate | reflexivity]. }
        rewrite RP28 in EM. subst ms1.
        pose proof (GK.gzk_cells_nth psegsS m2 p _ 9%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CIN.
        cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CIN. change (Z.of_nat 48) with 48 in CIN.
        pose proof WX as (XA & XB & XC).
        assert (REQ : forall s, Some GzWrite_m.MSG_OOM = Some s ->
                        forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))).
        { intros s Es b. injection Es as <-. pose proof XC as PC1.
          unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1.
          apply GzWriteRunPf.req_okT_of_bool. unfold gz_msg_size. rewrite gzi_msg_len.
          apply andb_true_intro. split; apply Z.leb_le; clear - PC1; lia. }
        pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                      (Permutation_refl _) REQ) as RL3.
        destruct (RL3 (ZHooksS.gs0 d1) SWd1) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _ & SW3
                                                  & HR3).
        pose proof CP as ((MI2 & ST2x & _) & _).
        cbv beta iota.
        refine (GLS.gzl_seq raw_malloc raw_free psegsS gzst (Z * gzst) ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                  (fun g2 _ => ZIface.sret (-1, g2)) d1 1 1 0 0 (gz_blks g)
                  (fun g2 kept => Permutation (gz_blks g2) kept
                                  /\ exists alloc, g2 = gz_error_m g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc)
                  (fun g2 => gz_blks g2) (fun _ _ _ => True) s1'
                  (fun (r : gzst * DS) (s3x : PState) (ms3 : machine_state) => exists m3 : mem,
                     Frame.munch [(p + 48, p + 56)] m2 m3 /\ Frame.wmono psegsS m2 m3 /\ mem_inv psegsS m3
                     /\ rw_cells psegsS m3 (p + 48) [C8 (wz 0)]
                     /\ GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                          (fun a => (False \/ False) \/ (p + 48 <= a < p + 56)) lo m s1' d1 m3 LBL fc1 B
                     /\ GzErrLocP.loc_error_postD CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                          (wz GI_64) (wz (SP + -16)) gp tp (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F1 fc1 LB LBL lo B p g
                          (CC.gzc_bmap (DState.d_blocks d1) LBL) m3 d1 r s3x ms3
                     /\ (fst r = a3g /\ DState.d_sched32 (snd r) = DState.d_sched32 d1
                         /\ DState.d_cfg (snd r) = DState.d_cfg d1 /\ DState.d_alloc_n (snd r) = ZHooksS.gs_tick gh3)
                     /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
                           ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x))
                  _ _ SWd1 RL3 _ _ _ _).
        * intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
        * intros g2. apply GzRunFacts.gz_lfr_ret.
        *  
          pose (Pc := fun ms' : machine_state => exists m3 : mem,
              Frame.munch [(p + 48, p + 56)] m2 m3 /\ Frame.wmono psegsS m2 m3 /\ mem_inv psegsS m3
              /\ rw_cells psegsS m3 (p + 48) [C8 (wz 0)]
              /\ ms' = MS (mkR (wz GI_64) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1 (wz p) (wz (-4))
                             (wz AddrPS.a_gz_init_1) ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                        F1 (wz AddrPS.f_gz_error) fc1 None m3 (seg_rom psegsS)).
          apply (implM_evt psegsS _ s1' _ Pc).
          -- apply (gi_m1fail _ p (wz ia) m2 F1 fc1 (wz (SP + -16)) gp tp u0 u1 u2 s1 ua1 ua2 ua3 ua4 ua5 ua6 ua7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 (wz GI_20) ltac:(lia_c) ltac:(lia_c) MI2 CIN).
             intros m3 MU3 WM3 MI3 C3. apply evt_done. exists m3.
             split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact C3| reflexivity].
          -- intros ms' (m3 & MU3 & WM3 & MI3 & C3 & ->).
             assert (Hc3' : rw_cells psegsS m3 p
                              (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                               ++ C8 (wz 0) :: skipn 10 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                                           zr2))).
             { change (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
                 (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                  ++ c8 ia :: skipn 10 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc2.
               destruct (GK.gzk_cells_split psegsS m2 p _ _ _ Hc2) as (P1 & _ & P3).
               replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                                         zr2)))) with 48 in P3 by reflexivity.
               replace (Z.of_nat (csize (c8 ia))) with 8 in P3 by reflexivity.
               apply GK.gzk_cells_join.
               - apply (rw_cells_agree psegsS m2 m3 p _ P1 WM3). intros a Ha.
                 replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 in Ha by reflexivity.
                 apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I].
               - replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 by reflexivity. exact C3.
               - replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 by reflexivity.
                 replace (Z.of_nat (csize (C8 (wz 0)))) with 8 by reflexivity.
                 apply (rw_cells_agree psegsS m2 m3 _ _ P3 WM3). intros a Ha.
                 replace (Z.of_nat (cells_size (skipn 10 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 192 in Ha by reflexivity.
                 apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
             assert (Hc3 : rw_cells psegsS m3 p (gz_cells g pa ma 0 oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
             { unfold gz_cells in Hc3' |- *. rewrite AV0 in Hc3' |- *. exact Hc3'. }
             assert (EB1 : DState.d_blocks d1 = DState.d_blocks d) by (rewrite ED1; reflexivity).
             assert (REP3 : gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (CC.gzc_bmap (DState.d_blocks d1) LBL)
                              p g).
             { rewrite EB1.
               exists pa, ma, 0, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
               split; [exact HS|]. split; [exact Hc3|]. split; [exact L1|]. split; [exact L2|].
               split; [exact L3|]. split; [exact L4|]. split; [exact HRG|].
               split; [| split; [exact HBF| split; [exact HMD2| exact HAP]]].
               apply (gzi_rest_keep m2 m3 LB LBL (DState.d_blocks d) p g pa ma ia oa 0 oa);
                 [| exact Hrest2| exact HAP| exact HB0| exact STR0| exact IN0| exact OUT0].
               intros A cs HI C. apply (rw_cells_agree psegsS m2 m3 A cs C WM3). intros a Ha.
               destruct (HI a Ha) as ((k & Hk & Hr) & HNS).
               destruct (CC.gzc_rheap_below st (LB ++ LBL) m1 k RH1 Hk) as (B0 & B1 & B2).
               apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
              
             pose proof CP1 as ((_ & ST2s & _ & _ & _ & _ & SC2 & EC2 & _) & _).
             rewrite unsigned_lit in ST2x by lia_c.
             assert (ST3s : stk psegsS m3 lo SP).
             { apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo SP ST2s MU3 WM3).
               cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
             assert (ST3c : stk psegsS m3 lo (SP + -16)).
             { apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo (SP + -16) ST2x MU3 WM3).
               cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
             pose proof (DrvAgree.magree_of_munch psegsS [(p + 48, p + 56)] m2 m3 MU3 WM3) as AGW.
             assert (CP2 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                             CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                             (fun a => (False \/ False) \/ (p + 48 <= a < p + 56)) lo m s1' d1 m3 LBL fc1 B).
             { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
                 (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsys) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
                 (GZ_RHEAP_TSYS := CC.gzc_rheap_tsys) (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_X := CC.gzc_rpres_x)
                 (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsys) (GZ_SCHED_BELOW := CC.gzc_sched_below)
                 (GZ_SCHED_DSTATE := CC.gzc_sched_dstate) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                 (GZ_TSYS_BELOW := CC.gzc_tsys_below) (d2 := d1).
               - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP1|].
                 intros a Ha. left. exact Ha.
               - exact HTP.
               - exact HATL.
               - clear - HLOD DI16. lia.
               - exact HSPB.
               - intros k Hk. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k HR Hk) as (_ & _ & KB). exact KB.
               - exact WM3.
               - exact MI3.
               - exact ST3s.
               - intros x Hs HX Ht. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply HX.
                 split; [right; exact Hw| apply IBS; lia].
               - eapply SysCellsP.sys_cells_magree; [exact AGW| | exact SC2].
                 intros a Ha. cbn [outside]. split; [| exact I]. intros Hw.
                 apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia_c))). left. exact Ha.
               - apply (DrvAgree.rw_cells_magree psegsS _ m2 m3 _ _ AGW EC2). intros a Ha.
                 cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
                 cbn [outside]. split; [| exact I]. intros Hw.
                 apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia_c))).
                 rewrite <- HTP. right. left. exact Ha.
               - reflexivity.
               - reflexivity.
               - reflexivity.
               - reflexivity. }
             pose proof gzi_depths2 as (DE0 & DE16).
             assert (HPRE3 : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                               CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS
                               m3 s1' d1 LB LBL (wz GI_64) (wz (SP + -16)) tp fc1 lo B).
             { replace (SP + -16) with (SP - 16) by lia_c.
               eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frame) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
                 (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
                 (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
                 (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                 (GZ_TLS_CLIENT := CC.gzc_tls_client) (TLSB0 := gzi_tls_below) (STACK := GzWriteDS.GZINIT_DEPTH_P)
                 (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
               - lia.
               - reflexivity.
               - exact DE0.
               - exact DE16.
               - exact PRE.
               - exact CP2.
               - intros a [[[]|[]]|Ha]. apply IBS. lia.
               - rewrite ED1. reflexivity.
               - rewrite ED1. reflexivity.
               - rewrite EA1. lia.
               - rewrite EA1. unfold GzOpenS.GZERROR_TICKS, GzWriteDS.GZINIT_TICKS_D in *. lia.
               - replace (SP - 16) with (SP + -16) by lia_c. exact ST3c.
               - unfold GI_64. vm_compute. reflexivity. }
              
             assert (UP : bv_unsigned (wz p) = p) by (rewrite unsigned_lit by (clear - PB AH; lia); reflexivity).
             pose proof gzi_msg_img as (IMG0 & IMG1). pose proof gzi_msg_lo47 as LO47.
             assert (UAM : bv_unsigned (wz AddrPS.a_gz_init_1) = AddrPS.a_gz_init_1)
               by (rewrite unsigned_lit by (clear - IMG0 IMG1 LO47; lia); reflexivity).
             pose proof (ro_bytes_b_sound psegsS _ _ gzi_msg_ro) as RO1.
             assert (HEAP3 : gz_in_heap (CC.gzc_bmap (DState.d_blocks d1) LBL) g LBL) by (rewrite EB1; exact HHEAP).
             assert (MSGF : GzOpenS.cstr psegsS str_out m3 (bv_unsigned (wz AddrPS.a_gz_init_1)) GzWrite_m.MSG_OOM
                            /\ 0 < bv_unsigned (wz AddrPS.a_gz_init_1) /\ Z.of_nat (length GzWrite_m.MSG_OOM) <= 40
                            /\ exists slack : list byte,
                                 GzErrLocP.loc_msg_slack m3 (bv_unsigned (wz AddrPS.a_gz_init_1)) GzWrite_m.MSG_OOM slack
                                 /\ GzErrLocP.loc_kept_ro CC.gzc_sched_fp CC.gzc_rclient (LB ++ LBL) (wz (SP + -16)) tp
                                      (bv_unsigned (wz AddrPS.a_gz_init_1))
                                      (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                                 /\ GzErrLocP.loc_msg_avoids_x (CC.gzc_bmap (DState.d_blocks d1) LBL) p g
                                      (bv_unsigned (wz AddrPS.a_gz_init_1))
                                      (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                                 /\ bv_unsigned (wz AddrPS.a_gz_init_1) + Z.of_nat (length GzWrite_m.MSG_OOM) + 1
                                    + Z.of_nat (length slack) <= 2 ^ 47).
             { rewrite UAM, gzi_msg_len. split; [| split; [lia| split; [lia|]]].
               - unfold GzOpenS.cstr, GC.cstr_at. split; [| split; [exact gzi_msg_chars|]].
                 + apply (ro_bytes_at psegsS m3 _ _ MI3); [lia| | exact RO1].
                   rewrite DrvAgree.zbytes_length, length_app, Nat2Z.inj_add, gzi_msg_len. cbn [length]. lia.
                 + rewrite gzi_msg_len. apply GZ_STR_OUT_RO; [clear; lia|]. intros x Hx. apply gzi_msg_roaddr.
                   clear - Hx. lia.
               - pose proof gzi_slack_le as SL8. exists gzi_slack. split; [| split; [| split]].
                 + unfold GzErrLocP.loc_msg_slack. rewrite gzi_msg_len. split.
                   ** replace (AddrPS.a_gz_init_1 + 13 + 1) with (AddrPS.a_gz_init_1 + 14) by (clear; lia).
                      apply (ro_bytes_at psegsS m3 _ _ MI3); [clear - IMG0 IMG1 LO47 SL8; lia| clear - IMG0 IMG1 LO47 SL8; lia|
                                                             exact (ro_bytes_b_sound psegsS _ _ gzi_slack_ro)].
                   ** rewrite <- gzi_slack_len.
                      replace (AddrPS.a_gz_init_1 + 13 + 1) with (AddrPS.a_gz_init_1 + 14) by (clear; lia).
                      apply Z.le_refl.
                 + intros x Hx. right. apply gzi_msg_roaddr. clear - Hx. lia.
                 + intros x Hx HX.
                   pose proof (gzi_errx_fp _ m3 p g x REP3 HX) as HF.
                   destruct (gzi_fp_in_blks LB LBL m3 d1 p g x REP3 HEAP3 HF) as (k & Hk & Hr).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR Hk) as (_ & _ & _ & _ & HI).
                   clear - HI Hr Hx IMG0 IMG1 SL8. lia.
                 + clear - LO47 SL8. lia. }
             assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g) [] (rev (ZHooksS.gs_log gh3))).
             { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
             assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
             { rewrite LG3, app_nil_r, rev_involutive, EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. clear - HANT NT3. lia. }
             assert (ND3 : List.NoDup (map fst (DState.d_blocks d1))) by (rewrite EB1; exact HND).
             eapply implM_mono.
             { exact (GLS.gzl_implM_leaves psegsS gzst
                        (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d1 s1' _ _ _
                        (GLS.gzl_implM_leaves psegsS gzst
                           (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d1 s1' _ _ _
                           (GZE (wz GI_64) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1 (wz p) (wz (-4)) (wz AddrPS.a_gz_init_1)
                                ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m3 s1' d1 LB LBL p g
                                ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B UP
                                ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)
                                MSGF XC REP3 HEAP3 HPRE3)
                           (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d1 a3g gh3 E3))
                        (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                           d1 a3g gh3 (gz_blks g) E3 EV3' ltac:(rewrite EA1; clear - HAN0; lia) TB3 ND3)). }
             intros r s' ms'' [[HQ HLV] HFR]. exists m3.
             split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact C3|]. split; [exact CP2|].
             split; [exact HQ|]. destruct HLV as (LV1 & LV2 & LV3 & LV4 & _). split; [| exact HFR].
             split; [exact LV1|]. split; [exact LV2|]. split; [exact LV3| exact LV4].
        *  
          intros a3x d3 st3 ms3 (m3 & MU3 & WM3 & MI3 & C3 & CP2 & (F3 & fc3 & FREG & (POST3 & LKP3))
                                 & (LA3 & LS3x & LC3x & LAL3) & FRS3).
          cbn [fst snd] in LA3, LS3x, LC3x, LAL3, FRS3, LKP3. subst a3x.
          unfold GzErrLocP.loc_error_post in POST3.
          destruct POST3 as (v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & m4 & LBL3 & ->
                             & CP3 & BK3 & LK3 & REP4 & HEAP4).
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 (-1, a3g) d3 st3 _ _)).
          apply implM_ret.
          assert (RP74 : ret_pc (wz GI_64) = wz GI_64).
          { apply ret_pc_even; unfold GI_64; [split|]; vm_compute; first [discriminate | reflexivity]. }
          rewrite RP74.
          pose proof CP3 as ((MI4 & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia_c.
           
          assert (FR3 : rw_cells psegsS m3 (SP + -16) [C8 s0; C8 ra]).
          { apply (rw_cells_agree psegsS m2 m3 _ _ FR2 WM3). intros a Ha.
            replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
            apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
          assert (FR4 : rw_cells psegsS m4 (SP + -16) [C8 s0; C8 ra]).
          { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
              (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CP3| rewrite unsigned_lit by (clear - SPR HATL HLOD DI16 AL; lia); reflexivity| | exact FR3].
            intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
            split; [| apply NXF; lia].
            intros HX. assert (EB1' : DState.d_blocks d1 = DState.d_blocks d) by (rewrite ED1; reflexivity).
            rewrite EB1' in HX. pose proof (gzi_errx_fp _ m p g a Hrep HX) as HF.
            pose proof (gzi_fp_below st LB LBL m d p g a HR Hrep HHEAP HF) as HB. lia_c. }
          apply (gi_err _ SP lo ra s0 m4 F3 fc3 (wz GI_64) gp tp v0 v1 v2 (wz p) s1 va0 va1 va2 va3 va4 va5 va6 va7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 MI4 ST4c ltac:(lia_c) FR4).
          intros ST4. apply evt_done.
          replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
          assert (EB1' : DState.d_blocks d1 = DState.d_blocks d) by (rewrite ED1; reflexivity).
          pose proof (stk_of_rw_cells psegsS m4 (SP + -16) _ FR4) as S4.
          replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S4 by reflexivity.
          replace (SP + -16 + 16) with SP in S4 by lia_c.
           
          assert (CP4 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                          (fun a => ((False \/ False) \/ (p + 48 <= a < p + 56))
                                    \/ GzOpenS.gz_error_x (CC.gzc_bmap (DState.d_blocks d1) LBL) p g a)
                          lo m st3 d3 m4 LBL3 fc3 B).
          { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
              (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
              (GZ_RHEAP_FRAME := CC.gzc_rheap_frame) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
              (GZ_RPRES_LIST := CC.gzc_rpres_list) (GZ_RPRES_STK := CC.gzc_rpres_stk)
              (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken)
              (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
              (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16) (D := GzWriteDS.GZINIT_DEPTH_P)
              (TICKS := GzWriteDS.GZINIT_TICKS_D).
            - lia.
            - exact PRE.
            - exact CP2.
            - intros a [[[]|[]]|Hw]. apply IBS. lia.
            - intros i Hi [[[]|[]]|Hw].
              apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR (IBS (bv_unsigned tp - 48 + i) ltac:(lia_c))).
              rewrite HTP. lia.
            - rewrite ED1. reflexivity.
            - rewrite ED1. reflexivity.
            - rewrite EA1. lia.
            - rewrite EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
            - replace (SP - 16) with (SP + -16) by lia_c. exact CP3.
            - replace (SP - 16) with (SP + -16) by lia_c. exact S4. }
          eapply GKF.gzk_wpost with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP4| | | | ].
          ** intros a [[[[]|[]]|Hw]|HX]; [left; lia|]. rewrite EB1' in HX. exact (gzi_errx_fp _ m p g a Hrep HX).
          ** intros x e Hx. rewrite <- EB1' in Hx. destruct (BK3 x e Hx) as [H|H]; [left; exact H| right].
             intros k Hk Hid a Ha. specialize (H k Hk Hid a Ha). rewrite EB1' in H. exact (gzi_errx_fp _ m p g a Hrep H).
          ** intros x e k H1 H2 H3. rewrite <- EB1' in H1, H3. exact (LK3 x e k H1 H2 H3).
          ** destruct HR3 as (_ & alloc & EA3).
             pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
             rewrite <- EA3 in W3. pose proof W3 as ((MD3 & _) & _).
             split; [exact MD3|]. split; [exact REP4|]. split; [rewrite EA3; exact HHV|].
             split; [| exact HEAP4]. split; [exact W3|].
             intros HS3. exfalso. apply HS3. rewrite EA3. exact HSZ.
  Qed.
End GzInitProofP.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Plain.

Section GzInitProofPPlaced.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZE : @GzOpenS.gz_error_spec_s_stmtD rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres
                     CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok str_out CC.gzc_RATP
                     CC.gzc_prelro0 CC.gzc_rclient AddrPS.f_gz_error CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                     GzWriteDS.GZERROR_DEPTH_P.
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres
                       CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                       CC.gzc_bmap GzRepsC.gz_defrepC AddrPS.f_deflateInit2_ ZdStmtDP.P_ZLIB_VERSION_STR
                       ZdStmtDP.ZD_STACK_P.

  Theorem init_link : GzipPrepare.Spec.contract GzipPrepare.Spec.Initialize
      (GzipPrepare.Plain.image GzipPrepare.Spec.Initialize).
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    apply (GzipPrepare.Plain.lift GzipPrepare.Spec.Initialize).
    exact (gz_init_proofP_loc str_out GZ_STR_OUT_RO GZE DINIT).
  Qed.

  Theorem gz_init_proofP :
    @GzWriteDS.gz_init_stmtD rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
      CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    exact (GzipPrepare.Plain.lower GzipPrepare.Spec.Initialize init_link).
  Qed.
End GzInitProofPPlaced.
