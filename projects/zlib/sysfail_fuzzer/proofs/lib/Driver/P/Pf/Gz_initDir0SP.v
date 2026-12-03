(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzWrite_m GzRunFacts GzWriteRunPf GzMallocCalleeS GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzOpenS ZliftSKitP GzWriteDS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzErrorRun GzPathS GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initWalkSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzMallocCalleeP GzFreeCalleeP GzErrLocP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initKit2SP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initDcontSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initM2fSP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

Section GzInitDir0P.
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

  

  Lemma gzi_dir0 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem)
      (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B : Z) (m1 m2 : mem) (d1 : DS)
      (s1' : PState) (ms1 : machine_state) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
      (F1 : bvmap 5 word) (fc1 : bv 32) (LBL1 : list block) (aa : Z) (bi : Prog.blk) (fi : Z -> Z),
    GW.gz_whandle psegsS LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC m d LBL p g ->
    gz_size g = 0 -> gz_direct g = 0 ->
    GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_rauxv_ok
      CC.gzc_RATP CC.gzc_prelro0 GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    Frame.munch [(bv_unsigned sp + -16, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 -> mem_inv psegsS m1 ->
    stk psegsS m1 lo (bv_unsigned sp + -16) -> rw_cells psegsS m1 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
    ms1 = MS (mkR (wz GI_20) (wz (bv_unsigned sp + -16)) gp tp u0 u1 u2 (wz p) s1 (wz aa) ua1 ua2 ua3 ua4 ua5 ua6 ua7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F1 (ret_pc (wz GI_20)) fc1 None m2 (seg_rom psegsS) ->
    GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
      CC.gzc_sched_fp CC.gzc_rauxv_ok (wz (bv_unsigned sp + -16)) tp LB LBL (fun _ => False) lo m1 s1' d1 m2 LBL1
      fc1 B ->
    GzMallocCalleeS.malloc_res psegsS (2 * gz_want g) d LBL (Some (bi, fi)) aa d1 LBL1 m2 ->
    implM psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
            ZIface.sbind (ZHooksS.gh_malloc hk (gz_want g))
              (fun ro : option (Prog.blk * (Z -> Z)) =>
                 match ro with
                 | Some (bo, fo) =>
                     ZIface.sbind
                       (Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                          {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                          (gz_level g) 8 31 8 (gz_strategy g))
                       (fun rd : option DeflateState.deflate_state * ZIface.ZRet =>
                          match rd with
                          | (Some ds, zr) =>
                              if ZIface.zr_rc zr =? ZIface.Z_OK
                              then
                                ZIface.sret
                                  (0, gz_set_next 0
                                        (gz_set_next_out (GpBuf 0)
                                           (gz_set_avail_out (gz_want g)
                                              (gz_set_size (gz_want g)
                                                 (gz_set_next_in (GpAt 0)
                                                    (gz_set_strm (GzDef (ZIface.zr_strm zr) ds)
                                                       (gz_set_out (Some (bo, GzWrite_m.fresh_bytes fo (gz_want g)))
                                                          (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g)))
                                                             g))))))))
                              else
                                ZIface.sbind (ZHooksS.gh_free hk bo)
                                  (fun _ : unit =>
                                     ZIface.sbind (ZHooksS.gh_free hk bi)
                                       (fun _ : unit =>
                                          ZIface.sbind
                                            (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                            (fun g1 : gzst => ZIface.sret (-1, g1))))
                          | (None, _) =>
                              ZIface.sbind (ZHooksS.gh_free hk bo)
                                (fun _ : unit =>
                                   ZIface.sbind (ZHooksS.gh_free hk bi)
                                     (fun _ : unit =>
                                        ZIface.sbind
                                          (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                          (fun g1 : gzst => ZIface.sret (-1, g1))))
                          end)
                 | None =>
                     ZIface.sbind (ZHooksS.gh_free hk bi)
                       (fun _ : unit =>
                          ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                            (fun g1 : gzst => ZIface.sret (-1, g1)))
                 end))
         d1)
      s1'
      (GW.gz_w_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
         CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok
         (GW.gz_whandle psegsS LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC)
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      ms1.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 m2 d1 s1' ms1
      u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 LBL1 aa bi fi HWH HSZ DZ PRE MU1 WM1 MI1 ST1 FR1 EM CP
      MR.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    destruct HWH as (HMD & Hrep & HHV & HWI & HHEAP).
    destruct HWI as (WW & HNX). pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    pose proof (gzi_state_below st LB LBL m d p g HR Hrep HHEAP) as PB.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & HBF & HMD2 & HAP).
    pose proof (SysCellsP.sys_cells_wf psegsS AddrPS.d_fabsent m _ HSYS) as SWd.
    set (W := gz_want g) in *.
    assert (W1 : 0 <= W) by lia.
    assert (W0 : 0 <= 2 * W) by (clear - W1; lia).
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
    assert (USP16 : bv_unsigned (wz (SP + -16)) = SP + -16)
      by (rewrite unsigned_lit by (clear - SPR HATL HLOD DI16 AL; lia); reflexivity).
    assert (FR2 : rw_cells psegsS m2 (SP + -16) [C8 s0; C8 ra]).
    { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
        (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CP| exact USP16| | exact FR1].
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
      assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - B0 B1 B2 Hr AH; lia).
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
    destruct MR as (EB & k & junk & ELB1 & EKA & EKS & ED1 & CB2). subst LBL1.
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
    pose proof CP as ((MI2 & ST2x & _ & RHk & _) & _). rewrite unsigned_lit in ST2x by lia_c.
    pose proof CP1 as ((_ & ST2s & _ & _ & _ & _ & SC2 & EC2 & _) & _).
    pose proof HRG as HRG'. unfold gz_ranges, gz_s32, gz_u32, gz_s64 in HRG'.
    destruct HRG' as (RHV & RPO & RMD & RFD & RSZ & RWT & RDI & _).
    pose proof (GK.gzk_cells_nth psegsS m2 p _ 9%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CIN.
    pose proof (GK.gzk_cells_nth psegsS m2 p _ 11%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CDR.
    pose proof (GK.gzk_cells_nth psegsS m2 p _ 8%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CWN.
    cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CIN, CDR, CWN.
    change (Z.of_nat 48) with 48 in CIN. change (Z.of_nat 64) with 64 in CDR. change (Z.of_nat 44) with 44 in CWN.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RHk
                  ltac:(apply in_or_app; right; left; reflexivity)) as (KA0 & _ & _ & KA1 & _).
    rewrite EKA in KA0, KA1.
    assert (RP28 : ret_pc (wz GI_20) = wz GI_20).
    { apply ret_pc_even; unfold GI_20; [split|]; vm_compute; first [discriminate | reflexivity]. }
    rewrite RP28 in EM. subst ms1.
    assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite ED1; exact SWd).
    pose (Q2 := fun (r : option (Prog.blk * (Z -> Z)) * DS) (s2' : PState) (ms2 : machine_state) =>
      exists m3 : mem,
        Frame.munch [(p + 48, p + 56)] m2 m3 /\ Frame.wmono psegsS m2 m3 /\ mem_inv psegsS m3
        /\ rw_cells psegsS m3 (p + 48) [C8 (wz aa)]
        /\ GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
             CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
             (fun a => (False \/ False) \/ (p + 48 <= a < p + 56)) lo m s1' d1 m3 (k :: LBL) fc1 B
        /\ exists (v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32) (m4 : mem)
                  (LBL2 : list block) (ob : Z),
             ms2 = MS (mkR (wz GI_80) (wz (SP + -16)) gp tp v0 v1 v2 (wz p) s1 (wz ob) va1 va2 va3 va4 va5 va6 va7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
                      F2 (ret_pc (wz GI_80)) fc2 None m4 (seg_rom psegsS)
             /\ GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok (wz (SP + -16)) tp LB (k :: LBL) (fun _ => False) lo m3 s2' (snd r) m4
                  LBL2 fc2 B
             /\ GzMallocCalleeS.malloc_res psegsS W d1 (k :: LBL) (fst r) ob (snd r) LBL2 m4).
    refine (GLS.gzl_seq raw_malloc raw_free psegsS (option (Prog.blk * (Z -> Z))) (Z * gzst) ZHooksD.G0
              (fun hk => ZHooksS.gh_malloc hk W) _ d1 1 1 5 5 (gz_blks g ++ [bi])
              (fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                         | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end)
              (fun ro => match ro with None => gz_blks g ++ [bi] | Some (bo, _) => (gz_blks g ++ [bi]) ++ [bo] end)
              (fun _ => GzWriteRun.wrel g) s1' Q2 _ _ SWd1 _ _ _ _ _).
    -  
      apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
        split; apply Z.leb_le; clear - W2 W8; lia | reflexivity | intros t; reflexivity].
    -  
      intros [[bo fo]|] kept2 HK2; subst kept2.
      2: {
        eapply (GzWriteRunPf.gz_runL_bindN 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
          [lia | lia | lia | |].
        - eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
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
             split; [exact WMD|]. split; [exact W2|]. split; [exact W8|]. split; [exact WDR|]. split; [exact WSK|].
             split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
             split; [intros H; exfalso; first [ (clear - H W2; lia) | (clear - H W2; unfold W in *; lia) | lia ]|]. intros _. split; [reflexivity|].
             split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                     split; [apply GzWriteRunPf.zlen_fresh; exact W0 | apply GzWriteRunPf.byte_list_fresh]|].
             split; [left; split; [exact AV0 | left; reflexivity]|].
             split; [intros H; exfalso; first [ (clear - H DZ; lia) | (idtac "DZSLOW"; lia) ]|]. intros _.
             exists bo, (GzWrite_m.fresh_bytes fo (gz_want g)), (ZIface.zr_strm zr), ds, 0.
             split; [reflexivity|]. split; [apply GzWriteRunPf.zlen_fresh; exact W1|].
             split; [apply GzWriteRunPf.byte_list_fresh|].
             split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|].
             split; [reflexivity|].
             split; [lia|]. split; [lia|]. split; [lia | lia].
          -- exact XA.
          -- split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
        * cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
          apply GzWriteRunPf.blks_set_in. exact IN0.
      + eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
          [lia | lia | lia | |].
        * eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
          eapply Permutation_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
        * intros [] kept1 P1.
          eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
            [lia | lia | lia | |].
          -- eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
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
      pose (Pc := fun ms' : machine_state => exists m3 : mem,
          Frame.munch [(p + 48, p + 56)] m2 m3 /\ Frame.wmono psegsS m2 m3 /\ mem_inv psegsS m3
          /\ rw_cells psegsS m3 (p + 48) [C8 (wz aa)]
          /\ ms' = MS (mkR (wz GI_80) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1 (wz W) ua1 ua2 ua3 ua4 ua5 ua6 ua7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                    F1 (wz AddrPS.f_tramp_malloc) fc1 None m3 (seg_rom psegsS)).
      apply (implM_evt psegsS _ s1' Q2 Pc).
      + apply (gi_m1ok _ p aa (gz_direct g) (wz ia) m2 F1 fc1 (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 s1
                 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                 ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) MI2 CIN CDR).
        intros m3 MU3 WM3 MI3 C3in C3dr.
        assert (CWN3 : rw_cells psegsS m3 (p + 44) [C4 (wz W)]).
        { apply (rw_cells_agree psegsS m2 m3 _ _ CWN WM3). intros a Ha.
          cbn [cells_size csize c4 Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [clear - Ha; lia| exact I]. }
        rewrite DZ.
        apply (gi_dir0 _ p W m3 F1 fc1 (wz GI_20) (wz (SP + -16)) gp tp u0 u1 u2 s1
                 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                 ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) CWN3).
        apply evt_done. exists m3.
        split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact C3in| reflexivity].
      + intros ms' (m3 & MU3 & WM3 & MI3 & C3in & ->).
        assert (ST3s : stk psegsS m3 lo SP).
        { apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo SP ST2s MU3 WM3).
          cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
        assert (ST3c : stk psegsS m3 lo (SP + -16)).
        { apply (Frame.stk_transport_disjoint psegsS [(p + 48, p + 56)] m2 m3 lo (SP + -16) ST2x MU3 WM3).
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
          - clear - HLOD DI16. lia.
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
        assert (HPRE2 : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                          CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK 1
                          m3 s1' d1 LB (k :: LBL) (wz GI_80) (wz (SP + -16)) tp fc1 lo B).
        { replace (SP + -16) with (SP - 16) by lia_c.
          eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frame) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
            (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
            (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
            (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
            (GZ_TLS_CLIENT := CC.gzc_tls_client) (TLSB0 := gzi_tls_below) (STACK := GzWriteDS.GZINIT_DEPTH_P)
            (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
          - lia.
          - reflexivity.
          - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK; lia.
          - exact DIM.
          - exact PRE.
          - exact CP3.
          - intros a [[[]|[]]|Ha]. apply IBS. lia.
          - rewrite ED1. reflexivity.
          - rewrite ED1. reflexivity.
          - rewrite EA1. lia.
          - rewrite EA1. unfold GzWriteDS.GZINIT_TICKS_D in *. lia.
          - replace (SP - 16) with (SP + -16) by lia_c. exact ST3c.
          - unfold GI_80. vm_compute. reflexivity. }
        eapply implM_mono.
        { exact (GzMallocCalleeP.malloc_spec_zSP (wz GI_80) (wz (SP + -16)) gp tp u0 u1 u2 (wz p) s1 (wz W)
                   ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m3 s1' d1 LB (k :: LBL) W lo B
                   ltac:(rewrite unsigned_lit by lia_c; reflexivity) ltac:(lia_c) HPRE2). }
        intros [ro d2] s2' ms2 (v0 & v1 & v2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4
                                & LBL2 & ob & EM2 & CPm & MR2).
        exists m3. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact C3in|].
        split; [exact CP3|].
        exists v0, v1, v2, va1, va2, va3, va4, va5, va6, va7, v3, v4, v5, v6, F2, fc2, m4, LBL2, ob.
        split; [exact EM2|]. split; [exact CPm| exact MR2].
    -  
      intros [[bo fo]|] d2 s2' ms2 (m3 & MU3 & WM3 & MI3 & C3in & CP3 & v0 & v1 & v2 & va1 & va2 & va3 & va4 & va5 & va6
                                      & va7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4 & LBL2 & ob & EM2 & CPm & MR2);
        cbn [fst snd] in CPm, MR2.
      2: {  
           destruct MR2 as (-> & -> & ED2).
           exact (@gzi_m2f rc str_out GZ_STR_OUT_RO GZE DINIT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 m2 d1 s1' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 aa bi fi HMD Hrep HHV WW HNX HHEAP HSZ DZ PRE MU1 WM1 MI1 ST1 FR1 k CP EB junk EKA EKS ED1 CB2 HR HL HND HAUX HSPB HSYS HSTK HLOD HMI HSAP HTPS HERRP HSCH HATL HBRK HTP HSP16 HRA HFRM HB47 HPRL HLOC HS32 HAN0 HANT HCFG HIDS WK WX XA XB XC WMD W2 W8 WDR WSK WAG WRS WFN WZ0 WZN SPR PB pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HS Hc L1 L2 L3 L4 HRG Hrest HBF HMD2 HAP SWd W1 W0 DI16 DIM CP0 NXF USP16 FR2 S2 RH1 K01 K12 IBS SZC HB0 Hc2 IN0 OUT0 STR0 AV0 Hrest2 EA1 CP1 IBSk MI2 ST2x RHk ST2s SC2 EC2 RHV RPO RMD RFD RSZ RWT RDI CIN CDR CWN KA0 KA1 RP28 SWd1 d2 s2' ms2 m3 MU3 WM3 MI3 C3in CP3 v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F2 fc2 m4 EM2 CPm ED2). }
       
      destruct MR2 as (EBo & kb & junkb & ELB2 & EKAb & EKSb & ED2 & CBo). subst LBL2.
      assert (SWd2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by (rewrite ED2; exact SWd1).
       
      pose (X5 := fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                            \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))).
       
      assert (RLD : GzRunFacts.gz_runL 5 5 ZHooksD.G0
                      (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                                   {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                   (gz_level g) 8 31 8 (gz_strategy g))
                      ((gz_blks g ++ [bi]) ++ [bo])
                      (fun rd kept => GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) rd kept
                                      /\ exists gh gh', Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
                                           {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                           (gz_level g) 8 31 8 (gz_strategy g) gh = Prog.MRet (rd, gh'))).
      { apply GzWriteRunPf.gz_runL_wit_t, GzWriteRunPf.dinit14_runL. }
      destruct (RLD (ZHooksS.gs0 d2) SWd2) as (a1d & gh1d & es1d & E1d & _ & _ & _ & _ & _ & _ & _ & _ & _ & HR1d).
      pose (QD := fun (r : (option DeflateState.deflate_state * ZIface.ZRet) * DS) (s5x : PState) (ms5 : machine_state) =>
        exists m5 : mem,
          Frame.munch [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m4 m5
          /\ Frame.wmono psegsS m4 m5 /\ mem_inv psegsS m5
          /\ rw_cells psegsS m5 (p + 56) [C8 (wz ob)]
          /\ GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
               CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL X5 lo m s2' d2 m5 (kb :: k :: LBL) fc2 B
          /\ GzDeflInitCalleeS.dinit_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
               CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_bmap GzRepsC.gz_defrepC
               (wz GI_bc) (wz (SP + -16)) gp tp (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB (kb :: k :: LBL) (p + 136)
               lo B m5 d2 r s5x ms5
          /\ fst r = a1d).
      refine (GLS.gzl_seq raw_malloc raw_free psegsS (option DeflateState.deflate_state * ZIface.ZRet) (Z * gzst)
                ZHooksD.G0
                (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                             {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                             (gz_level g) 8 31 8 (gz_strategy g))
                _ d2 5 5 0 0 ((gz_blks g ++ [bi]) ++ [bo])
                (fun rd kept => GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) rd kept
                                /\ exists gh gh', Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
                                     {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                     (gz_level g) 8 31 8 (gz_strategy g) gh = Prog.MRet (rd, gh'))
                (fun rd => match fst rd with Some ds => ((gz_blks g ++ [bi]) ++ [bo]) ++ gz_def_blks ds
                                        | None => (gz_blks g ++ [bi]) ++ [bo] end)
                (fun _ => GzWriteRun.wrel g) s2' QD _ _ SWd2 RLD _ _ _ _).
      ++ intros [od zr] kept4 (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
         destruct od as [ds|].
         ** destruct DRL as (-> & RC & CK & GH & HD & DV).
            apply GzSizeInv.deflateInit2_14_wcfg in EQI. unfold GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi.
            cbv beta iota. rewrite RC, Z.eqb_refl.
            apply GzRunFacts.gz_runL_ret; [lia | lia |].
            unfold GzWriteRun.wrel. cbn [snd].
            split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
            --- split; [|split].
                +++ unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
                    split; [exact WMD|]. split; [exact W2|]. split; [exact W8|]. split; [exact WDR|]. split; [exact WSK|].
                    split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
                    split; [intros H; exfalso; first [ (clear - H W2; lia) | (clear - H W2; unfold W in *; lia) | lia ]|]. intros _. split; [reflexivity|].
                    split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                            split; [apply GzWriteRunPf.zlen_fresh; exact W0 | apply GzWriteRunPf.byte_list_fresh]|].
                    split; [left; split; [exact AV0 | left; reflexivity]|].
                    split; [intros H; exfalso; first [ (clear - H DZ; lia) | (idtac "DZSLOW"; lia) ]|]. intros _.
                    exists bo, (GzWrite_m.fresh_bytes fo (gz_want g)), (ZIface.zr_strm zr), ds, 0.
                    split; [reflexivity|]. split; [apply GzWriteRunPf.zlen_fresh; exact W1|].
                    split; [apply GzWriteRunPf.byte_list_fresh|].
                    split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|].
                    split; [exact HD|]. split; [reflexivity|].
                    split; [lia|]. split; [lia|]. split; [lia | lia].
                +++ exact XA.
                +++ split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
            --- cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
                eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
                eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
                apply GzWriteRunPf.blks_set_in. exact IN0.
         ** cbv beta iota.
            eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
              [lia | lia | lia | |].
            --- eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
            --- intros [] kept1 P1.
                eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
                  [lia | lia | lia | |].
                +++ eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
                    eapply Permutation_trans; [exact P1 | apply Permutation_sym, Permutation_cons_append].
                +++ intros [] kept2 P2.
                    apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2].
      ++ intros [[ds|] zr]; cbv beta iota zeta;
           [destruct (ZIface.zr_rc zr =? ZIface.Z_OK)|];
           repeat (cbv beta iota zeta;
                   first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                         | intros ?]
                         | GzWriteRunPf.lfr1 ]).
      ++  
         subst ms2.
         assert (RP90 : ret_pc (wz GI_80) = wz GI_80).
         { apply ret_pc_even; unfold GI_80; [split|]; vm_compute; first [discriminate | reflexivity]. }
         rewrite RP90.
         assert (IBSk2 : forall x, p <= x < p + 248 -> GC.gz_in_blks (LB ++ kb :: k :: LBL) x).
         { intros x Hx. destruct (IBS x Hx) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
           apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H]. }
         assert (K34 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                         rw_cells psegsS m3 A cs -> rw_cells psegsS m4 A cs).
         { intros A cs HI C.
           eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
             (GZ_RPRES_BLK := CC.gzc_rpres_blk); [exact CPm| | exact HTP| | exact C].
           - pose proof CP3 as ((_ & _ & _ & RH3 & _) & _). exact RH3.
           - intros a Ha. destruct (HI a Ha) as (k' & Hk' & Hr). split; [| intros []].
             exists k'. split; [| exact Hr]. apply in_app_or in Hk'.
             destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
         assert (K24 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                      GC.gz_in_blks (LB ++ LBL) a /\ ~ (p + 48 <= a < p + 56)) ->
                         rw_cells psegsS m2 A cs -> rw_cells psegsS m4 A cs).
         { intros A cs HI C. apply K34; [intros a Ha; exact (proj1 (HI a Ha))|].
           apply (rw_cells_agree psegsS m2 m3 A cs C WM3). intros a Ha.
           destruct (HI a Ha) as ((k' & Hk' & Hr) & Na).
           destruct (CC.gzc_rheap_below st (LB ++ LBL) m k' HR Hk') as (B0 & B1 & B2).
           apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by (clear - B0 B1 B2 Hr AH; lia).
           split; [clear - Na; lia| exact I]. }
          
         pose proof (GK.gzk_cells_nth psegsS m2 p _ 10%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as COUT.
         pose proof (GK.gzk_cells_nth psegsS m2 p _ 18%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CLV.
         pose proof (GK.gzk_cells_nth psegsS m2 p _ 19%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as CST.
         cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in COUT, CLV, CST.
         change (Z.of_nat 56) with 56 in COUT. change (Z.of_nat 96) with 96 in CLV. change (Z.of_nat 100) with 100 in CST.
         pose proof COUT as COUT4. apply K24 in COUT4;
           [| intros a Ha; cbn [cells_size csize c4 c8 Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha;
              split; [apply IBS; lia| lia]].
         pose proof CLV as CLV4. apply K24 in CLV4;
           [| intros a Ha; cbn [cells_size csize c4 c8 Nat.add] in Ha; change (Z.of_nat 4) with 4 in Ha;
              split; [apply IBS; lia| lia]].
         pose proof CST as CST4. apply K24 in CST4;
           [| intros a Ha; cbn [cells_size csize c4 c8 Nat.add] in Ha; change (Z.of_nat 4) with 4 in Ha;
              split; [apply IBS; lia| lia]].
          
         assert (CS2 : rw_cells psegsS m2 (p + 136)
                         (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))).
         { pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsS m2 p
                                (firstn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
                                (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                          ltac:(rewrite firstn_skipn; exact Hc2)) as (_ & H2).
           exact H2. }
         set (j0 := cells_bytes (firstn 5 (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                                              zr2))) ++ firstn 28 zr2).
         set (a8 := firstn 8 (skipn 28 zr2)). set (b8 := firstn 8 (skipn 36 zr2)).
         set (c8' := firstn 8 (skipn 44 zr2)). set (j1 := skipn 52 zr2).
         assert (CSB2 : rw_cells psegsS m2 (p + 136) [CB 64 j0; CB 8 a8; CB 8 b8; CB 8 c8'; CB 24 j1]).
         { assert (W5 : cells_wf (firstn 5 (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                                                   zr2)))).
           { cbn. repeat split. exact L3. }
           refine (gzi_same_bytes m2 (p + 136) _ _ _ _ _ CS2).
           - cbn [cells_wf cell_wf]. unfold j0, a8, b8, c8', j1.
             rewrite length_app, (cells_bytes_length _ W5).
             rewrite !firstn_length_le by (rewrite ?length_skipn, ?L4; lia). rewrite length_skipn, L4.
             cbn. repeat split.
           - unfold j0, a8, b8, c8', j1.
             replace (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
               with (firstn 5 (skipn 26 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
                     ++ [CB 76 zr2]) by reflexivity.
             rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- app_assoc. f_equal.
             assert (E1 : skipn 36 zr2 = skipn 8 (skipn 28 zr2)) by (rewrite skipn_skipn; reflexivity).
             assert (E2 : skipn 44 zr2 = skipn 8 (skipn 36 zr2)) by (rewrite skipn_skipn; reflexivity).
             assert (E3 : skipn 52 zr2 = skipn 8 (skipn 44 zr2)) by (rewrite skipn_skipn; reflexivity).
             rewrite E3, firstn_skipn, E2, firstn_skipn, E1, firstn_skipn, firstn_skipn. reflexivity.
           - reflexivity. }
         pose proof CSB2 as CSB4. apply K24 in CSB4;
           [| intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 112) with 112 in Ha;
              split; [apply IBS; lia| lia]].
         change [CB 64 j0; CB 8 a8; CB 8 b8; CB 8 c8'; CB 24 j1]
           with ([CB 64 j0] ++ CB 8 a8 :: [CB 8 b8; CB 8 c8'; CB 24 j1]) in CSB4.
         apply gzi_cb8_c8_in in CSB4. cbn [app] in CSB4.
         change [CB 64 j0; C8 (le_bytes_to_word a8); CB 8 b8; CB 8 c8'; CB 24 j1]
           with ([CB 64 j0; C8 (le_bytes_to_word a8)] ++ CB 8 b8 :: [CB 8 c8'; CB 24 j1]) in CSB4.
         apply gzi_cb8_c8_in in CSB4. cbn [app] in CSB4.
         change [CB 64 j0; C8 (le_bytes_to_word a8); C8 (le_bytes_to_word b8); CB 8 c8'; CB 24 j1]
           with ([CB 64 j0; C8 (le_bytes_to_word a8); C8 (le_bytes_to_word b8)] ++ CB 8 c8' :: [CB 24 j1]) in CSB4.
         apply gzi_cb8_c8_in in CSB4. cbn [app] in CSB4.
         set (wa := le_bytes_to_word a8) in CSB4. set (wb := le_bytes_to_word b8) in CSB4.
         set (wc := le_bytes_to_word c8') in CSB4.
         destruct (GK.gzk_cells_split psegsS m4 (p + 136) [CB 64 j0] (C8 wa) [C8 wb; C8 wc; CB 24 j1] CSB4)
           as (CJ0 & C200 & _).
         destruct (GK.gzk_cells_split psegsS m4 (p + 136) [CB 64 j0; C8 wa] (C8 wb) [C8 wc; CB 24 j1] CSB4)
           as (_ & C208 & _).
         destruct (GK.gzk_cells_split psegsS m4 (p + 136) [CB 64 j0; C8 wa; C8 wb] (C8 wc) [CB 24 j1] CSB4)
           as (_ & C216 & CJ1).
         cbn [cells_size csize Nat.add] in C200, C208, C216, CJ1.
         replace (p + 136 + Z.of_nat 64) with (p + 200) in C200 by lia.
         replace (p + 136 + Z.of_nat 72) with (p + 208) in C208 by lia.
         replace (p + 136 + Z.of_nat 80) with (p + 216) in C216 by lia.
         replace (p + 136 + Z.of_nat 80 + Z.of_nat 8) with (p + 224) in CJ1 by lia.
         pose proof HRG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLV & RST & _).
         unfold gz_s32 in RLV, RST.
         pose proof CPm as ((MI4 & _ & _ & RHm & _) & _).
         pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ kb RHm
                       ltac:(apply in_or_app; right; left; reflexivity)) as (KB0 & _ & _ & KB1 & _).
         rewrite EKAb in KB0, KB1.
          
         pose (Pd := fun ms' : machine_state => exists m5 : mem,
           Frame.munch [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m4 m5
           /\ Frame.wmono psegsS m4 m5 /\ mem_inv psegsS m5
           /\ rw_cells psegsS m5 (p + 56) [C8 (wz ob)] /\ rw_cells psegsS m5 (p + 200) [C8 (wz 0)]
           /\ rw_cells psegsS m5 (p + 208) [C8 (wz 0)] /\ rw_cells psegsS m5 (p + 216) [C8 (wz 0)]
           /\ ms' = MS (mkR (wz GI_bc) (wz (SP + -16)) gp tp v0 v1 v2 (wz p) s1 (wz (p + 136)) (wz (gz_level g)) (wz 8)
                          (wz 31) (wz 8) (wz (gz_strategy g)) (wz AddrPS.a_gz_init_2) (wz 112)
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
                     F2 (wz AddrPS.f_deflateInit2_) fc2 None m5 (seg_rom psegsS)).
         apply (implM_evt psegsS _ s2' _ Pd).
         { apply (gi_m2ok _ p ob (gz_level g) (gz_strategy g) (wz oa) wa wb wc m4 F2 fc2 (wz GI_80) (wz (SP + -16)) gp tp
                    v0 v1 v2 s1 va1 va2 va3 va4 va5 va6 va7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                    ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) RLV RST MI4 COUT4 CLV4 CST4 C200 C208 C216).
           intros m5 MU5 WM5 MI5 C56 Z200 Z208 Z216. apply evt_done. exists m5.
           split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact C56|].
           split; [exact Z200|]. split; [exact Z208|]. split; [exact Z216| reflexivity]. }
         intros ms' (m5 & MU5 & WM5 & MI5 & C56 & Z200 & Z208 & Z216 & ->).
          
         assert (FR3 : rw_cells psegsS m3 (SP + -16) [C8 s0; C8 ra]).
         { apply (rw_cells_agree psegsS m2 m3 _ _ FR2 WM3). intros a Ha.
           replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
           apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
         assert (FR4 : rw_cells psegsS m4 (SP + -16) [C8 s0; C8 ra]).
         { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
             (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CPm| exact USP16| | exact FR3].
           intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
           split; [intros []|]. apply NXF. lia. }
         pose proof (stk_of_rw_cells psegsS m4 (SP + -16) _ FR4) as S4.
         replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S4 by reflexivity.
         replace (SP + -16 + 16) with SP in S4 by lia_c.
         assert (EA2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
         { rewrite ED2. cbn [DState.d_alloc_n DState.sd_alloc_n DState.sd_t DState.sd_blocks].
           rewrite GzMallocCalleeP.m32_smallP; [reflexivity|]. rewrite EA1.
           unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia. }
         assert (CP4b : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                          (fun a => ((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) lo m s2' d2 m4 (kb :: k :: LBL)
                          fc2 B).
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
           - exact CP3.
           - intros a [[[]|[]]|Hw]. apply IBS. lia.
           - intros i Hi [[[]|[]]|Hw].
             apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR (IBS (bv_unsigned tp - 48 + i) ltac:(lia_c))).
             rewrite HTP. lia.
           - rewrite ED1. reflexivity.
           - rewrite ED1. reflexivity.
           - rewrite EA1. lia.
           - rewrite EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
           - replace (SP - 16) with (SP + -16) by lia_c. exact CPm.
           - replace (SP - 16) with (SP + -16) by lia_c. exact S4. }
         pose proof CP4b as ((_ & ST4s & _ & _ & _ & _ & SC4 & EC4 & _) & _).
         pose proof CPm as ((_ & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia_c.
         pose proof (DrvAgree.magree_of_munch psegsS
                       [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m4 m5 MU5 WM5) as AGW5.
         assert (ST5s : stk psegsS m5 lo SP).
         { apply (Frame.stk_transport_disjoint psegsS _ m4 m5 lo SP ST4s MU5 WM5).
           cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
         assert (ST5c : stk psegsS m5 lo (SP + -16)).
         { apply (Frame.stk_transport_disjoint psegsS _ m4 m5 lo (SP + -16) ST4c MU5 WM5).
           cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
         assert (CP5b : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL X5 lo m s2' d2 m5 (kb :: k :: LBL)
                          fc2 B).
         { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
             (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsys) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
             (GZ_RHEAP_TSYS := CC.gzc_rheap_tsys) (GZ_RPRES_TRANS := CC.gzc_rpres_trans)
             (GZ_RPRES_X := CC.gzc_rpres_x) (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsys)
             (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_DSTATE := CC.gzc_sched_dstate)
             (GZ_SCHED_FRAME := CC.gzc_sched_frame) (GZ_TSYS_BELOW := CC.gzc_tsys_below) (d2 := d2).
           - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP4b|].
             intros a Ha. left. exact Ha.
           - exact HTP.
           - exact HATL.
           - clear - HLOD DI16. lia.
           - exact HSPB.
           - intros k2 Hk2. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
           - exact WM5.
           - exact MI5.
           - exact ST5s.
           - intros x Hs HX Ht. apply MU5. cbn [outside].
             repeat split; try exact I; intros Hw; apply HX;
               (split; first [ (unfold X5; right; clear - Hw; lia) | (apply IBSk2; clear - Hw; lia)
                             | (idtac "CHSLOW"; unfold X5; right; lia) | (idtac "CHSLOW"; apply IBSk2; lia) ]).
           - eapply SysCellsP.sys_cells_magree; [exact AGW5| | exact SC4].
             intros a Ha. cbn [outside]. repeat split; try exact I; intros Hw;
               apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))); left; exact Ha.
           - apply (DrvAgree.rw_cells_magree psegsS _ m4 m5 _ _ AGW5 EC4). intros a Ha.
             cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
             cbn [outside]. repeat split; try exact I; intros Hw;
               apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia)));
               rewrite <- HTP; right; left; exact Ha.
           - reflexivity.
           - reflexivity.
           - reflexivity.
           - reflexivity. }
          
         assert (HPRE5b : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                            CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 ZdStmtDP.ZD_STACK_P
                            GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS
                            m5 s2' d2 LB (kb :: k :: LBL) (wz GI_bc) (wz (SP + -16)) tp fc2 lo B).
         { replace (SP + -16) with (SP - 16) by lia_c.
           eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frame) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
             (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
             (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
             (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
             (GZ_TLS_CLIENT := CC.gzc_tls_client) (TLSB0 := gzi_tls_below) (STACK := GzWriteDS.GZINIT_DEPTH_P)
             (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
           - lia.
           - reflexivity.
           - first [ (apply Z.leb_le; vm_compute; reflexivity) | (unfold ZdStmtDP.ZD_STACK_P; lia) ].
           - first [ (apply Z.leb_le; vm_compute; reflexivity) | (unfold ZdStmtDP.ZD_STACK_P; lia) ].
           - exact PRE.
           - exact CP5b.
           - intros a [[[[[]|[]]|Ha]|[]]|[Ha|Ha]]; apply IBS; lia.
           - rewrite ED2, ED1. reflexivity.
           - rewrite ED2, ED1. reflexivity.
           - rewrite EA2, EA1. lia.
           - rewrite EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
           - replace (SP - 16) with (SP + -16) by lia_c. exact ST5c.
           - unfold GI_bc. vm_compute. reflexivity. }
         idtac "SOMEH1p".
          
         assert (CJ0m : rw_cells psegsS m5 (p + 136) [CB 64 j0]).
         { apply (DrvAgree.rw_cells_magree psegsS _ m4 m5 _ _ AGW5 CJ0). intros a Ha.
           cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 64) with 64 in Ha.
           cbn [outside]. repeat split; try exact I; intros Hw; clear - Ha Hw; lia. }
         assert (CJ1m : rw_cells psegsS m5 (p + 224) [CB 24 j1]).
         { apply (DrvAgree.rw_cells_magree psegsS _ m4 m5 _ _ AGW5 CJ1). intros a Ha.
           cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 24) with 24 in Ha.
           cbn [outside]. repeat split; try exact I; intros Hw; clear - Ha Hw; lia. }
         assert (CE5 : rw_cells psegsS m5 (p + 136) [CB 64 j0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 j1]).
         { change [CB 64 j0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 j1]
             with ([CB 64 j0] ++ C8 (wz 0) :: [C8 (wz 0); C8 (wz 0); CB 24 j1]).
           apply GK.gzk_cells_join; [exact CJ0m| |].
           - cbn [cells_size csize Nat.add].
             match goal with |- rw_cells _ _ ?A _ => replace A with (p + 200) by lia end. exact Z200.
           - change [C8 (wz 0); C8 (wz 0); CB 24 j1] with ([C8 (wz 0)] ++ C8 (wz 0) :: [CB 24 j1]).
             apply GK.gzk_cells_join.
             + cbn [cells_size csize Nat.add].
               match goal with |- rw_cells _ _ ?A _ => replace A with (p + 208) by lia end. exact Z208.
             + cbn [cells_size csize Nat.add].
               match goal with |- rw_cells _ _ ?A _ => replace A with (p + 216) by lia end. exact Z216.
             + cbn [cells_size csize Nat.add].
               match goal with |- rw_cells _ _ ?A _ => replace A with (p + 224) by lia end. exact CJ1m. }
         assert (PPAL : 0 < p /\ p mod 8 = 0).
         { destruct HS as (kh0 & Lkh0 & Akh0 & _).
           destruct (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m kh0 HR
                       ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lkh0))) as (KP0 & KM16 & _).
           rewrite Akh0 in KP0, KM16. split; [exact KP0|]. clear - KM16. lia. }
         destruct PPAL as (PPOS0 & PAL0).
         assert (PM8 : (p + 136) mod 8 = 0).
         { replace (p + 136) with (p + 17 * 8) by lia. rewrite Z_mod_plus_full. exact PAL0. }
         assert (PBK : exists k', In k' (LB ++ kb :: k :: LBL) /\ blk_addr k' <= p + 136
                                  /\ p + 136 + 112 <= blk_addr k' + blk_size k').
         { destruct HS as (kh & Lkh & Akh & Skh). exists kh.
           split; [apply in_or_app; right; right; right; exact (LibBlkMap.bmap_In _ _ _ _ Lkh)|].
           split; clear - Akh Skh; lia. }
         assert (PP5 : 0 < p + 136) by (clear - PPOS0; lia).
         idtac "SOMEH1q".
         eapply implM_mono.
         { exact (GLS.gzl_implM_leaves psegsS _
                    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                                    {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                    (gz_level g) 8 31 8 (gz_strategy g)))
                    d2 s2' _ _ _
                    (DINIT (wz GI_bc) (wz (SP + -16)) gp tp v0 v1 v2 (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                       F2 fc2 m5 s2' d2 LB (kb :: k :: LBL) (p + 136) (gz_level g) (gz_strategy g) lo B j0 j1
                       CE5 PM8 PP5 PBK RLV RST HPRE5b)
                    (GLS.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0
                       (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                                    {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                    (gz_level g) 8 31 8 (gz_strategy g))
                       d2 a1d gh1d E1d)). }
         intros r5 s5x ms5 [HP HLV]. try unfold QD.
         exists m5. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact C56|].
         split; [exact CP5b|]. split; [exact HP| exact (proj1 HLV)].
      ++ idtac "SOMEH2".
         intros [od zr] d3 s3' ms3 HQ.
          
         exact (@gzi_dcont rc str_out GZ_STR_OUT_RO GZE DINIT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 m2 d1 s1' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 aa bi fi HMD Hrep HHV WW HNX HHEAP HSZ DZ PRE MU1 WM1 MI1 ST1 FR1 k CP EB junk EKA EKS ED1 CB2 HR HL HND HAUX HSPB HSYS HSTK HLOD HMI HSAP HTPS HERRP HSCH HATL HBRK HTP HSP16 HRA HFRM HB47 HPRL HLOC HS32 HAN0 HANT HCFG HIDS WK WX XA XB XC WMD W2 W8 WDR WSK WAG WRS WFN WZ0 WZN SPR PB pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HS Hc L1 L2 L3 L4 HRG Hrest HBF HMD2 HAP SWd W1 W0 DI16 DIM CP0 NXF USP16 FR2 S2 RH1 K01 K12 IBS SZC HB0 Hc2 IN0 OUT0 STR0 AV0 Hrest2 EA1 CP1 IBSk MI2 ST2x RHk ST2s SC2 EC2 RHV RPO RMD RFD RSZ RWT RDI CIN CDR CWN KA0 KA1 RP28 SWd1 bo fo d2 s2' ms2 m3 MU3 WM3 MI3 C3in CP3 v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F2 fc2 m4 ob EM2 kb CPm EBo junkb EKAb EKSb ED2 CBo SWd2 RLD a1d gh1d es1d E1d HR1d od zr d3 s3' ms3 HQ).
  Qed.
End GzInitDir0P.
