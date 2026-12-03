(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadRun GzRdOpsMF GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzRdOpsP GzErrNullP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP GzGetcEntryP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunW2 GzRdSFuel GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcMachP GzGetcReadCallP GzGetcBytesP GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzRocDS GzWriteDS GzReadFrameP PrelroKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzReadRunW2Pf RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SB := AddrPS.d_fabsent.
#[local] Abbreviation PS := DPSImg.psegsS.

 
Local Definition hide (P : Prop) : Prop := P.
Local Ltac hideH H := let T := type of H in change (hide T) in H.
Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma rdk_frame_split : forall segs (m : mem) A j (a b : word),
  rw_cells segs m A [CB 16 j; C8 a; C8 b] ->
  exists j0 j1, rw_cells segs m A [CB 15 j0] /\ rw_cells segs m (A + 15) [CB 1 [j1]] /\ rw_cells segs m (A + 16) [C8 a; C8 b].
Proof.
  intros segs m A j a b H.
  pose proof H as [[[Hl _] _] _]. cbn in Hl.
  pose proof (rw_cells_split_CB segs m A [] 16 j [C8 a; C8 b] [15; 1]%nat H eq_refl) as H2.
  cbn [app mk_CB_cells] in H2.
  destruct (skipn 15 j) as [|x r] eqn:E.
  { pose proof (skipn_length 15 j) as SL. rewrite E in SL. cbn in SL. lia. }
  cbn [firstn] in H2.
  exists (firstn 15 j), x.
  pose proof (proj1 (rw_cells_app segs m A [CB 15 (firstn 15 j)] _) H2) as [Ha Hr].
  cbn [cells_size csize] in Hr. replace (A + Z.of_nat (15 + 0)) with (A + 15) in Hr by lia.
  pose proof (proj1 (rw_cells_app segs m (A + 15) [CB 1 [x]] _) Hr) as [Hb Hc].
  cbn [cells_size csize] in Hc. replace (A + 15 + Z.of_nat (1 + 0)) with (A + 16) in Hc by lia.
  exact (conj Ha (conj Hb Hc)).
Qed.

Section W.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZGETC_DEPTH_S : Z.
  Hypothesis HDEPTH : 32 <= GZGETC_DEPTH_S.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc PS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME PS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc PS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc PS rpresS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc PS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc PS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc PS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME PS gz_infrep.
   
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable GZREAD_DEPTH_S : Z.
  Hypothesis HD0 : 0 <= GZREAD_DEPTH_S.
  Hypothesis HD1 : GZREAD_DEPTH_S + 32 <= GZGETC_DEPTH_S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_ABOVE : forall m1 m2 : mem, prelro0S m1 -> (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) ->
    prelro0S m2.
  Hypothesis GZ_RPRES_SHIFT : @GzDpostSeqP.GZ_RPRES_SHIFT rc rpresS.
  Hypothesis HGREAD : @GzReadPW2.gz_read_stmtPW2 rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_read GZREAD_DEPTH_S.
  Hypothesis RUNW2 : GzReadRunW2.gz_read_runW2_stmt.
   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis HE0 : 0 <= GZERROR_STACK_S.
  Hypothesis HE1 : GZERROR_STACK_S + 32 <= GZGETC_DEPTH_S.
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  Theorem gzgetc_WRK :
    @GzRdOpsP.gzgetc_stmtWRK rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep AddrPS.f_gzgetc GZGETC_DEPTH_S.
  Proof using BMAPIN FDH FIH GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_HEAP_APART_XSYS GZ_PRELRO_ABOVE GZ_PRELRO_FRAME GZ_PRELRO_RPRES
    GZ_RAUXV_FRAME GZ_RAUXV_HSTORE GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_HSTORE GZ_RHEAP_NODUP
    GZ_RHEAP_TLS GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_SHIFT GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X
    GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT HD0 HD1 HDEPTH HE0 HE1 HGERR HGREAD RPRES_REFL RUNW2 TLSB0.
    intros p g f sf Hf Hsf.
     
    destruct (Z.eq_dec (gz_again g) 0) as [Ag0|Ag0];
      [| exact (GzGetcAgainP.gzgetc_WRK_again RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                  gz_defrep gz_infrep GZGETC_DEPTH_S HDEPTH BMAPIN GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME
                  GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
                  GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN FDH FIH rclientS GZREAD_DEPTH_S HD0 HD1 GZ_RPRES_CLIENT
                  GZ_RCLIENT_ABOVE GZ_PRELRO_ABOVE GZ_RPRES_SHIFT HGREAD RUNW2 str_out GZERROR_STACK_S HE0 HE1 HGERR
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS GZ_RPRES_LIST GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_RHEAP_NODUP
                  p g f sf Hf Hsf Ag0)].
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep Hin Hh Hdp _ _.
    destruct Hh as (Hrh & Hrdw & Hmsg & Hcopy & Hea & Hzl & Hbnd).
    hideH Hzl.
    unfold GzRdOpsP.no_args3r in Hargs. destruct Hargs as [Ha0 Hp].
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & Hhow & Hbuf & Hh0 & Hnx & Hav & Hni & Hsk & Hag01 & Hef01 & Hpa01 & Hgz & Hsz & Hwant & Hsize & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmw & Hap).
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) eqn:EA.
    -  
      apply andb_prop in EA. destruct EA as [EA Eh]. apply andb_prop in EA. destruct EA as [Es Eg].
      apply Z.eqb_eq in Eg. apply Z.eqb_eq in Eh.
      pose proof (GzGetcEntryP.serious_ne g Es) as [N0 N5].
      apply GzRdOpsNrP.nr_implM with (r := (-1, g)).
      { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, Es, Eg, Eh. reflexivity. }
      apply (GzGetcEntryP.gzgetc_A_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 Hm
               (rdk_ranges_err g Hrg) N0 N5 Eg Eh Hc L1 L2 L3 L4).
      intros a1' a2' a3'.
      exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
      split; [reflexivity|].
      split; [exact (@GzRdOpsNrP.nr_post rc SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       RPRES_REFL _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre)|].
      split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
      split; [unfold GzRdOpsP.rdo_hpostWRK; exact (conj Hrep (conj Hrh (conj Hrdw Hcopy)))|].
      cbn [fst]. lia.
    - destruct (Z.eq_dec (gz_again g) 0) as [Ag|Ag]; [destruct (Z.eq_dec (gz_have g) 0) as [Hz|Hz]|].
      +  
        clear Hni Hgz Hsz Hag01 Hef01 Hpa01. hideH Hcopy. hideH Hea. hideH Hbf. hideH Hmw.
        pose proof Hrdw as (HWB & HWQ & HWU).
         
        apply (GzErrNullP.zliftS_run_eq _ (fun hk => ZIface.sbind
                 (GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 1 g)
                 (fun r => match fst r with b :: _ => ZIface.sret (b, snd r) | [] => ZIface.sret (-1, snd r) end))).
        { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, EA.
          unfold GzRdOpsM.gz_again_clear. rewrite Ag. cbn -[GzReadM.gz_read_m]. rewrite Hz.
          cbn -[GzReadM.gz_read_m]. reflexivity. }
         
        pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
        pose proof (rdk_word_of_unsigned sp (bv_unsigned sp) eq_refl) as SPE.
        remember (bv_unsigned sp) as q eqn:EQ in *.
        subst sp.
        assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
        pose proof Hpre as PRE.
        destruct Hpre as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPv) & HERRP & HSCH
                           & HATOP & HBRK)
                          & (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
        rewrite USP in HSTK, HLOD, HSP16, HSPB.
        clear HSAP.
        pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
        destruct Hs as (kS & LkS & AkS & SkS).
        pose proof Hin as (HNDb & HINb & HIDb).
        assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
        destruct (HINb _ ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
        destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
        assert (GFP : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP).
        { intros a [Ha|(b & k & Ib & Nb & Lb & Hk)]; [lia|].
          destruct (HINb _ Ib) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
          destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
         
        to_evtP.
        apply (GzGetcEntryP.gzgetc_B_prefix ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                 zr2 _ Ha0 Hp Hm (rdk_ranges_err g Hrg) (or_introl Ag) ltac:(lia) ltac:(rewrite EA; reflexivity)
                 Hc L1 L2 L3 L4).
        intros a2' a3'.
        apply (GzGetcMachP.gzgetc_frame_machine ra gp tp t0 t1 t2 s0 s1 a0 a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                 Ha0 Hm (or_introl Ag) Hc L1 L2 L3 L4 HSTK ltac:(lia) SPR ltac:(lia) HMI).
        intros m1 j a1' MU WM MI1 ST1 FR1 Hc1.
        replace (gz_again g =? 0) with true by (rewrite Ag; reflexivity).
        cbv beta iota.
        destruct (rdk_frame_split PS m1 (q - 32) j s0 ra FR1) as (j0 & j1 & FRa & FRb & FRc).
        replace (q - 32 + 15) with (q - 17) in FRb by lia. replace (q - 32 + 16) with (q - 16) in FRc by lia.
         
        assert (S16 : (q - 32) mod 16 = 0).
        { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
        assert (MU' : munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1) by (rewrite USP; exact MU).
        assert (TR : GzReadPW2.GZREAD_TICKS_W <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
        assert (RA2 : bv_unsigned (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) mod 2 = 0) by (vm_compute; reflexivity).
        assert (CPR : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZREAD_DEPTH_S
                        GzReadPW2.GZREAD_TICKS_W m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) (Z_to_bv 64 (q - 32)) tp fc
                        lo B).
        { pose proof (GzErrNullP.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_S
                        GzRdOpsP.GZGETC_TICKS_W 32 GZREAD_DEPTH_S GzReadPW2.GZREAD_TICKS_W m m1 st d LB LBL ra
                        (Z_to_bv 64 (AddrPS.f_gzgetc + 156)) (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) HD0 ltac:(lia) TR PRE (fun x H => GzErrNullP.munch1w m m1 _ _ x MU' H)
                        (GzErrNullP.magree1 _ _ _ _ MU' WM) WM MI1) as CL.
          rewrite USP in CL. exact (CL ST1 S16 RA2). }
         
        assert (REP1 : GzReadP.rep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d) LBL) p g).
        { unfold GzReadP.rep. apply (GzStateP.gzrep_agree PS gz_defrep gz_infrep m m1 _ _ p g FDH FIH Hrep WM).
          - intros b _. reflexivity.
          - intros a Ha. pose proof (GFP a Ha) as A0.
            apply (GzErrNullP.munch1w m m1 (q - 32) q (wa a) MU). rewrite Mem.wa_unsigned by lia. lia. }
         
        pose proof (GzGetcBytesP.gz_read_runL_bytes 8 8 (gz_blks g) (GzReadRun.rrelW g) f sf 1 g
                      (GzGetcBytesP.rd_rbc_of g ltac:(destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                         & _ & _ & _ & _ & _ & _ & _ & HB & _); exact HB) HWB Hrh)
                      (RUNW2 g f sf 1 ltac:(lia) (conj Hrh Hmsg) Hrdw)) as RL.
        eapply (GzGetcReadCallP.gzgetc_read_callP RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                  rclientS gz_defrep gz_infrep GZREAD_DEPTH_S GZ_RHEAP_BELOW GZ_SCHED_BELOW TLSB0 GZ_RPRES_CLIENT
                  GZ_RCLIENT_ABOVE BMAPIN GZ_PRELRO_ABOVE HGREAD f sf 8 8 (gz_blks g) _ m1 st d LB LBL ra
                  (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6 F fc lo B q p g j0 j1 s0 ra _ HD0 CPR SPR HSPB ltac:(rewrite unsigned_lit by lia; reflexivity)
                  FRa FRb FRc Ha0 REP1 Hin Hz
                  (conj Hrh (conj HWQ (conj HWU (conj Hmsg (conj HWB (conj Hcopy (conj Hea (conj Hbnd Hzl))))))))
                  Hdp Hf Hsf RL
                  (fun a kept H => proj2 H)).
        intros res d2 st2 m2 LBL2 F2 fc2 t0' t1' t2' b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' j1' CP2 LK2 HP2 BB2 MK2 FR2a FR2b
               FR2c (kept & RR) SC2 CF2.
        exists t0', t1', t2', (Z_to_bv 64 (match fst res with b :: _ => b | [] => -1 end)), b2, b3, b4, b5, b6, b7,
               t3', t4', t5', t6', F2, fc2, m2, LBL2.
        split; [reflexivity|].
        assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
        pose proof CP2 as ((MI2 & _) & _).
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZGETC_DEPTH_S GzRdOpsP.GZGETC_TICKS_W
                    m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc2 lo B m1 m2 m2 _ _ st2 d2 LBL2
                    PRE _ _ WM CP2 _ (Frame.wmono_refl _ _) MI2 _ _).
          - rewrite USP, USPK. lia.
          - intros x H1 _. rewrite USP, USPK in H1.
            apply (GzErrNullP.munch1w m m1 (q - 32) q x MU). lia.
          - intros x _ _. reflexivity.
          - rewrite USP, USPK.
            assert (FRall : rw_cells PS m2 (q - 32) [CB 15 j0; CB 1 [j1']; C8 s0; C8 ra]).
            { apply (proj2 (rw_cells_app PS m2 (q - 32) [CB 15 j0] _)). split; [exact FR2a|].
              cbn [cells_size csize]. replace (q - 32 + Z.of_nat (15 + 0)) with (q - 17) by lia.
              apply (proj2 (rw_cells_app PS m2 (q - 17) [CB 1 [j1']] _)). split; [exact FR2b|].
              cbn [cells_size csize]. replace (q - 17 + Z.of_nat (1 + 0)) with (q - 16) by lia. exact FR2c. }
            pose proof (Frame.stk_of_rw_cells PS _ _ _ FRall) as SK. cbn [cells_size csize] in SK.
            replace (q - 32 + Z.of_nat (15 + (1 + (8 + (8 + 0))))) with q in SK by lia. exact SK.
          - intros a [H|H]; [left; left; exact H| right; rewrite USP, USPK; unfold GzReadP.in_buf in H; lia]. }
        split; [exact LK2|].
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        destruct HP2 as ((REP2 & RH2) & WQ2 & UI2 & CO2).
        destruct RR as ((_ & RDW2) & BY2).
        split; [exact (conj REP2 (conj RH2 (conj RDW2 CO2)))|].
        destruct (fst res) as [|b r] eqn:EF; [lia|].
        inversion BY2 as [|x l Hb _]. lia.
      +  
        assert (Hh : 0 < gz_have g) by lia.
        specialize (Hnx Hh).
        clear Hea Hzl Hag01 Hef01 Hpa01 Hni Hgz Hsz. hideH Hcopy. hideH Hbf. hideH Hmw.
        assert (E0 : (gz_have g =? 0) = false) by (apply Z.eqb_neq; exact Hz).
        assert (HBY : gz_bytes_ok g).
        { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB & _).
          exact HB. }
        pose proof (GzRdOpsMF.take1_byte g Hrh HBY Hh) as BY.
         
        apply GzRdOpsNrP.nr_implM with (r := (GzRdOpsM.gz_out_at g (gz_next g), GzRdOpsM.gz_take1 g)).
        { unfold GzRdOpsM.gzgetc_m. rewrite Hm, Z.eqb_refl, E0, andb_false_r.
          unfold GzRdOpsM.gz_again_clear. rewrite Ag. cbn. rewrite E0. reflexivity. }
         
        pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
        pose proof (rdk_word_of_unsigned sp (bv_unsigned sp) eq_refl) as SPE.
        remember (bv_unsigned sp) as q eqn:EQ in *.
        subst sp.
        assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
        pose proof Hpre as PRE.
        destruct Hpre as ((HRH & HLREL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPv) & HERRP & HSCH
                           & HATOP & HBRK)
                          & (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
        rewrite USP in HSTK, HLOD, HSP16.
        clear HSAP.
        pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
         
        destruct Hs as (kS & LkS & AkS & SkS).
        destruct Hin as (HNDb & HINb & HIDb).
        assert (ISELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn [app]; left; reflexivity).
        destruct (HINb _ ISELF) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
        destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH IkS) as (BS0 & BS1 & BS2).
        assert (OWN : forall b, In b (GzStateP.gz_owned g) -> In b (gz_blks g)).
        { intros b Hb. unfold GzStateP.gz_owned, gz_blks in Hb. cbn [app tl] in Hb.
          unfold gz_blks. cbn [app]. right. exact Hb. }
         
        assert (Hsz0 : 0 < gz_size g) by lia.
        destruct Hbuf as [(Hz0 & _ & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
        destruct Hrest as (Hpb & Hpc & Hmsg' & Hbo & Hstrm).
        assert (HB1 : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
        destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
        unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
        replace (0 <? gz_have g) with true in HBO by (symmetry; apply Z.ltb_lt; exact Hh). cbn [fst snd] in HBO.
        pose proof (rdk_live_byte PS m _ bo oo oa (gz_next g) (gz_have g) HBO Hh) as HBT.
        destruct HBO as ((kO & LkO & AkO & SkO) & _ & _ & _).
        pose proof (GzStateP.in_owned_out g bo oo Hout) as IOo.
        destruct (HINb _ (OWN _ IOo)) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
        destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kO HRH IkO) as (BO0 & BO1 & BO2).
        pose proof (Hap bo kO IOo LkO) as APo. rewrite AkS in *.
        assert (HNL : GzStateP.gz_next_live g = true).
        { unfold GzStateP.gz_next_live, GzStateP.gz_rd. rewrite Hm, Z.eqb_refl. apply Z.ltb_lt. exact Hh. }
         
        apply (GzGetcEntryP.gzgetc_B_prefix ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                 zr2 _ Ha0 Hp Hm (rdk_ranges_err g Hrg) (or_introl Ag) ltac:(lia) ltac:(rewrite E0, andb_false_r; reflexivity)
                 Hc L1 L2 L3 L4).
        intros a2' a3'.
        apply (GzGetcEntryP.gzgetc_fast_machine ra gp tp t0 t1 t2 s0 s1 a0 a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 _ _ Ha0 Hm Ag ltac:(lia) Hc L1 L2 L3 L4 HNL HBT ltac:(lia) ltac:(lia) HSTK ltac:(lia) SPR ltac:(lia)
                 ltac:(lia) HMI).
        intros m' a1' a2'' a3'' a4' MU WM MI' ST' C0 C4 C16 C24 CB.
        clear APo.
        exists t0, t1, t2, a1', a2'', a3'', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
         
        assert (EB : bv_unsigned (Z_to_bv 8 (nth (Z.to_nat (gz_next g)) oo 0)) = GzRdOpsM.gz_out_at g (gz_next g)).
        { unfold GzRdOpsM.gz_out_at in *. rewrite Hout in *. rewrite Z_to_bv_unsigned.
          unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact BY. }
        split; [rewrite EB; reflexivity|].
         
        assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
        assert (S16 : (q - 32) mod 16 = 0).
        { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
        destruct (Frame.stk_split PS m lo (q - 32) q HSTK ltac:(lia)) as [STK1 _].
        assert (TW : 0 <= GzRdOpsP.GZGETC_TICKS_W) by (vm_compute; discriminate).
        assert (CPK : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m st d LB LBL
                        ra (Z_to_bv 64 (q - 32)) tp fc lo B).
        { pose proof (GzErrNullP.cpre_lower RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME
                        GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZGETC_DEPTH_S
                        GzRdOpsP.GZGETC_TICKS_W 32 0 0 m m st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                        ltac:(lia) ltac:(lia) ltac:(lia) TW PRE (fun x _ => eq_refl)
                        (GzErrNullP.magree1 _ _ _ _ (Frame.munch_refl _ _) (Frame.wmono_refl _ _))
                        (Frame.wmono_refl _ _) HMI) as CL.
          rewrite USP in CL. exact (CL STK1 S16 HRA). }
        pose proof (GzDpostSeqP.gz_call_post_frame PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                      prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                      0 0 m st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m (fun _ => False) CPK
                      ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) HMI
                      ltac:(rewrite USPK; exact STK1)) as CPF.
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_w PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZGETC_DEPTH_S GzRdOpsP.GZGETC_TICKS_W m st d LB LBL
                    ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc lo B m m m' (fun _ => False) _ st d LBL
                    PRE _ _ (Frame.wmono_refl _ _) CPF _ WM MI' _ _).
          - rewrite USP, USPK. lia.
          - intros x _ _. reflexivity.
          - intros x H1 H2. rewrite USP, USPK in H1.
            apply (GzErrNullP.munch2w m m' (q - 32) q p (p + 24) x MU H1).
            intros H3. apply H2. split; [left; left; lia|].
            exists kS. split; [exact IkS| lia].
          - rewrite USP, USPK. exact (proj2 (Frame.stk_split PS m' lo (q - 32) q ST' ltac:(lia))).
          - intros a []. }
        split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
         
        unfold GzRdOpsP.rdo_hpostWRK. cbn [fst snd].
        rewrite (swrap32_small (gz_have g)) in C0 by lia.
        replace (gz_have g + -1) with (gz_have g - 1) in C0 by lia.
        assert (AG : forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp (bmapS (DState.d_blocks d) LBL)
                                                    (GzStateP.gz_owned g) a) ->
                       ~ GzStateP.gz_state_w p a -> m' (wa a) = m (wa a)).
        { intros a Ha Hw.
          assert (A0 : 0 <= a < ATOP).
          { destruct Ha as [Ha|(b & k & Ib & Lb & Hk)]; [lia|].
            destruct (HINb _ (OWN _ Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
            destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH Ik) as (K0 & K1 & K2). lia. }
          apply (GzErrNullP.munch2w m m' (q - 32) q p (p + 24) (wa a) MU); rewrite Mem.wa_unsigned by lia; [lia|].
          intros H. apply Hw. unfold GzStateP.gz_state_w. left. lia. }
        split.
        { split.
          - unfold GzReadP.rep.
            exact (rdk_rep_take1 PS gz_defrep gz_infrep m m' _ p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                     zr1 zr2 FDH FIH (ex_intro _ kS (conj LkS (conj AkS SkS))) L1 L2 L3 L4 Hrg
                     (conj Hpb (conj Hpc (conj Hmsg' (conj Hbo Hstrm)))) Hbf Hmw Hap Hm Hh WM AG C0 C4 C16 C24).
          - split; [exact (GzRdOpsMF.take1_rhinv g Hrh Hh)|].
            split; [exact (GzRdOpsMF.take1_rdW g Hrdw)| exact (GzRdOpsMF.take1_copy g Hcopy)]. }
        lia.
      +  
        contradiction.
  Qed.
End W.



Theorem gzgetc_WRK_C {rc : runConstT} (D : Z) :
  GzRocDS.GZREAD_DEPTH_P + 32 <= D -> GzWriteDS.GZERROR_DEPTH_P + 32 <= D ->
  @GzReadPW2.gz_read_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
    GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC
    AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P ->
  @GzRdOpsP.gzgetc_stmtWRK rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
    GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzgetc D.
Proof.
  intros HDR HDE HGREAD.
  assert (VR : 0 <= GzRocDS.GZREAD_DEPTH_P) by (vm_compute; discriminate).
  assert (VE : 8240 <= GzWriteDS.GZERROR_DEPTH_P) by (vm_compute; discriminate).
  exact (gzgetc_WRK GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
           GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
           GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC D ltac:(lia)
           PSpPres.rpres_refl (fun bl LBL b k H => LibBlkMap.bmap_In _ _ _ _ H)
           GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rauxv_frame
           GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
           GzRpresLawsP.gz_tls_belowP GzCallConcP.gzc_rpres_stk GzCallConcP.gzc_rheap_hstore GzCallConcP.gzc_rpres_x
           GzCallConcP.gzc_rauxv_hstore GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rpres_trans
           GzCallConcP.gzc_rpres_weaken GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame
           GzCallConcP.gzc_rclient GzRocDS.GZREAD_DEPTH_P VR HDR GzCallConcP.gzc_rpres_client
           GzCallConcP.gzc_rclient_above PrelroKitP.gzc_prelro_above GzRpresLawsP.gz_rpres_shiftP HGREAD
           (GzReadRunW2Pf.gz_read_runW2 GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B)
           (fun _ _ => True) GzWriteDS.GZERROR_DEPTH_P ltac:(lia) HDE
           (GzErrorSpecDP.gz_error_spec_s_stmtD_P strlen_spec_r2_proof.strlen_spec_r2 (@RF_mallocE.rmalloc_spec_e rc)
              SnprintfDynSL_proof.snprintf_dyn_proofSL (@RF_freeE.rfree_spec_e rc) (fun _ _ => True)
              GzWriteDS.GZERROR_DEPTH_P VE)
           GzCallConcP.gzc_prelro_rpres GzCallConcP.gzc_tls_client GzRpresLawsP.gz_rheap_tls_P
           GzCallConcP.gzc_rpres_list GzCallConcP.gzc_bmap_keep GzBmapLawsInstP.bmap_lookup_inst
           GzBmapLawsInstP.rheap_nodup_P).
Qed.
