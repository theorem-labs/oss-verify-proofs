(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU ZtRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_stdout_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiApiU ZiHeadUpdU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiGetHeaderU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section GetHeaderUE.
  Context {rc : runConstT}.

  Theorem getheader_U_e : ZiStmt2DUE.inflateGetHeader_stmtU_e ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof using.
    unfold ZiStmt2DUE.inflateGetHeader_stmtU_e.
    intros until h. intros PRE HID0 HAh HP0 HR HFP (hb & HBin & HB0 & HB1) APH.
    

    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & _ & TP & _ & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiU.srep_inf_open_r _ _ _ _ _ _ SR) as (st' & S & W & hh & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    assert (EWR : is_wrap st' = is_wrap ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & GZ0 & SC & _). pose proof (IS6.is6_wrap _ _ _ _ SC) as CWR. pose proof (IS6.is6_head _ _ _ _ SC) as CHD.
    unfold Segs6u.s6u_segs in CWR, CHD. cbn [is_wrap is_head iset_head] in CWR, CHD.
    assert (WRC : rw_cells psegsUS m (S + 16) [C4 (Z_to_bv 64 (is_wrap st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    assert (HDC : rw_cells psegsUS m (S + 56) [C8 (Z_to_bv 64 hh)]) by (eapply ZiUpdU.cell_rw_C8; [exact CHD| exact WRS| lia| lia]).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_U in LOSP.
     
    pose proof HR as (HID & (hs & Hhs & GC) & _). rewrite HAh in Hhs. injection Hhs as Ehs. subst hs.
    destruct GC as (HS0 & HS8 & HSH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DNC & _).
     
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    assert (ESB : is_self_blk st' = is_self_blk ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & _) & _). rewrite ESB in GS.
    destruct (ZiUpdU.struct_blk L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & _ & BR2 & BR3 & BR4).
    assert (RR : rclient_range LB (bv_unsigned sp) S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RR ltac:(lia) ltac:(lia)) as (DE & DA).
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ hb HP HBin) as (HQ0 & _ & HQ2 & HQ3 & HQ4).
    assert (RRH : rclient_range LB (bv_unsigned sp) hp 80) by (right; right; exists hb; split; [exact HBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RRH ltac:(lia) ltac:(lia)) as (DEh & DAh).
    assert (WOK1 : rclient_write_ok LB (S + 56, S + 64)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (WOK2 : rclient_write_ok LB (hp + 72, hp + 76)) by (right; right; exists hb; cbn [fst snd]; split; [exact HBin| lia]).
    assert (XS : forall a, S + 56 <= a < S + 64 -> X_state L ist a).
    { intros a Ha. unfold X_state.
      apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a); [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia]. }
    assert (APS : S + 64 <= hp \/ hp + 80 <= S + 56).
    { pose proof (apart_pointwise (fun a => X_state L ist a) (fun a => ZtHrepU.hfp HA hid h a) (S + 56) 8 hp 80
                    ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply XS; lia) ltac:(intros x Hx; exact (hfp_struct HA hid h hp x HAh Hx))
                    ltac:(intros x Px Qx; exact (proj2 (HFP x Qx) Px))) as A1.
      lia. }
    pose proof (munch_refl [(S + 56, S + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (ERRh : hide (rw_cells psegsUS m RERRNO [C4 errv])) by exact ERR. clear ERR.
    assert (HRh : hide (ZtHrepU.hrep m HA hid h)) by exact HR. clear HR.
    assert (DNCh : hide (rw_cells psegsUS m (hp + 72) [C4 (Z_to_bv 64 (gzh_done h))])) by exact DNC. clear DNC.
     
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
     
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
     
    zstep. zstep. bt B6.
     
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia. bf B7.
     
    apply F_stdout_write.rw_cells_C4_CB4 in WRC.
    clear PV8z PV8.    
    zstep. zstep. zstep. rewrite wrap2_byte, EWR.
    destruct (Z.eq_dec (Z.land (is_wrap ist) 2) 0) as [W2|W2].
    -  
      br_t_by B8 ltac:(lia).
      zstep. apply evt_done.
      replace (InflateApi2.inflateGetHeader_m ist hid h) with (ist, Z_STREAM_ERROR, h)
        by (unfold InflateApi2.inflateGetHeader_m; rewrite CK, (proj2 (Z.eqb_eq _ _) W2); reflexivity).
      cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh, HRh.
      unfold ZiStmt2DUE.zi_pure_postP_e. do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP|]. split; [exact ERRh|]. split; [exact AUX|].
      split; [exact MI|]. split; [exact ST|]. split; [apply rpres_refl|]. split; [exact SR0| exact HRh].
    - br_f_by B8 ltac:(lia).
       
      zstep.
      rename m0 into m1. rename MU into MU1. rename WM into WM1.
       
      assert (SR1 : ZiRepU.srep_inf m1 L HA pv z (iset_head ist hid)).
      { unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz. exists (iset_head st' hid).
        split; [split; [apply ZiHeadUpdU.seq_upd_head; exact SQ| exact RQ]|]. exists S, W, hp.
        assert (AG1 : forall x, 0 <= x < 2^64 -> x < S + 56 \/ S + 56 + 8 <= x -> m1 (wa x) = m (wa x)).
        { intros x Hx Ho. apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ HDC) as CH1. rewrite unsigned_lit in CH1 by lia.
        pose proof SAt as (_ & _ & _ & _ & _ & RG0 & _ & _ & _ & IV0).
        eapply ZiHeadUpdU.srep_inf_at_upd_head with (a := S + 56) (k := 8);
          [exact SAt| exact AG1| exact WM1| lia| lia| left; lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
          | eapply (ZiHeadUpdU.is6_set_head m m1 S _ (iset_head st' hid) hh hp);
              [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia| exact AG1| exact CH1]
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| | exact RG0| exact IV0].
        unfold ZRepU.gzh_addr. cbn [is_head iset_head]. rewrite (proj2 (Z.eqb_neq hid 0) HID0). split; [lia|]. split; [exact HAh| lia]. }
      assert (SR1h : hide (ZiRepU.srep_inf m1 L HA pv z (iset_head ist hid))) by exact SR1. clear SR1.
      clear S8.    
      assert (MU1h : hide (munch [(S + 56, S + 64)] m m1)) by exact MU1.
      assert (WM1h : hide (wmono psegsUS m m1)) by exact WM1.
      assert (DNC1 : rw_cells psegsUS m1 (hp + 72) [C4 (Z_to_bv 64 (gzh_done h))]).
      { unfold hide in DNCh. eapply rw_cells_transport; [exact DNCh| exact MU1| exact WM1| cbn [disjoint_from]; simpl_sizes; lia]. }
      clear MU1 WM1.
      assert (HDCh : hide (rw_cells psegsUS m1 (S + 56) [C8 (Z_to_bv 64 hp)])) by exact HDC. clear HDC.
      pose proof (munch_refl [(hp + 72, hp + 76)] m1) as MU. pose proof (wmono_refl psegsUS m1) as WM.
       
      zstep. bf B9. zstep. zstep. br_f_by B10 ltac:(apply B10; apply land7_mod8; lia).
       
      zstep. zstep. apply evt_done.
      rewrite (land7_mod8 hp ltac:(lia) HS8).
      clear HS8.    
      replace (InflateApi2.inflateGetHeader_m ist hid h) with (iset_head ist hid, Z_OK, gzh_set_done h 0)
        by (unfold InflateApi2.inflateGetHeader_m; rewrite CK, (proj2 (Z.eqb_neq _ _) W2); reflexivity).
      cbv beta iota. split; [unfold Z_OK; lia|].
      unfold hide in ERRh, HRh, SR1h, MU1h, WM1h, HDCh.
       
      assert (MUa : munch [(S + 56, S + 64); (hp + 72, hp + 76)] m m0).
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (Hx1 & Hx2 & _).
        rewrite (MU x) by (cbn [outside]; split; [exact Hx2| exact I]). apply MU1h. cbn [outside]. split; [exact Hx1| exact I]. }
      assert (WMa : wmono psegsUS m m0) by (eapply wmono_trans; [exact WM1h| exact WM]).
       
      assert (HX : forall a, ZtHrepU.hfp HA hid h a -> ~ (S + 56 <= a < S + 64)).
      { intros a Ha Hin. exact (proj2 (HFP a Ha) (XS a Hin)). }
      unfold ZiStmt2DUE.zi_pure_postP_e. do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUa| exact WMa| constructor; [exact WOK1| constructor; [exact WOK2| constructor]]]|].
      split; [eapply rw_cells_transport; [exact ERRh| exact MUa| exact WMa| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MUa| exact WMa| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]|].
      split; [exact MI|]. split; [exact ST|].
      split.
      { eapply rpres_of_munch'; [exact MUa| exact WMa|]. intros a Ha HC HXa. cbn [outside]. split; [| split; [| exact I]].
        - intros Hin. apply HXa. left. exact (XS a Hin).
        - intros Hin. apply HXa. right. exact (hfp_struct HA hid h hp a HAh ltac:(lia)). }
      split.
      {  
        apply (ZiLawsU.srep_inf_frame_ok m1 m0 L HA pv z (iset_head ist hid) SR1h).
        intros a Ha.
        assert (NO : ~ (hp + 72 <= a < hp + 76)).
        { intros Hin. destruct (HFP a (hfp_struct HA hid h hp a HAh ltac:(lia))) as (N1 & N2). destruct Ha as [Ha|Ha]; contradiction. }
        assert (A64 : 0 <= a < 2^64).
        {  
          destruct Ha as [Ha | (b & blk & Hb & Lb & Ha)];
            [unfold fp_strm, SIZEOF_z_stream in Ha; first [solve [clear - Ha PVz PVR PV0 PVH SPAB AB; lia]| lia]|].
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (Q0 & _ & _ & Q3 & _).
          first [solve [clear - Ha Q0 Q3 ATL LOSP SPAB AB; lia]| lia]. }
        apply MU. rewrite wa_unsigned by exact A64. cbn [outside]. split; [exact NO| exact I]. }
      {  
        eapply hrep_set_done; [exact HRh| exact HAh| exact APH| | exact DNC1].
        intros x H64 Hx Hn. rewrite (MU (wa x)) by (rewrite wa_unsigned by exact H64; cbn [outside]; split; [exact Hn| exact I]).
        apply MU1h. rewrite wa_unsigned by exact H64. cbn [outside]. split; [exact (HX x Hx)| exact I]. }
  Qed.
End GetHeaderUE.
