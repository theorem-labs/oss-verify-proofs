(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkUProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiApiU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.    

Section ApiUE.
  Context {rc : runConstT}.

  Lemma pure_post_same_e : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab (m : mem) rv z ist
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) fc errv,
    frm0 fc -> RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ZiRepU.srep_inf m L HA pv z ist ->
    ZiStmt2DUE.zi_pure_post_e ZiRepU.srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z ist
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None m (seg_rom psegsUS)).
  Proof using.
    intros. unfold ZiStmt2DUE.zi_pure_post_e. do 16 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [apply rpres_refl| eassumption].
  Qed.

  

  Theorem prime_U_e : ZiStmt2DUE.inflatePrime_stmtU_e ZiRepU.srep_inf.
  Proof using.
    unfold ZiStmt2DUE.inflatePrime_stmtU_e. intros until ist. intros PRE BR VR.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (srep_inf_open_r _ _ _ _ _ _ SR) as (st' & S & W & h & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    assert (EBT : is_bits st' = is_bits ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    assert (EHL : is_hold st' = is_hold ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _).
    pose proof (IS6.is6_bits _ _ _ _ SC) as CBT. pose proof (IS6.is6_hold _ _ _ _ SC) as CHL.
    unfold Segs6u.s6u_segs in CBT, CHL. cbn [is_bits is_hold iset_head] in CBT, CHL.
    assert (BTC : rw_cells psegsUS m (S + 104) [C4 (Z_to_bv 64 (is_bits st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CBT| exact WRS| lia| lia]).
    assert (HLC : rw_cells psegsUS m (S + 96) [C8 (Z_to_bv 64 (is_hold st'))]) by (eapply ZiUpdU.cell_rw_C8; [exact CHL| exact WRS| lia| lia]).
    clear CBT CHL.
    assert (BHR : 0 <= is_bits st' < 64 /\ 0 <= is_hold st' < 2 ^ is_bits st').
    { pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold ZiRepU.isk_ranges in RG. decompose [and] RG. split; lia. }
    destruct BHR as (BR64 & HLR).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
    pose proof (munch_refl [(S + 96, S + 108)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (ERRh : hide (rw_cells psegsUS m RERRNO [C4 errv])) by exact ERR. clear ERR. unfold ZI_STACK_U in LOSP.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    assert (ESB : is_self_blk st' = is_self_blk ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & _) & _). rewrite ESB in GS.
    destruct (ZiUpdU.struct_blk L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & BR4).
    assert (RR : rclient_range LB (bv_unsigned sp) S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RR ltac:(lia) ltac:(lia)) as (DE & DA).
    assert (WOK : rclient_write_ok LB (S + 96, S + 108)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (RPRES : hide (forall m0 : mem, munch [(S + 96, S + 108)] m m0 -> wmono psegsUS m m0 -> rpres LB (bv_unsigned sp) (X_state L ist) m m0)).
    { intros m0 MU0 WM0. eapply rpres_of_munch'; [exact MU0| exact WM0|]. intros a Ha HC HX. cbn [outside]. split; [|exact I].
      intros Hin. apply HX. unfold X_state.
      apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a); [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia]. }
    assert (SREP : hide (forall (m0 : mem) vh vb, (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m0 (wa x) = m (wa x)) ->
                     wmono psegsUS m m0 -> MemRel.cell psegsUS m0 (S + 96) 8 vh -> MemRel.cell psegsUS m0 (S + 104) 4 vb ->
                     0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
                     ZiRepU.srep_inf m0 L HA pv z (iset_bits (iset_hold ist vh) vb))).
    { intros m0 vh vb AG WM0 CH CB H1 H2 H3. unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz.
      exists (iset_bits (iset_hold st' vh) vb). split; [split; [apply ZiUpdU.seq_upd_hold_bits; exact SQ| exact RQ]|].
      exists S, W, h.
      eapply ZiUpdU.srep_inf_at_upd with (a := S + 96) (k := 12);
        [exact SAt| exact AG| exact WM0| lia| lia| left; lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
        | eapply ZiUpdU.is6_set_hold_bits; [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia| exact AG| exact CH| exact CB]
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| |].
      - apply ZiUpdU.isk_ranges_hold_bits; [pose proof SAt as (_ & _ & _ & _ & _ & RG & _); exact RG| exact H1| exact H2| exact H3].
      - apply ZiUpdU.isk_inv_hold_bits. pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV). exact IV. }
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
    zstep. zstep. bt B6.
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkUProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
     
    zstep.
    destruct (Z.eq_dec bits 0) as [N0|N0].
    - br_t_by B8 ltac:(land_ones_lia B8).
       
      zstep. zstep. apply evt_done.
      replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_OK)
        by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_eq bits 0) N0); reflexivity).
      cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh.
      eapply pure_post_same_e; eassumption.
    - br_f_by B8 ltac:(land_ones_lia B8).
       
      zstep.
      destruct (Z_lt_le_dec bits 0) as [NG|NG].
      + br_t_by B9 ltac:(land_ones_lia B9).
         
        zstep. zstep. zstep. zstep. apply evt_done.
        replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist 0) 0, Z_OK)
          by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_lt bits 0) NG); reflexivity).
        cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
        pose proof (ZiUpdU.munch_one_ag (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
        pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ BTC) as CB.
        change (bv_unsigned (Z_to_bv 64 0)) with 0 in CH, CB.
        unfold ZiStmt2DUE.zi_pure_post_e. do 16 eexists.
        split; [reflexivity|]. split; [exact FRM|].
        split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
        split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
        split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
        apply SREP; [exact AG| exact WM| exact CH| exact CB| lia| lia| reflexivity].
      + br_f_by B9 ltac:(land_ones_lia B9).
         
        zstep. zstep.
        destruct (Z_lt_le_dec 16 bits) as [G16|G16].
        * bt B10.
          zstep. apply evt_done.
          replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
            by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                  (proj2 (Z.ltb_lt 16 bits) G16); reflexivity).
          cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
          eapply pure_post_same_e; eassumption.
        * bf B10.
           
          zstep. rewrite (Stdio_pure.sx32_small (is_bits st')) by lia.
          zstep. rewrite (swrap32_small (is_bits st' + bits)) by lia.
          zstep. zstep.
          destruct (Z_lt_le_dec 32 (is_bits st' + bits)) as [G32|G32].
          -- bt B11.
             zstep. apply evt_done.
             replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
               by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_lt 32 (is_bits st' + bits)) G32); reflexivity).
             cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
             eapply pure_post_same_e; eassumption.
          -- bf B11.
              
             zstep. zstep. bf B12.
             

             zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             rewrite (prime_val14 value bits (is_bits st')) by lia.
              
             zstep. zstep. zstep. apply evt_done.
             set (vh := is_hold st' + Z.shiftl (Z.land value (Z.ones bits)) (is_bits st')).
             replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist vh) (is_bits st' + bits), Z_OK)
               by (unfold InflateApi2.inflatePrime_m, vh; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_ge 32 (is_bits st' + bits)) G32), EHL; reflexivity).
             cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
             pose proof (prime_hold (is_hold st') value bits (is_bits st') ltac:(lia) ltac:(lia) ltac:(lia) HLR) as VHR. fold vh in VHR.
             assert (VH64 : 2 ^ (is_bits st' + bits) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
             pose proof (ZiUpdU.munch_one_ag (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
             pose proof (CellBridge.rw_cells_C8_cell psegsUS _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegsUS _ _ _ BTC) as CB.
             rewrite unsigned_lit in CH, CB by (clear - VHR VH64 G32 G16 NG N0 BR64 HLR; lia).
             unfold ZiStmt2DUE.zi_pure_post_e. do 16 eexists.
             split; [reflexivity|]. split; [exact FRM|].
             split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
             split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
             split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
             split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
             apply SREP; [exact AG| exact WM| exact CH| exact CB
                         | clear - VHR VH64 G32 G16 NG N0 BR64 HLR; lia
                         | clear - VHR VH64 G32 G16 NG N0 BR64 HLR; lia
                         | clear - VHR VH64 G32 G16 NG N0 BR64 HLR; lia].
  Qed.
End ApiUE.
