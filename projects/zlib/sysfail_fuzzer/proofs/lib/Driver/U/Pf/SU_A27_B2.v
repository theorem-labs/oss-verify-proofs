(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model PA_lib PA_minv PA_stageSU PA_zsite PA_sites U_u8 H_u16 H_hget H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS tr_hget_SU tr_hget_SU_proof U_u16_SU U_u16_SU_proof U_fill_SU U_fill_SU_proof F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU report_siteGPSU HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A27_walk SU_A27_H SU_A27_Mi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac slim27 := repeat match goal with x := _ |- _ => clearbody x end; repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with
      | Prop => lazymatch T with
                | _ <= _ => fail | _ < _ => fail | _ = _ => fail | _ /\ _ => fail | _ \/ _ => fail | ~ _ => fail
                | _ => clear H
                end
      end
  end.
Local Ltac tr27 H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; slim27; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac tr27s H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; rewrite ?cs_mapC8_27U; slim27; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac subfp27 := unfold sub_fp; intros xx HXX; cbn [outside] in HXX |- *;
  repeat match type of HXX with _ /\ _ => let H := fresh in destruct HXX as [H HXX] end; repeat split; try exact I; slim27; lia.
Local Ltac bnd27 := slim27; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF in *; lia.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Local Lemma implMD_bind_assoc27 {rc : runConstT} : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

Section Br27_2.
  Context {rc : runConstT}.

  Lemma br27_fill
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop) :
    tail27_T zkill_def zkill_inf zkill_gz librep hp -> close27_T zkill_def zkill_inf zkill_gz librep hp ->
    br27_T zkill_def zkill_inf zkill_gz librep hp 2 SU27_FILL.
  Proof using.
    intros TAIL CLOSE. cbv beta delta [br27_T].
    intros F d st sv FR fc m LA LBL kf d1 d3 d6 c6 mb o16 l16 xb sn p nn loc8 LA8 LBL8 m8 m9 m10 st1 p9 A9 COPY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
      c9 dz mode off l16m mask
      AOK ROOM LSV FC XK HP IB1 IB2 IB3 DI1 KP KC PC1 QP QC PS13 RP RC PS36 MF6 MBR O16R L16R XBR SNR OFR MDR Enn NNR CAP OC8 CH8 HP8 IB18 IB28 IB38 GZ8 ZC CB9 BR V9 SCR9 CH9 WF9 REL9 HP9 LR9 FRK9 STF9 SV9 LOC9 PRA9 LCOPY FBC MU10 WM10 MI10 DST10 OC9 STF10 SV10 LOC10 OC10 V10 PR910 PRA10 PC6 DI6 DIZ MFZ PCZ LOCm EARz EHVz MKR L16M L16L EM.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in ALS, AAB.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
     
    assert (NNS : nn = sn) by (rewrite Enn; unfold su27_newn; rewrite EM; reflexivity).
    set (lenc := su27_lenc l16m off sn) in *.
    pose proof (lenc_range27U l16m off sn ltac:(slim27; lia) ltac:(slim27; lia)) as LCR.
    change (su27_lenc l16m off sn) with lenc in LCR.
    eapply (su27_s8f _ (ac_sp F - 352) (A9 + 16) off sn l16m m10 FR fc); [slim27; lia| slim27; lia| slim27; lia| slim27; lia|].
    change AddrUS.f_dsl_fill with U_fill_SU.SU_DSL_FILL.
    assert (SPL27 : (Z.to_nat off + Z.to_nat lenc <= Z.to_nat nn)%nat).
    { first [ (rewrite <- Z2Nat.inj_add by (slim27; lia); apply Z2Nat.inj_le; slim27; lia) | lia ]. }
    destruct (cb3_split27U m10 (A9 + 16) (Z.to_nat nn) (Z.to_nat off) (Z.to_nat lenc) (to_bytes COPY) DST10 SPL27) as (P1 & P2 & P3).
    clear SPL27.
    rewrite Z2Nat.id in P2, P3 by (slim27; lia). rewrite Z2Nat.id in P3 by (slim27; lia).
    assert (EPz : d_prog dz = d_prog d) by (change (d_prog dz) with (d_prog d6); rewrite RP, QP, KP; reflexivity).
    assert (ECz : d_cfg dz = d_cfg d) by (change (d_cfg dz) with (d_cfg d6); rewrite RC, QC, KC; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (U1 & U2 & U3 & U4 & U5).
    assert (VW : vmc_wf c9).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) dz c9 REL9 WF9); rewrite ?EPz, ?ECz.
      all: first [ exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V10)) | (rewrite EARz; clear - BA1 BA3 BA4 AH; lia)
                 | (clear - U1 U4 AL AH AB47 ALO; unfold ATOP_MIN, ATOP_MAX in *; lia)
                 | (clear - IB1 IB2 IB3 U1 U4 AL AH; cbv delta [ZIface.zlength Prelim.zlength] in *; unfold ATOP_MIN, ATOP_MAX in *; lia) ]. }
    eapply evt_cut.
    { eapply (U_fill_SU_proof.U_dsl_fill_SU_proof (ac_sp F + SU_V_OFF) c9 (A9 + 16 + off) lenc _ m10 FR fc).
      - exact V10.
      - exact VW.
      - unfold SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia.
      - slim27; unfold SU_V_OFF in *; lia.
      - slim27; unfold SU_V_OFF, VSIZE in *; lia.
      - exact P2.
      - slim27; lia.
      - slim27; lia.
      - left; slim27; unfold SU_V_OFF in *; lia.
      - exact MI10. }
    cbv beta. intros ms11 (f5 & f11 & f12 & f13 & f14 & f15 & f16 & f17 & m11 & -> & MU11 & WM11 & MI11 & V11 & DST11).
    rewrite (ret_pc_even SU27_KIND) by (unfold SU27_KIND; cbn; lia).
    apply evt_done.
    replace (Z.to_N mode =? 0)%N with false by (rewrite EM; reflexivity).
     
    assert (E2T : (Z.to_N mode =? 2)%N = true) by (rewrite EM; reflexivity). rewrite E2T at 1.
    replace (if nn - off <? 1 + l16m then nn - off else 1 + l16m) with lenc by (rewrite NNS; unfold lenc; symmetry; apply lenc_eq27U).
    assert (ERNG : mv_rng c9 = d_rng dz).
    { pose proof REL9 as ER. unfold vm_rel in ER. vmcbn_in ER. decompose [and] ER. congruence. }
    rewrite ERNG in V11, DST11.
    set (rg := d_rng dz) in *.
    set (FB := H_fill.fb_list (Z.to_nat lenc) rg) in *.
    set (dF := sd_rng dz (H_fill.fb_last (Z.to_nat lenc) rg)).
    apply implMD_bind_assoc27.
    eapply (run_bind27MM _ FB dF);
      [intros st0; rewrite A26D.dsl_fill_run; unfold A26D.fillD; rewrite PA_stageSU.fill_bytes_post, Z_N_nat; reflexivity|].
    cbv beta.
    set (COPY' := firstn (Z.to_nat off) COPY ++ FB ++ skipn (Z.to_nat (off + lenc)) COPY).
    eapply (run_bind27MM _ (COPY', lenc) dF); [intros st0; reflexivity|].
    cbv beta iota zeta.
    assert (PSF : PA_model.prstep dz dF).
    { pose proof (PA_stageSU.fillD_prstep (Z.to_N lenc) dz) as X. unfold A26D.fillD in X.
      rewrite PA_stageSU.fill_bytes_post, Z_N_nat in X. exact X. }
    assert (FBB : Forall (fun b => 0 <= b < 256) FB).
    { pose proof (PA_stageSU.fillD_bytes (Z.to_N lenc) dz) as X. unfold A26D.fillD in X.
      rewrite PA_stageSU.fill_bytes_post, Z_N_nat in X. exact X. }
    assert (LFB : length FB = Z.to_nat lenc) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fb_list_length _ _).
    pose proof (PA_model.prstep_dinv _ _ PSF PCZ DIZ) as DIF.
    assert (MFF : mf 0 d dF) by (eapply mf_plus0_27U; [exact MFZ| exact (PA_model.prstep_mf _ _ PSF PCZ)| slim27; lia]).
     
    set (W2 := [(A9 + 16, A9 + 16 + nn); (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176)]).
    assert (MU911 : munch W2 m9 m11).
    { eapply munch_trans.
      - eapply munch_weaken; [| exact MU10]. unfold W2. subfp27.
      - eapply munch_weaken; [| exact MU11]. unfold W2, H_fill.fillW. subfp27. }
    assert (WM911 : wmono psegsUS m9 m11) by (eapply wmono_trans; [exact WM10| exact WM11]).
    assert (STF11 : stk psegsUS m11 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact STF10| exact MU11| exact WM11| unfold H_fill.fillW; cbn; slim27; unfold SU_V_OFF in *; lia]).
    assert (SV11 : rw_cells psegsUS m11 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by (unfold H_fill.fillW in MU11; tr27s SV10 MU11 WM11).
    assert (LOC11 : rw_cells psegsUS m11 (ac_sp F - 352) [CB 248 loc8]) by (unfold H_fill.fillW in MU11; tr27 LOC10 MU11 WM11).
    assert (OC11 : rw_cells psegsUS m11 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)]) by (unfold H_fill.fillW in MU11; tr27 OC10 MU11 WM11).
    assert (P1' : rw_cells psegsUS m11 (A9 + 16) [CB (Z.to_nat off) (firstn (Z.to_nat off) (to_bytes COPY))])
      by (unfold H_fill.fillW in MU11; tr27 P1 MU11 WM11).
    assert (P3' : rw_cells psegsUS m11 (A9 + 16 + off + lenc) [CB (Z.to_nat nn - Z.to_nat off - Z.to_nat lenc) (skipn (Z.to_nat off + Z.to_nat lenc) (to_bytes COPY))])
      by (unfold H_fill.fillW in MU11; tr27 P3 MU11 WM11).
    assert (BAC : bytes_at psegsUS m11 (A9 + 16) (to_bytes COPY')).
    { unfold COPY'. rewrite (fill_bytes27U COPY FB off lenc) by (slim27; unfold zlength; lia).
      apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact (rw_cells_CB_bytes27U _ _ _ _ P1')|].
      rewrite length_firstn, PA_fr_lib.to_bytes_length, LCOPY.
      apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - replace (A9 + 16 + Z.of_nat (Init.Nat.min (Z.to_nat off) (Z.to_nat nn))) with (A9 + 16 + off) by (slim27; lia).
        exact (rw_cells_CB_bytes27U _ _ _ _ DST11).
      - rewrite length_map, LFB. rewrite Z2Nat.inj_add by (slim27; lia).
        replace (A9 + 16 + Z.of_nat (Init.Nat.min (Z.to_nat off) (Z.to_nat nn)) + Z.of_nat (Z.to_nat lenc)) with (A9 + 16 + off + lenc) by (slim27; lia).
        exact (rw_cells_CB_bytes27U _ _ _ _ P3'). }
     
    assert (MU911r : munch [(ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (A9 + 16, A9 + 16 + nn)] m9 m11)
      by (eapply munch_weaken; [| exact MU911]; unfold W2; subfp27).
    assert (PR911 : presSU F (winVSU F) m9 m11)
      by exact (presSU_fill27MM F st1 LA8 LBL8 (p9, A9, 16 + nn) m9 m11 (A9 + 16) nn AOK HP9 ltac:(cbn; slim27; lia) ltac:(cbn; slim27; lia) MU911r WM911).
    assert (PRA11 : presSU F (winArmSU F) m m11)
      by (eapply PA_fr_lib.presSU_trans; [exact PRA9| eapply SU_A15_lib.presSU_mono; [| exact PR911]; intros a X; left; exact X]).
    assert (ZLC' : zlength COPY' = nn).
    { unfold zlength, COPY'. rewrite (fill_len27U COPY FB off lenc) by (slim27; unfold zlength; lia). slim27; lia. }
    eapply (TAIL F d m sv dF st1 m11 _ loc8 COPY' kf mode sn off lenc lenc mask nn (A9 + 16));
      [ exact AOK| exact LSV| | exact DIF| exact MFF| exact ROOM| exact SV11| exact LOC11| exact OC11| exact PRA11| exact LOCm
      | exact (fill_ok27U COPY FB off lenc FBC FBB)| exact ZLC'
      | first [(clear - NNR CAP; lia)| lia]
      | first [(clear - BA1 BA2 BA3 BA4 BA5 AL AH; lia)| lia]
      | first [(clear - BA1 BA2 BA3 BA4 BA5 NNR CAP AL AH; lia)| lia]
      | first [exact MDR| lia]| first [exact SNR| lia]| first [exact OFR| lia]
      | first [(clear - LCR SNR OFR; lia)| lia]
      | first [(clear - MKR; unfold mask; lia)| lia]
      | intros; reflexivity| exact FC].
    eapply (CLOSE F d6 dF st st1 m8 m9 m11 W2 c6 _ LA8 LBL8 p9 A9 nn COPY');
      first [ exact AOK| exact IB18| exact IB28| exact IB38| exact ZC| exact CH9| exact SCR9| exact HP9| exact CB9| exact HP8| exact BR
            | exact GZ8| exact LR9| exact CH8| exact MU911| exact WM911| exact MI11| exact STF11| exact V11| exact BAC| exact ZLC'
            | exact (di_wf _ DIF)| reflexivity| (slim27; lia)| idtac ].
    + unfold W2. constructor; [right; right; cbn; slim27; lia| constructor; [right; left; cbn; slim27; unfold VSIZE, SU_V_OFF in *; lia| constructor]].
    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.vm_rel_from REL9.
  Qed.
End Br27_2.
