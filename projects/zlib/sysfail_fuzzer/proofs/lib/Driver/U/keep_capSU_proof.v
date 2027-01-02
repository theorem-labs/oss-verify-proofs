(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import keep_capSU keep_cap_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.




Lemma kc_copy_eqSU : forall (bs : list Z), Forall (fun b => 0 <= b < 256) bs ->
  map byte_of (ltakeN KEEP_CAP_MAX_U bs) ++ repeatN 0 0 = firstn (Z.to_nat (kc_n (zlength bs))) bs.
Proof.
  intros bs FB. rewrite repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.map_byte_of_id by (apply bytes_ok_ltakeN; exact FB).
  rewrite ltakeN_firstn. unfold kc_n, KC_CAPZ, KEEP_CAP_MAX_U, zlength. change (N.to_nat 16384%N) with (Z.to_nat 16384).
  destruct (Z_le_dec (Z.of_nat (length bs)) 16384) as [LE|GT].
  - rewrite Z.min_l by lia. rewrite Nat2Z.id. rewrite !firstn_all2 by lia. reflexivity.
  - rewrite Z.min_r by lia. reflexivity.
Qed.

Lemma kc_copy_lengthSU : forall (bs : list Z), length (firstn (Z.to_nat (kc_n (zlength bs))) bs) = Z.to_nat (kc_n (zlength bs)).
Proof. intros bs. rewrite length_firstn. unfold kc_n, KC_CAPZ, zlength. lia. Qed.

Lemma lengthN_kcSU : forall (bs : list Z), (lengthN (ltakeN KEEP_CAP_MAX_U bs) + 0)%N = Z.to_N (kc_n (zlength bs)).
Proof.
  intros bs. rewrite N.add_0_r, lengthN_length, ltakeN_firstn, length_firstn. unfold kc_n, KC_CAPZ, KEEP_CAP_MAX_U, zlength.
  change (N.to_nat 16384%N) with (Z.to_nat 16384). lia.
Qed.


Lemma sc_file_range :
  AddrUS.img_lo <= AddrUS.seg2_lo /\ AddrUS.seg2_lo <= SU_SC_FILE /\ SU_SC_FILE + 65536 <= AddrUS.img_hi
  /\ (SU_SC_FILE + 65536 <= RLIBC \/ RCTX + 928 <= SU_SC_FILE) /\ (SU_SC_FILE + 65536 <= RERRNO \/ RERRNO + 4 <= SU_SC_FILE)
  /\ (SU_SC_FILE + 65536 <= RSSP_GUARD \/ RSSP_GUARD + 8 <= SU_SC_FILE) /\ (SU_SC_FILE + 65536 <= RGOT_SSP \/ RGOT_SSP + 8 <= SU_SC_FILE).
Proof. unfold SU_SC_FILE, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. Qed.

Section KeepCapProofSU.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.

  Hypothesis ZB : zalloc_siteA_r2_body librep hp.

  Hypothesis SLOTW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNewTU.SLOTW_T librep.

  Theorem keep_capSU_gen_body : keep_capSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Proof using rc gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ZB SLOTW.
    intros KILL HPUT FILE LR_FRAME F d st m c kind bs sp frame
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI PCFE FRM FSZ SP16 SPV3 SPLO KO FB BL PBS RA2 FRM0 LOCE TKE.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (RZ : ac_lo F + 48 + ZALLOC_STACK <= sp) by (unfold KEEP_CAP_DEPTH_SU in SPLO; lia).
    assert (RH : ac_lo F + HPUT_DEPTH_SU GZCLOSE_STACK_SU <= sp) by (unfold KEEP_CAP_DEPTH_SU in SPLO; lia).
    assert (PZ0 : 0 <= ZALLOC_STACK) by (unfold ZALLOC_STACK, RMALLOC_STACK; lia).
    clear SPLO.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME, SU_KEEP_CAP in *. unfold wz in *.
    pose proof sc_file_range as SCF. unfold SU_SC_FILE in SCF, PBS.
    pose proof (bytes_at_bound _ _ _ _ PBS) as PBB. rewrite to_bytes_length in PBB.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (KZ : zu64 kind) by (destruct KO as [-> | ->]; unfold zu64, K_RAW, K_ZBUF; lia).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    assert (HV0 : zu64 (ac_sp F + 432)) by (unfold zu64; clear - AL CE ALO AAB AB47; lia).
    assert (HN0 : zu64 (zlength bs)) by (unfold zu64; clear - ZL BL; zlenS; lia).
    assert (LO0 : ac_lo F + 48 <= sp) by (clear - RZ PZ0; lia).
    assert (SPH0 : sp <= 2^64) by (clear - AAB AB47 SPV3; lia).
    apply implM_prefix'.
    eapply (kc_enterSU x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              FR fc sp (ac_sp F + 432) kind (zlength bs) (ac_lo F) HV0 KZ HN0 LO0 SPH0 _ m STlo MEMI).
    -
      intros N0 m1 MU1 WM1 MI1 ST1.
      assert (Ebs : bs = []) by (destruct bs; [reflexivity| exfalso; unfold zlength in N0; cbn in N0; lia]). subst bs.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD. apply implMD_ret. apply evt_done.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.pieces_belowSU librep LR_FRAME F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST1 SH1 ltac:(lia)) as STF1.
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|].
      split. { exists LA, LBL. cbn [snd].
        split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH1|]. split; [exact SCR1|]. split; [exact HP1|].
        split; [exact CB|]. split; [exact LR1|]. split; [exact AEF1|]. split; [exact SO1|]. split; [exact PAY1|]. split; [exact CFG1|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR1|]. split; [exact UP1|]. split; [exact UR1|].
        split; [exact SYS1|]. split; [exact SB1|]. split; [exact MI1|]. split; [exact STF1|].
        split; [exact AUX1| first [ exact GZ | split; [ exact GZ |
           
          destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
          eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|];
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|];
          left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia ] ] ]. }
      split; [eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.kp_presSU_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold SU_DS_FRAME; lia))|].
      cbn [snd]. split; [exact DI|]. apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE].
    -
      intros Nn m1 scr MU1 WM1 MI1 ST1 KF1.
      set (n' := kc_n (zlength bs)) in *.
      pose proof (kc_n_range (zlength bs) ltac:(clear - ZL Nn; lia)) as NR. fold n' in NR.
      destruct bs as [|b0 bs0]; [exfalso; apply Nn; reflexivity|].
      cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD]. set (bs := b0 :: bs0) in *. clearbody bs.
      apply evt_done. apply implMD_bind_cps. unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN (ltakeN KEEP_CAP_MAX_U bs) = Z.to_N n').
      { pose proof (lengthN_kcSU bs) as X. rewrite N.add_0_r in X. exact X. }
      rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
      replace (65536 <? Z.to_N n')%N with false by (symmetry; apply N.ltb_ge; clear - NR; lia).
      apply implMD_bind_cps.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.pieces_belowSU librep LR_FRAME F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      assert (FRM1 : rw_cells psegsUS m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).

      assert (PBS1 : bytes_at psegsUS m1 AddrUS.d_sc_file (to_bytes bs)).
      { eapply bytes_at_transport; [exact PBS| exact MU1|]. rewrite to_bytes_length. cbn. clear - SCF BL ZL AL CE RZ PZ0. zlenS. lia. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.kp_presSU_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold SU_DS_FRAME; lia)) as PR01.

      eapply implMD_mono.
      { eapply (ZB F d st m1 c LA LBL (sp + -48) n' FR fc);
          first [ exact AOK| exact V1| exact REL| exact WF| exact CH1| exact SCR1| exact HP1| exact CB| exact LR1| exact AEF1| exact SO1
                | exact PAY1| exact CFG1| exact IB1| exact IB2| exact IB3| exact ERR1| exact UP1| exact UR1| exact SYS1| exact SB1| exact MI1
                | exact AUX1| exact FRM0| exact ST1 | idtac ].
        all: try (clear - RZ PZ0; lia).
        all: try (clear - SP16 SPV3; unfold SU_DS_FRAME in *; lia).
        all: try (clear - SP16; Z.div_mod_to_equations; lia).
        all: try (clear - NR; lia).
        all: fail "zalloc side". }
      cbv beta. intros [ok d1] st1 ms1 PO.
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m2 & -> & ZC & CB2 & CASE).
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite (ret_pc_even SU_KC_RET1) by (unfold SU_KC_RET1; cbn; lia).
      pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & SYS2 & SB2 & FRK2 & PR12 & ZP2).
      assert (KF2 : kc_frameSU x1 x8 x9 x18 x19 sp m2 scr).
      { unfold kc_frameSU in *. apply (FRK2 _ _ KF1); [lia| unfold SU_V_OFF; cbn; lia]. }
      assert (FRM2 : rw_cells psegsUS m2 sp frame) by (apply (FRK2 _ _ FRM1); [lia| unfold SU_V_OFF; lia]).
      assert (SH2 : stk psegsUS m2 sp (ac_sp F)).
      { pose proof SThi as (SQ0 & SQ1 & _). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.stk_presSU; [exact SH1|]. intros a Ha. apply ZP2; [lia| left; lia| unfold vwin_al, SU_V_OFF; lia]. }
      destruct ok.
      2:{
        destruct CASE as (Ed1 & Ea0 & V2 & CH2 & SCR2 & HP2 & LR2). subst d1 ra0.
        apply implM_prefix'.
        eapply (kc_nullSU x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  FR fc sp (ac_sp F + 432) kind (zlength bs) (ac_lo F) HV0 KZ HN0 LO0 SPH0); [exact ST2| exact KF2| exact MI2|].
        intros m3 -> ST3. apply implMD_ret. apply evt_done.
        pose proof (stk_merge _ _ _ _ _ ST3 SH2 ltac:(lia)) as STF2.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { exists LA, LBL. cbn [snd].
          split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
          split; [exact CB2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|].
          split; [exact SYS2|]. split; [exact SB2|]. split; [exact MI2|]. split; [exact STF2|].
          split; [exact AUX2| first [ exact GZ | split; [ exact GZ |
             
            destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2);
            [ exact ZP2
            | eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|];
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|];
              left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia
            | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
            | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ] ] ]. }
        split; [exact FRM2|].
        split; [eapply presSU_trans; [exact PR01| exact PR12]|].
        cbn [snd]. split; [exact DI|]. apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE]. }

      destruct CASE as (p & A & Ed1 & Ea0 & BR & LOK & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BP2). subst ra0 d1.
      unfold SU_V_OFF in *.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (COPY := firstn (Z.to_nat n') bs) in *.
      assert (ECOPY : map byte_of (ltakeN KEEP_CAP_MAX_U bs) ++ repeatN 0 0 = COPY) by (subst COPY n'; apply kc_copy_eqSU; exact FB).
      rewrite ECOPY.
      assert (LCOPY : length COPY = Z.to_nat n') by (subst COPY n'; apply kc_copy_lengthSU).
      assert (ZLC : zlength COPY = n') by (unfold zlength; rewrite LCOPY; clear - NR; lia).
      assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FB).

      assert (PBS2 : bytes_at psegsUS m2 AddrUS.d_sc_file (to_bytes bs)).
      { eapply rpres_bytes_at; [exact ZP2| exact PBS1| right; left; rewrite to_bytes_length; clear - SCF BL ZL; zlenS; lia|].
        unfold vwin_al. rewrite to_bytes_length. intros a Ha. clear - Ha SCF BL ZL AL CE ALO RZ PZ0. zlenS. lia. }
      assert (SRC2 : bytes_at psegsUS m2 AddrUS.d_sc_file (to_bytes COPY)).
      { pose proof (firstn_skipn (Z.to_nat n') (to_bytes bs)) as E. rewrite <- E in PBS2.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in PBS2. destruct PBS2 as [X _].
        subst COPY. unfold to_bytes in X |- *. rewrite firstn_map in X. exact X. }

      apply implM_prefix'.
      eapply (kc_copySU x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                FR fc sp (ac_sp F + 432) kind (zlength bs) (ac_lo F) HV0 KZ HN0 LO0 SPH0
                _ m2 scr _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A + 16) n' (to_bytes COPY) (repeat (Z_to_bv 8 0) (Z.to_nat n')));
        [exact ST2| exact KF2| exact MI2| clear - BA1; lia| clear - BA4 AH; lia| exact NR
        | unfold SU_KC_SRC; clear - SCF NR; lia
        | exact SRC2| rewrite to_bytes_length; exact LCOPY| exact BP2
        | unfold SU_KC_SRC; clear - SCF BA4 BA5 NR; lia
        | left; clear - BA4 CE; lia|].
      intros m3 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 MU23 WM23 MI3 ST3 DST3 SRC3.

      set (c2 := zgrow_c c A (16 + n')) in *.
      assert (EAR2 : mv_arena c2 = A) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (EHV2 : mv_h c2 = mv_h c) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (PWS2 : pws c2 = pws c) by (unfold pws; rewrite EHV2; reflexivity).
      set (dz := zgrant d p (16 + n')) in *.
      assert (V3 : VAT psegsUS m3 (ac_sp F + 432) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU23| exact WM23| rewrite vcells_size; unfold VSIZE; cbn; clear - BA4 CE ALO; lia]. }
      assert (SH3 : stk psegsUS m3 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SH2| exact MU23| exact WM23| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST3 SH3 ltac:(lia)) as STF3.
      assert (FRM3 : rw_cells psegsUS m3 sp frame) by (eapply rw_cells_transport; [exact FRM2| exact MU23| exact WM23| cbn; lia]).
      assert (NL3 : MemInvSUcNL hp F dz st1 m3 c2 ((p, A, 16 + n') :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dz)))).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F d dz st st1 m1 m2 m3 [(A + 16, A + 16 + n')] c c2 LA LBL p A n' (sp + -48)).
      all: [> exact AOK
        | exact IB1
        | exact IB2
        | exact IB3
        | exact ZC
        | idtac
        | exact CH2
        | exact SCR2
        | exact HP2
        | exact CB2
        | exact BR
        | idtac
        | exact SYS2
        | exact SB2
        | idtac
        | exact MU23
        | exact WM23
        | idtac
        | exact MI3
        | exact STF3
        | exact V3
        | exact REL2
        | exact WF2
        | exact EAR2
        | exact EHV2
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity
        | reflexivity ].
      3: {  
        split; [ exact GZ |].
        destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2).
        exact ZP2.
        eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|]; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|]; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia.
        intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia.
      }
        all: try lia.
        all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow; constructor; [cbn; right; right; lia| constructor]).
        all: fail "grow side". }

      assert (LR3 : librep m3 d (pws c) LA LBL).
      { apply (LR_FRAME m2 m3 d (pws c) LA LBL LR2); [| eapply arena_chain_blocks_of; exact CH1].
        intros a Ha. apply MU23.
        assert (R : 0 <= a < 2^64 /\ (a < A + 16 \/ A + 16 + n' <= a)).
        { destruct Ha as [Ha|[Ha|Ha]].
          - destruct Ha as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4 AH. lia.
          - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
            assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4 AH. lia.
          - unfold PLIB_W_LO, PLIB_W_HI in Ha. lia. }
        rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (VIEW : keep_viewSU librep COPY (A + 16) m3 dz (pws c2) ((p, A, 16 + n') :: LA) LBL).
      { split; [| split].
        - exists p, A, (16 + n'), LA, d. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [reflexivity|]. rewrite PWS2. exact LR3.
        - pose proof (rw_cells_bytes_at _ _ _ _ DST3) as X. cbn [cells_bytes cbytes app] in X. rewrite app_nil_r in X. exact X.
        - exists p, A, (16 + n'), LA. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite ZLC; lia|].

          split; [rewrite ZLC; clear - NR; lia|].
          split.
          +
            intros a Ha. rewrite ZLC in Ha. split.
            * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PDSL_STATICS. clear - Ha BA1 BA4 BA5 AH. lia.
            * intros (b & Hb & Hr). apply In_lib_arena in Hb.
              assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D.
              cbn [blk_addr blk_size fst snd] in D. clear - Ha Hr D. lia.
          +
            intros j Hj Hocc. rewrite PWS2. rewrite !nthN_nth in *.
            pose proof (SLOTW m2 d (pws c) LA LBL st1 (ac_lb F) (p, A, 16 + n') m2 LR2 HP2 ltac:(cbn; clear - NR; lia) ltac:(cbn; clear - NR; lia)
                          (N.to_nat j) ltac:(clear - Hj; lia)) as X.
            cbn [blk_addr fst] in X. apply X. exact Hocc. }
      assert (MC3 : MemInvSUc (keep_viewSU librep COPY (A + 16)) hp F dz st1 m3 c2).
      { apply (proj2 (MemInvSUc_NL (keep_viewSU librep COPY (A + 16)) hp F dz st1 m3 c2)).
        exists ((p, A, 16 + n') :: LA), LBL. split; [exact NL3| exact VIEW]. }
      assert (DI1 : dinv dz) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.zgrant_dinvKU; [exact DI| exact WF2| clear - NR; lia]).
      assert (PR23 : presSU F (winVSU F) m2 m3).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.presSU_heap_writeK F st1 LA LBL (p, A, 16 + n') m2 m3 (A + 16) n'); [exact AOK| exact HP2| cbn; lia| cbn; lia| exact MU23| exact WM23]. }

      assert (HBO : hbytes_ok (hput_eS kind (DslZlibS.obj_of_kind kind COPY) (Z.of_N (lengthN COPY)))).
      { intros bs1 Hb. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU kind COPY KO) as [[_ E]|[_ E]]; rewrite E in Hb; cbn in Hb.
        all: destruct Hb as [Hb|Hb]; inversion Hb.
        all: exact FBC. }


      assert (PR03 : presSU F (winVSU F) m m3) by (eapply presSU_trans; [exact PR01|]; eapply presSU_trans; [exact PR12| exact PR23]).
      pose proof (LocalePresSU.LOCALE_OK_presSU F (winVSU F) m m3 PR03 LOCE) as LOC3.
      assert (TKZ : d_alloc_n dz + GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { pose proof (mf_alloc_n _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.zgrant_mfKU d p (16 + n') PCFE)) as AN.
        fold dz in AN. clear - AN TKE. lia. }
      apply evt_done. apply implMD_bind_cps.
      replace (Z_to_bv 64 n') with (Z_to_bv 64 (Z.of_N (lengthN COPY))) by (rewrite lengthN_length; f_equal; unfold zlength in ZLC; lia).
      change (Z_to_bv 64 SU_KC_HPUT) with (Z_to_bv 64 SU_DSL_HPUT).
      eapply implMD_mono.
      { eapply (HPUT (keep_viewSU librep COPY (A + 16)) F dz st1 m3 c2 kind (DslZlibS.obj_of_kind kind COPY) (A + 16) (Z.of_N (lengthN COPY)) sp frame);
          [ exact (FILE kind COPY (A + 16) KO ltac:(clear - BA1 BA4 AH NR; lia))| exact AOK| exact MC3| exact DI1| exact FRM3| exact FSZ| exact SP16| exact SPV3
          | clear - RH; lia
          | destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU kind COPY KO) as [[-> E]|[-> E]]; rewrite E; reflexivity
          | intros g Eg; destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU kind COPY KO) as [[_ E]|[_ E]]; rewrite E in Eg; discriminate Eg
          | rewrite lengthN_length; clear - LCOPY NR; lia
          | exact RA2| exact FRM0| exact HBO| exact LOC3| exact TKZ ]. }
      cbv beta. intros [slot d2] st2 ms2 PO2.
      destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                       & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFG & DIK & Ed2 & DI2 & SLT & PWv).
      apply implMD_ret. apply evt_done. cbn [snd].
      eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
      split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|]. split; [exact FRc4|].
      split. { eapply presSU_trans; [exact PR01|]. eapply presSU_trans; [exact PR12|]. eapply presSU_trans; [exact PR23| exact PR34]. }
      split; [exact DI2|].

      assert (PCZ : d_pc dz <= d_fe dz) by exact PCFE.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.zgrant_mfKU d p (16 + n') PCFE) as M1. fold dz in M1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.u8DS_mfKU dz PCZ) as M2.
      set (d1u := snd (u8DS dz)) in *.
      assert (PC1 : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.sd_h_mfKU; apply mf_refl; [lia| exact PC1]).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.kill_gz_mfKU (hclr slot d1u) dk KFG PC1) as M3.
      rewrite Ed2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.sd_h_mfKU.
      assert (MT : mf (0 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d dk).
      { eapply mf_trans; [exact M1| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
      eapply mf_mono; [exact MT| unfold GzCloseM.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S; lia].
  Qed.
End KeepCapProofSU.


Theorem keep_capSU_gen {rc : runConstT}
    (gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
    (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop) (GZCLOSE_STACK_SU : Z) :
  zalloc_siteA_r2_stmt librep hp -> LR_VM_lawSU librep -> LR_ARENA_lawSU librep -> RMallocE.rmalloc_stmt_e -> towrite_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNewTU.SLOTW_T librep ->
  keep_capSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
Proof.
  intros ZS LRV LRA MAL TW SLW KILL HPUT FILE LRF.
  exact (keep_capSU_gen_body gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU (ZS LRF LRV LRA MAL TW) SLW KILL HPUT FILE LRF).
Qed.
