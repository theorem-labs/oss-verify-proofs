(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.                                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A21_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A21.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_site_stmtOSU inflateMark_siteOSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
                                                                                                                    
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

                                                                           
                                                                             
                                                                           
Lemma udigits_aux_lengthSU21 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSU21 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSU21 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSU21 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSU21 (- v)). pose proof (udecZ_lengthSU21 v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma cs_mapC8_SU21 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

                                                          
Definition FMT_inf_query_markSU : list Z := str "inf_query mark=%ld" ++ [10; 0].
Definition query_lineSU (mark : Z) : list Z := s"inf_query mark=" ++ sdecZ mark ++ nl.

Lemma line_inf_query_markSU : forall mark, -2^63 <= mark < 2^63 ->
  renders FMT_inf_query_markSU [PA_li mark] (query_lineSU mark).
Proof. intros mark R. unfold FMT_inf_query_markSU, query_lineSU, nl. pp_line. Qed.

Lemma query_lineSU_len : forall mark, 1 <= zlength (query_lineSU mark) <= 239.
Proof.
  intros mark. unfold query_lineSU, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthSU21 mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_lineSU_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_lineSU mark).
Proof.
  intros. unfold query_lineSU, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

                                                                
Lemma frame_splitSU21 : forall m SPD loc sv, rw_cells psegsUS m SPD (CB 248 loc :: map C8 sv) ->
  rw_cells psegsUS m SPD [CB 248 loc] /\ rw_cells psegsUS m (SPD + SU_DS_SAVES_OFF) (map C8 sv).
Proof.
  intros m SPD loc sv H. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv) in H.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H) as [A B]. split; [exact A| exact B].
Qed.

Section Arm21SU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
                                                                                               
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis KILL_SU : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis WI : want_inf_site_stmtOSU.want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis IMK : inflateMark_siteOSU.inflateMark_siteOSU_stmt librep hp.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z21S : zstepS 21%N = ZArmsGen.op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK21S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 21%N.
  Hypothesis BKK21S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 21%N.

                                                                    
  Lemma wi_depthSU21 : want_inf_site_stmtOSU.WI_DEPTH_SU GZCLOSE_STACK_SU <= 20592.
  Proof using GZS_LE.
    pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
    unfold want_inf_site_stmtOSU.WI_DEPTH_SU, want_inf_site_stmtOSU.WI_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
    lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
      assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
    apply Z.leb_le in CV. lia.
  Qed.

                                                                   
  Theorem query_SU : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 21%N.
  Proof using GZS_LE HPUT_SU IMK KILL_SU LR_FA_READY LR_FRAME LR_HP_NZ LR_VM NOTE TW WI Z21S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR EXK.
    pose proof EXK as (_ & _ & LOCOK).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof wi_depthSU21 as WD.
    assert (VND : (SU_VNOTE_DEPTH <=? 20592) = true) by (vm_compute; reflexivity). apply Z.leb_le in VND.
    assert (IMD : (inflateMark_siteOSU.INFLATEMARK_DEPTH_SU <=? 20592) = true) by (vm_compute; reflexivity). apply Z.leb_le in IMD.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; lia).
    assert (SPB : 0 <= SPD <= 2^64) by (unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; clear - ALO ALS AL ESPD AAB AB47; lia).
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_SU21, LSV. reflexivity. }
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 21%N d) with (zstepS 21%N d).
    rewrite Z21S. unfold ZArmsGen.op_inf_query_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_site_stmtOSU.want_inf_mPSU.
    rewrite <- U21_ENTRY_arm. unfold wz in *.
                                              
    apply PA_fr_lib.implM_prefix'.
    apply su21_s0.
    apply evt_done.
    eapply implMD_bind.
    { eapply (WI KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F SPD frame d st m c 0).
      - exact AOK.
      - exact MI.
      - exact FRM.
      - rewrite FRS. unfold SU_DS_FRAME in *. clear - ESPD. lia.
      - exact SPD16.
      - apply Z.le_refl.
      - unfold ARM_STACK_SU in *. clear - ALS WD. lia.
      - exact DI.
      - exact RM1.
      - unfold want_inf_site_stmtOSU.ZI_TICKS_SU, ARM_TICKS_MAX in *. clear - RM2. lia.
      - unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. clear - RM3. lia.
      - left; reflexivity.
      - exact FC.
      - exact LOCOK.
      - unfold ARM_TICKS_MAX in *. gzt. clear - RM2. lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U21_RET_WI) by (unfold U21_RET_WI; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PRA2 : presSU F (winArmSU F) m m2).
    { eapply PA_hnO.presSU_weakenO; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    assert (OB2 : d_out_bytes d2 + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF2) as OBm. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. gzt. clear - OBm RM3. lia. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
                                          
    apply PA_fr_lib.implM_prefix'.
    eapply (su21_s1 _ pv m2 FR2 fc2); [exact PVR| |].
    -                                                                             
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (frame_splitSU21 m2 SPD loc sv FRM2) as [LOC2 SV2].
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|]. exact AF2.
    -                                                                        
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      apply PA_fr_lib.implM_prefix'.
                                             
      eapply evt_cut.
      { replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c2) 0)) by (rewrite PWSL; reflexivity).
        eapply (IMK F d2 st2 m2 c2 slot z ist hnv SPD frame);
          first [ exact AOK| exact MC2| exact SLT| exact NTH| exact FRM2| exact SPD16| exact FC2| apply Z.le_refl
                | (rewrite FRS; unfold SU_DS_FRAME in *; clear - ESPD; lia)
                | (unfold ARM_STACK_SU in *; clear - ALS IMD; lia)
                | (unfold U21_RET_MARK; vm_compute; reflexivity)
                | (match goal with |- ?G => idtac "SU21_IMK_LEFT" G end; fail 1) ]. }
      cbv beta. intros ms3 (MK & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & fc3 & m3 & -> & FC3 & MC3 & FRM3 & PR3).
      rewrite (ret_pc_even U21_RET_MARK) by (unfold U21_RET_MARK; cbn; lia).
      set (mark := InflateApi2.inflateMark_m ist) in *.
      eapply (su21_s2 _ (Z_to_bv 64 mark) m3 FR2 fc3).
      apply evt_done.
                                                                          
      change (s"inf_query mark=" ++ sdecZ mark ++ nl) with (query_lineSU mark).
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d2 st2 m3 c2 FMT_inf_query_markSU (query_lineSU mark) [PA_li mark]
                  U21_FMT_INF_QUERY [] frame).
        - exact AOK.
        - exact MC3.
        - exact FRM3.
        - rewrite FRS. unfold SU_DS_FRAME in *. clear - ESPD. lia.
        - exact SPD16.
        - apply Z.le_refl.
        - unfold ARM_STACK_SU in *. clear - ALS VND. lia.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPB.
        - vm_compute. reflexivity.
        - cbn [Pf_iface.args_static Pf_iface.arg_static app].
          split; [split; [exact MK| rewrite Z_to_bv_unsigned; reflexivity]| exact I].
        - apply line_inf_query_markSU. exact MK.
        - unfold FMT_inf_query_markSU. vm_compute. reflexivity.
        - apply query_lineSU_len.
        - apply query_lineSU_bytes.
        - unfold zlength. cbn [length Z.of_nat]. unfold SU_V_OFF, SU_DS_FRAME in *. clear - ESPD. lia.
        - exact OB2.
        - exact FC3. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FC4 & Ed4 & MC4
                       & FRM4 & PR4 & MU4 & WM4).
      cbn [snd] in Ed4. subst d4.
      apply implMD_ret.
      rewrite (ret_pc_even U21_RET_NOTE) by (unfold U21_RET_NOTE; cbn; lia).
      eapply (su21_s3 _ mark m4 FR4 fc4); [exact MK|]. intros y10.
      pose proof (query_lineSU_len mark) as LL.
      destruct (frame_splitSU21 m4 SPD loc sv FRM4) as [LOC4 SV4].
      assert (PRA4 : presSU F (winArmSU F) m m4).
      { eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply PA_fr_lib.presSU_trans.
        - eapply PA_hnO.presSU_weakenO; [| exact PR3]. intros a [].
        - eapply PA_hnO.presSU_weakenO; [| exact PR4]. intros a X. left. exact X. }
      assert (MF4 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 1) d (PA_model.vnote_d true (query_lineSU mark) d2)).
      { eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [lia| exact PC2]| gzt; lia| lia]. }
      assert (AF4 : arm_frame d (PA_model.vnote_d true (query_lineSU mark) d2)) by (eapply mf_arm_frame; [exact MF4| vm_compute; discriminate]).
      apply evt_done. unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC4|]. split; [destruct (mark =? - 65536); unfold DSL_LIBERR, DSL_OK; lia|].
      split; [eexists; exact MC4|].
      split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4|]. exact AF4.
  Qed.

                                                                              
  Theorem SU_A21_proof : SU_A21.SU_A21_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK21S BKK21S GZS_LE HPUT_SU IMK KILL_SU LR_FA_READY LR_FRAME LR_HP_NZ LR_VM NOTE TW WI Z21S.
    unfold SU_A21.SU_A21_stmt.
    apply arm_stmtSUxB_of0; [exact query_SU| exact BK21S| exact BKK21S].
  Qed.
End Arm21SU.
