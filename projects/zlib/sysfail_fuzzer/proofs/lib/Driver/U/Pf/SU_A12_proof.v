(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU zalloc_siteA_r2 zinl_grantO_r2 dcopy_call_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rw_cells_nil12SU : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_12SU : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
Definition al16S12 (x : Z) : Prop := x mod 16 = 0.
Definition al8S12 (x : Z) : Prop := x mod 8 = 0.
Lemma su12_entry_arm : S12_ENTRY = SU_ARM_ENTRY 12.
Proof. vm_compute. reflexivity. Qed.

 
Definition ZF_def_copySU12 : list Z := str "def_copy rc=%d"%string ++ [10] ++ [0].
Lemma zline_def_copySU12 : forall rcx, -2^31 <= rcx < 2^31 ->
  renders ZF_def_copySU12 [PA_i rcx] (s"def_copy rc=" ++ sdecZ rcx ++ [10]).
Proof. intros. unfold ZF_def_copySU12. pp_zline. Qed.
Lemma copy_lineSU12_len : forall rcx, 1 <= zlength (s"def_copy rc=" ++ sdecZ rcx ++ DslZlib.nl) <= 239.
Proof.
  intros. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.sdecZ_lengthSU rcx) as L2. cbv delta [DslBytes.byte] in L2.
  generalize dependent (sdecZ rcx). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma copy_lineSU12_bytes : forall rcx, Forall (fun ch => 0 <= ch < 256) (s"def_copy rc=" ++ sdecZ rcx ++ DslZlib.nl).
Proof.
  intros. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
 
Lemma zgrant_mf12 : forall (d : DS) p t, d_pc d <= d_fe d ->
  mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.


Lemma u8DS_mf12 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.u8DS d)).
Proof.
  intros d LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.u8DS. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply mf_refl; lia.
  - apply Z.leb_gt in E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma kill_gz_mf12 : forall (X dk : DS), kill_frame_gz X dk -> d_pc X <= d_fe X -> mf GZCLOSE_TICKS_S X dk.
Proof.
  intros X dk [E _ T] LE. rewrite E. unfold ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma sd_h_mf12 : forall k (d dd : DS) h, mf k d dd -> mf k d (sd_h dd h).
Proof. intros k d dd h M. destruct M. destruct dd. constructor; cbn in *; assumption. Qed.

Section Arm12SU.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis Z12S : zstepS 12%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK12S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 12%N.
  Hypothesis BKK12S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 12%N.
  Hypothesis KILL_SU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis WD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv
                    librep hp GZCLOSE_STACK_SU.
  Hypothesis ZA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zalloc_siteA_r2_body librep hp.
  Hypothesis DC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.dcopy_call_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv
                    librep hp GZCLOSE_STACK_SU.
  Hypothesis NOTE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.note_siteGSU_stmt.

  Theorem su12_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 12%N.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp gz_defrep gz_infrep gz_rhinv gz_whinv
    GZCLOSE_STACK_SU LR_FRAME LR_VM LR_HP_NZ LR_FA_READY Z12S KILL_SU HPUT_SU GZS_LE TW WD ZA DC NOTE.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 12%N d) with (zstepS 12%N d).
    rewrite Z12S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_copy.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps)
      with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.want_def_mPSU.
    rewrite <- su12_entry_arm. unfold wz in *.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    assert (SPD16 : al16S12 (ac_sp F - 352)) by (unfold al16S12; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S12 (ac_sp F - 352)) by (unfold al8S12; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8S12 (ac_sp F - 352 + 128)) by (unfold al8S12; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.    
     
    pose proof (rw_cells_split_CB psegsUS m (ac_sp F - 352) [] 248 loc [] [128; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 128 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsSU m (ac_sp F - 352) [CB 128 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 128) with 128 in LW1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 w128)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su12_s0 _ (ac_sp F - 352) (Z_to_bv 64 w128) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.stk_store_cellSU m m1 (ac_lo F) (ac_sp F) (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 352 + 128, ac_sp F - 352 + 136)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 352 + 128) (ac_sp F - 352 + 136)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold SU_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsUS m1 (ac_sp F - 352) [CB 128 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsUS m1 (ac_sp F - 352 + 128 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
     
    assert (WID : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.WD_DEPTH_SU GZCLOSE_STACK_SU <= 20608).
    { pose proof GZS_LE as G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S in G.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.WD_DEPTH_SU,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.WD_FRAME_SU,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.HPUT_DEPTH_SU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    eapply implMD_bind.
    { eapply (WD KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F (ac_sp F - 352) [] d st m1 c (ac_sp F - 352 + 128)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil12SU; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.ZD_TICKS_SU; lia.
      - lia.
      - right. unfold SU_DS_FRAME, SU_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      -  
        refine (proj2 (proj2 (ExitKitUS.exit_kitSU_munch _ m m1 MU1 WM1 _ XK))).
        intros a Ha. pose proof (ExitKitUS.exit_kit_cells_imgSU a Ha) as (I1 & _).
        cbn. split; [| exact I]. lia.
      -  
        unfold GzCloseM.GZCLOSE_TICKS_S. lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S12_RET_WD) by (unfold S12_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsUS m1 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU.hnWinOSU F (ac_sp F - 352 + 128) a) ->
                      rw_cells psegsUS m2 A cs).
    { intros A cs H HA HB HW. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO;
        [exact H| exact PR2| unfold SU_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsUS m2 (ac_sp F - 352) [CB 128 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (LC22 : rw_cells psegsUS m2 (ac_sp F - 352 + 128 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_12SU, LSV in Ha; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in Ha; unfold winVSU in X; lia. }
    assert (PR02 : presSU F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU F) m m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR01]. intros a Ha. right. unfold SU_DS_FRAME. cbv beta in Ha. lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR2].
        intros a [X|[_ X]]; [left; exact X| right; unfold SU_DS_FRAME; lia]. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su12_s1 _ (ac_sp F - 352) pv m2 FR2 fc2); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.locals_closeSU m2 (ac_sp F - 352) l0 w' l2 LC02 N2 LC22) as (loc2 & LOC2).
      unfold arm_postSU.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LOC2|].
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono;
          [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU_arm F)| exact PR02]. }
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CBK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
      lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTRm2] | _ => idtac end.    
      pose proof (proj1 (stk_split psegsUS m2 (ac_lo F) (ac_sp F - 352) (ac_sp F) ST2 ltac:(lia))) as STL2.
      assert (ZAS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.ZALLOC_STACK <= 16384) by (vm_compute; discriminate).
      eapply implMD_bind.
      { eapply (ZA F d2 st2 m2 c2 LA2 LBL2 (ac_sp F - 352) 112 FR2 fc2).
        all: first [ exact AOK | exact V2 | exact REL2 | exact WF2 | exact CH2 | exact SCR2 | exact HP2 | exact CBK2 | exact LR2
                   | exact AEF2 | exact SO2 | exact PAY2 | exact CFG2 | exact IB12 | exact IB22 | exact IB32 | exact ERR2
                   | exact UP2 | exact UR2 | exact SYS2 | exact SB2 | exact MEMI2 | exact STL2 | exact AUX2 | exact FC2
                   | exact FRM2 | exact SPD16
                   | (unfold SU_DS_FRAME; lia)
                   | lia
                   | (idtac "UNSOLVED-ZA"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ok d3 st3 ms3 PO3.
      destruct PO3 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & -> & ZC3 & CB3 & RES3).
      rewrite (ret_pc_even S12_RET_ZA) by (unfold S12_RET_ZA; cbn; lia).
      destruct ok.
      +  
        destruct RES3 as (p & A & -> & -> & RB & DL & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & Z3).
        pose proof ZC3 as (MEMI3 & STK3 & ERR3 & AUX3 & PSO3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & SYS3 & SB3 & KEEP3 & PR23 & RP3).
        assert (LC03 : rw_cells psegsUS m3 (ac_sp F - 352) [CB 128 l0]) by (apply KEEP3; [exact LC02| lia| cbn; unfold SU_V_OFF; lia]).
        assert (N3 : rw_cells psegsUS m3 (ac_sp F - 352 + 128) [C8 w']) by (apply KEEP3; [exact N2| lia| cbn; unfold SU_V_OFF; lia]).
        assert (LC23 : rw_cells psegsUS m3 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply KEEP3; [exact LC22| lia| cbn; unfold SU_V_OFF; lia]).
        assert (SV3 : rw_cells psegsUS m3 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
        { apply KEEP3; [exact SV2| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia]. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.locals_closeSU m3 (ac_sp F - 352) l0 w' l2 LC03 N3 LC23) as (loc3 & LOC3).
        assert (STF3 : stk psegsUS m3 (ac_sp F - 352) (ac_sp F)).
        { assert (FULL3 : rw_cells psegsUS m3 (ac_sp F - 352) ([CB 248 loc3] ++ map C8 sv)).
          { apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC3|].
            cbn [cells_size csize Nat.add]. replace (ac_sp F - 352 + Z.of_nat 248) with (ac_sp F - 352 + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia).
            exact SV3. }
          pose proof (stk_of_rw_cells psegsUS m3 _ _ FULL3) as S.
          replace (ac_sp F - 352 + Z.of_nat (cells_size ([CB 248 loc3] ++ map C8 sv))) with (ac_sp F) in S; [exact S|].
          rewrite cells_size_app || idtac. cbn [cells_size csize]. rewrite cells_size_map_C8_12SU, LSV. lia. }
        assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)) by (apply (stk_merge psegsUS m3 (ac_lo F) (ac_sp F - 352) (ac_sp F)); [exact STK3| exact STF3| lia]).
        assert (GR3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zinl_grantO_r2.zinl_grantP librep hp F d2 st2 c2 LA2 LBL2 m2 (ac_sp F - 352) 112
                        st3 m3 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) p A).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zinl_grantO_r2.zinl_grantP.
          repeat (split; [first [ exact ZC3 | reflexivity | exact RB | exact DL | exact V3 | exact REL3 | exact WF3 | exact CH3 | exact SCR3
                                | exact HP3 | exact CB3 | exact LR3 ]|]).
          exact Z3. }
        assert (QR : 0 <= A + 16 < 2^64 /\ A + 16 <> 0) by (unfold rblock_range in RB; lia).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
        eapply (su12_s2 _ (ac_sp F - 352) pv (A + 16) m3 FR2 fc2); [lia| intros X; exfalso; lia|].
        intros QNZ. apply evt_done. cbn beta iota zeta.
        eapply implMD_bind.
        { eapply (DC F (ac_sp F - 352) [] d2 st2 st3 m2 m3 c2 LA2 LBL2 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) p A pv hnv slot z ist).
          

          all: lazymatch goal with
               | |- (forall _ _, _ -> _ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU _ _) /\ _ =>
                   split; [ exact GZB2
                          | destruct ASTRm2 as (saAS & CKAS & AOKAS); exists saAS; split; [| exact AOKAS];
                            assert (ZAAS : Z.of_nat (cells_size [CB 40001 saAS]) = 40001) by (vm_compute; reflexivity);
                            assert (IAAS : SU_SC_ASTR + 40001 <= 2^40) by (clear - CKAS; unfold SU_SC_ASTR; cbn; lia);
                            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact RP3| exact CKAS| |];
                            rewrite ZAAS;
                            [ clear - CKAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                              right; left; cbn; lia
                            | intros aAS HaAS XaAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XaAS;
                              clear - HaAS XaAS IAAS AL ALO ARS; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                              lia ] ]
               | |- _ => idtac
               end.
          all: first [ exact AOK | exact GR3 | reflexivity | exact SYS3 | exact SB3 | exact ST3 | exact CB3 | exact GZB2 | exact IB12
                     | exact IB22 | exact IB32 | exact DI2 | exact SLT | exact NTH | exact PWSL | exact PVP | exact HNR | exact FRM2
                     | exact SPD16
                     | (apply rw_cells_nil12SU; lia)
                     | (unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia)
                     | (unfold SU_DS_FRAME; lia)
                     | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.DCOPY_DEPTH_SU; lia)
                     | (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia)
                     | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; pose proof (mf_alloc_n _ _ _ MF2); gzt; lia)
                     | (lazymatch goal with |- context [S12_RET_DC] => unfold S12_RET_DC; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity end)
                     | (lazymatch goal with |- context [S12_RET_DC] => unfold S12_RET_DC; vm_compute; reflexivity end)
                     | lia
                     | (idtac "UNSOLVED-DC"; match goal with |- ?G => idtac G end; fail 1) ]. }
        cbv beta. intros [od rcv] d4 st4 ms4 PO4.
        destruct PO4 as (e0 & e1 & e2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & e3 & e4 & e5 & e6 & FR4 & fc4 & m4 & -> & FC4 & RCR
                         & DI4 & MF34 & PR34 & ERR4 & FRM4 & KEEP4 & ODC).
        rewrite (ret_pc_even S12_RET_DC) by (unfold S12_RET_DC; cbn; lia).
        cbv beta iota.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
        eapply (su12_s3 _ (ac_sp F - 352) (Z_to_bv 64 rcv) m4 FR4 fc4).
        apply evt_done.
        assert (OB4 : d_out_bytes d4 + 239 * 2 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF34) as O1. pose proof (mf_out_bytes _ _ _ MF2) as O2.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant in O1.
          cbn [d_out_bytes sd_arena sd_live sd_blocks sd_arena_calls] in O1.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU in O1. gzt. lia. }
         
        assert (LC04 : rw_cells psegsUS m4 (ac_sp F - 352) [CB 128 l0]) by (apply KEEP4; [exact LC03| lia| cbn; unfold SU_V_OFF; lia]).
        assert (N4 : rw_cells psegsUS m4 (ac_sp F - 352 + 128) [C8 w']) by (apply KEEP4; [exact N3| lia| cbn; unfold SU_V_OFF; lia]).
        assert (LC24 : rw_cells psegsUS m4 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply KEEP4; [exact LC23| lia| cbn; unfold SU_V_OFF; lia]).
        assert (SV4 : rw_cells psegsUS m4 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
        { apply KEEP4; [exact SV3| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia]. }
        assert (FS12 : Z.of_nat (cells_size ([CB 128 l0] ++ [C8 w'] ++ [CB 112 l2] ++ map C8 sv)) = 352).
        { cbn [app cells_size csize]. rewrite cells_size_map_C8_12SU, LSV. lia. }
        assert (FR12 : rw_cells psegsUS m4 (ac_sp F - 352) ([CB 128 l0] ++ [C8 w'] ++ [CB 112 l2] ++ map C8 sv)).
        { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LC04|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 128) with 128.
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact N4|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 8) with 8.
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LC24|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F - 352 + 128 + 8 + Z.of_nat 112) with (ac_sp F - 352 + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia).
          exact SV4. }
        destruct od as [dd|].
        * destruct ODC as (RC0 & P & PL & MC4).
          pose proof PL as [PLpv PLframe PLvm PLkinds PLclear PLkill PLfile].
          eapply implMD_bind.
          { eapply (NOTE P hp PLframe PLvm
                      TW F (ac_sp F - 352) d4 st4 m4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c c2 A (16 + 112))
                      ZF_def_copySU12 (s"def_copy rc=" ++ sdecZ rcv ++ DslZlib.nl) [PA_i rcv] S12_FMT []
                      ([CB 128 l0] ++ [C8 w'] ++ [CB 112 l2] ++ map C8 sv)).
            1: exact AOK.
            1: exact MC4.
            1: exact FR12.
            1: (rewrite FS12; unfold SU_DS_FRAME; lia).
            1: exact SPD16.
            1: (unfold SU_DS_FRAME; lia).
            1: (unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia).
            1: (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia).
            1: (vm_compute; reflexivity).
            1: (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app]; split;
                 [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU rcv RCR)| exact I]).
            1: (unfold DslZlib.nl; apply zline_def_copySU12; exact RCR).
            1: (vm_compute; reflexivity).
            1: apply copy_lineSU12_len.
            1: apply copy_lineSU12_bytes.
            1: (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia).
            1: lia.
            1: exact FC4. }
          cbv beta. intros [] d6 st6 ms6 PO6.
          destruct PO6 as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                           & MC6 & FRM6 & PR46 & MU6 & WM6).
          cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
          rewrite (ret_pc_even S12_RET_NOTE) by (unfold S12_RET_NOTE; cbn; lia).
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 l0] _) FRM6) as [LC06 R6]. cbn [cells_size csize Nat.add] in R6.
          change (Z.of_nat 128) with 128 in R6.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 w'] _) R6) as [N6 R6b]. cbn [cells_size csize Nat.add] in R6b.
          change (Z.of_nat 8) with 8 in R6b.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 112 l2] _) R6b) as [LC26 SV6]. cbn [cells_size csize Nat.add] in SV6.
          replace (ac_sp F - 352 + 128 + 8 + Z.of_nat 112) with (ac_sp F - 352 + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
          clear R6 R6b.
          pose proof MC6 as (LA6 & LBL6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _ & GZB6).
          lazymatch type of GZB6 with _ /\ _ => destruct GZB6 as [GZB6 ASTRm6] | _ => idtac end.    
          set (l1 := s"def_copy rc=" ++ sdecZ rcv ++ DslZlib.nl) in *.
          assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply copy_lineSU12_len).
          assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
          assert (MF46 : mf 1 d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4))
            by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC4]).
          assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4))
            by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [lia| lia| exact DI4]).
          assert (MF06 : mf ((6 + GzCloseM.GZCLOSE_TICKS_S) + 0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU + 1) d
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4)).
          { assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact (zgrant_mf12 d2 p (16 + 112) PC2)| |]| exact MF34| |]| exact MF46| |].
            all: first [lia | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; gzt; lia)]. }
          rewrite (proj2 (Z.eqb_eq rcv Z_OK) RC0). cbv beta iota.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
          eapply (su12_s4 _ (ac_sp F - 352) rcv (A + 16) w' m6 FR6 fc6);
            [exact RCR| exact MEMI6| exact N6| intros X; exfalso; apply X; rewrite RC0; reflexivity|].
          intros RZ. apply evt_done.
          rewrite W'E.
          

          assert (LOC6 : GzLocaleP.LOCALE_OK psegsUS m6 (Z_to_bv 64 RATP)).
          { assert (LOCP : forall W a, ExitKitUS.locale_tlsSU a -> ArmStmtSU.pclientSU F W a).
            { intros W a Ha. right. right.
              pose proof (ExitKitUS.exit_kit_cells_imgSU a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
              assert (B : (PRELRO_LO <=? RATP - 48) && (RATP - 40 <=? GLOBALS_TOP) = true) by (vm_compute; reflexivity).
              apply andb_prop in B. destruct B as [B1 B2]. apply Z.leb_le in B1, B2. unfold ExitKitUS.locale_tlsSU in Ha.
              split; [lia|]. unfold ArmStmtSU.plib_wSU.
              intros [H|[H|[H|H]]]; [exact (I2 H)| exact (I3 H)| exact (I4 H)| exact (I5 H)]. }
            pose proof ZC3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PRZ3 & _).
            assert (LOC1 : GzLocaleP.LOCALE_OK psegsUS m1 (Z_to_bv 64 RATP)).
            { refine (proj2 (proj2 (ExitKitUS.exit_kitSU_munch _ m m1 MU1 WM1 _ XK))).
              intros a Ha. pose proof (ExitKitUS.exit_kit_cells_imgSU a Ha) as (I1 & _). cbn. split; [| exact I]. lia. }
            apply (ExitKitUS.LOCALE_OK_magreeSU (ArmStmtSU.pclientSU F (ArmStmtSU.winVSU F)) m4 m6 PR46 (LOCP _)).
            apply (ExitKitUS.LOCALE_OK_magreeSU (ArmStmtSU.pclientSU F (ArmStmtSU.winVSU F)) m3 m4 PR34 (LOCP _)).
            apply (ExitKitUS.LOCALE_OK_magreeSU (ArmStmtSU.pclientSU F (ArmStmtSU.winVSU F)) m2 m3 PRZ3 (LOCP _)).
            apply (ExitKitUS.LOCALE_OK_magreeSU _ m1 m2 PR2 (LOCP _)).
            exact LOC1. }
          eapply implMD_bind.
          { eapply (HPUT_SU P F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4) st6 m6 _ K_DEF (ZO_def z dd) (A + 16) hnv
                      (ac_sp F - 352) ([CB 128 l0] ++ [C8 (Z_to_bv 64 hnv)] ++ [CB 112 l2] ++ map C8 sv)).
            all: first [ exact LOC6 | exact PL | exact AOK | exact MC6 | exact DI6 | exact FC6 | exact SPD16 | exact HNR
                       | (rewrite W'E in FRM6; exact FRM6)
                       | (cbn [app cells_size csize]; rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_FRAME; lia)
                       | (unfold SU_DS_FRAME; lia)
                       | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.HPUT_DEPTH_SU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.KILL_STACK_SU;
                          pose proof GZS_LE as G; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S in G; lia)
                       | (intros g E; discriminate E)
                       | (intros bs [E|E]; discriminate E)
                       | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.kind_okS; cbn; first [reflexivity | tauto | lia])
                       | (unfold S12_RET_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                       | lia
                       | (pose proof (mf_alloc_n _ _ _ MF06); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU in *; gzt; lia)
                       | (idtac "UNSOLVED-HPUT"; match goal with |- ?G => idtac G end; fail 1) ]. }
          cbv beta. intros slot7 d7 st7 ms7 PO7.
          destruct PO7 as (ra7 & k0 & k1 & k2 & j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & k3 & k4 & k5 & k6 & FR7 & fc7 & m7 & dk & c7
                           & -> & FC7 & MC7 & FRM7 & PR67 & SLE & KFG & DIK & -> & DI7 & SLT7 & PW7).
          rewrite (ret_pc_even S12_RET_HPUT) by (unfold S12_RET_HPUT; cbn; lia).
           
          set (d6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4) in *.
          assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF46); pose proof (mf_fe _ _ _ MF46); lia).
          pose proof (u8DS_mf12 d6 PC6) as MU8.
          set (du := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.u8DS d6)) in *.
          assert (PCU : d_pc du <= d_fe du) by (pose proof (mf_pc _ _ _ MU8); pose proof (mf_fe _ _ _ MU8); lia).
          assert (MCL : mf 0 du (hclr slot7 du)) by (unfold hclr; apply sd_h_mf12; apply mf_refl; lia).
          assert (PCC : d_pc (hclr slot7 du) <= d_fe (hclr slot7 du)) by (pose proof (mf_pc _ _ _ MCL); pose proof (mf_fe _ _ _ MCL); lia).
          pose proof (kill_gz_mf12 _ _ KFG PCC) as MKG.
          pose proof (sd_h_mf12 _ _ _ (set_nthN slot7 (d_h dk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS K_DEF (ZO_def z dd) hnv)) MKG) as MK7.
          assert (MF07 : mf ((((6 + GzCloseM.GZCLOSE_TICKS_S) + 0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU + 1) + 0 + 0)
                               + GZCLOSE_TICKS_S) d (sd_h dk (set_nthN slot7 (d_h dk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.hput_eS K_DEF (ZO_def z dd) hnv)))).
          { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF06| exact MU8| |]| exact MCL| |]| exact MK7| |].
            all: first [lia | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; gzt; lia)]. }
           
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 l0] _) FRM7) as [LC07 R7]. cbn [cells_size csize Nat.add] in R7.
          change (Z.of_nat 128) with 128 in R7.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 hnv)] _) R7) as [N7 R7b]. cbn [cells_size csize Nat.add] in R7b.
          change (Z.of_nat 8) with 8 in R7b.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 112 l2] _) R7b) as [LC27 SV7]. cbn [cells_size csize Nat.add] in SV7.
          replace (ac_sp F - 352 + 128 + 8 + Z.of_nat 112) with (ac_sp F - 352 + SU_DS_SAVES_OFF) in SV7 by (unfold SU_DS_SAVES_OFF; lia).
          clear R7 R7b.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.locals_closeSU m7 (ac_sp F - 352) l0 (Z_to_bv 64 hnv) l2 LC07 N7 LC27) as (loc7 & LOC7).
          assert (PR07 : presSU F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU F) m m7).
          { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR67];
              exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F)].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR46];
              intros a X; first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F a X) | left; exact X]].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR34];
              exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F)].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR02|].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR23].
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F). }
           
          apply implMD_ret.
          eapply (su12_s5 _ (ac_sp F - 352) m7 FR7 fc7).
          apply evt_done.
          rewrite RZ.
          unfold arm_postSU.
          do 31 eexists. split; [reflexivity|].
          split; [exact FC7|]. split; [rewrite ?RZ; cbv [DSL_OK DSL_LIBERR DSL_SKIP]; lia|]. split; [eexists; exact MC7|].
          split; [exact SV7|].
          split; [exact LOC7|].
          split.
          { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono;
              [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU_arm F)| exact PR07]. }
          eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; gzt; lia].
        * destruct ODC as (RCN & MC4).
          eapply implMD_bind.
          { eapply (NOTE librep hp LR_FRAME LR_VM
                      TW F (ac_sp F - 352) d4 st4 m4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c c2 A (16 + 112))
                      ZF_def_copySU12 (s"def_copy rc=" ++ sdecZ rcv ++ DslZlib.nl) [PA_i rcv] S12_FMT []
                      ([CB 128 l0] ++ [C8 w'] ++ [CB 112 l2] ++ map C8 sv)).
            1: exact AOK.
            1: exact MC4.
            1: exact FR12.
            1: (rewrite FS12; unfold SU_DS_FRAME; lia).
            1: exact SPD16.
            1: (unfold SU_DS_FRAME; lia).
            1: (unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia).
            1: (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia).
            1: (vm_compute; reflexivity).
            1: (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app]; split;
                 [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.arg_i_ofSU rcv RCR)| exact I]).
            1: (unfold DslZlib.nl; apply zline_def_copySU12; exact RCR).
            1: (vm_compute; reflexivity).
            1: apply copy_lineSU12_len.
            1: apply copy_lineSU12_bytes.
            1: (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia).
            1: lia.
            1: exact FC4. }
          cbv beta. intros [] d6 st6 ms6 PO6.
          destruct PO6 as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                           & MC6 & FRM6 & PR46 & MU6 & WM6).
          cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
          rewrite (ret_pc_even S12_RET_NOTE) by (unfold S12_RET_NOTE; cbn; lia).
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 l0] _) FRM6) as [LC06 R6]. cbn [cells_size csize Nat.add] in R6.
          change (Z.of_nat 128) with 128 in R6.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 w'] _) R6) as [N6 R6b]. cbn [cells_size csize Nat.add] in R6b.
          change (Z.of_nat 8) with 8 in R6b.
          pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 112 l2] _) R6b) as [LC26 SV6]. cbn [cells_size csize Nat.add] in SV6.
          replace (ac_sp F - 352 + 128 + 8 + Z.of_nat 112) with (ac_sp F - 352 + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
          clear R6 R6b.
          pose proof MC6 as (LA6 & LBL6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _ & _).
          set (l1 := s"def_copy rc=" ++ sdecZ rcv ++ DslZlib.nl) in *.
          assert (MF46 : mf 1 d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4)).
          { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [subst l1; pose proof (copy_lineSU12_len rcv); lia|].
            pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34). lia. }
          assert (MF06 : mf ((6 + GzCloseM.GZCLOSE_TICKS_S) + 0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU + 1) d
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d4)).
          { assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact (zgrant_mf12 d2 p (16 + 112) PC2)| |]| exact MF34| |]| exact MF46| |].
            all: first [lia | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; gzt; lia)]. }
          apply implMD_ret.
          eapply (su12_s4 _ (ac_sp F - 352) rcv (A + 16) w' m6 FR6 fc6); [exact RCR| exact MEMI6| exact N6| |].
          --  
             intros _. apply evt_done.
             destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.locals_closeSU m6 (ac_sp F - 352) l0 w' l2 LC06 N6 LC26) as (loc6 & LOC6).
             assert (PR06 : presSU F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU F) m m6).
             { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR46];
                 intros a X; first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F a X) | left; exact X]].
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR34];
                 exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F)].
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR02|].
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR23].
               exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F). }
             unfold arm_postSU.
             do 31 eexists. split; [reflexivity|].
             split; [exact FC6|]. split; [unfold DSL_LIBERR; lia|]. split; [eexists; exact MC6|].
             split; [exact SV6|].
             split; [exact LOC6|].
             split.
             { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono;
                 [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU_arm F)| exact PR06]. }
             eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dcopy_call_siteSU.ZD_TICKS_SU; gzt; lia].
          --  
             intros RZ. exfalso. apply RCN. rewrite RZ. reflexivity.
      +  
        destruct RES3 as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
        destruct ZC3 as (MEMI3 & STK3 & ERR3 & AUX3 & PSO3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & SYS3 & SB3 & KEEP3 & PR23 & RP3).
        assert (LC03 : rw_cells psegsUS m3 (ac_sp F - 352) [CB 128 l0]) by (apply KEEP3; [exact LC02| lia| cbn; unfold SU_V_OFF; lia]).
        assert (N3 : rw_cells psegsUS m3 (ac_sp F - 352 + 128) [C8 w']) by (apply KEEP3; [exact N2| lia| cbn; unfold SU_V_OFF; lia]).
        assert (LC23 : rw_cells psegsUS m3 (ac_sp F - 352 + 128 + 8) [CB 112 l2]) by (apply KEEP3; [exact LC22| lia| cbn; unfold SU_V_OFF; lia]).
        assert (SV3 : rw_cells psegsUS m3 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
        { apply KEEP3; [exact SV2| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_12SU, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia]. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.locals_closeSU m3 (ac_sp F - 352) l0 w' l2 LC03 N3 LC23) as (loc3 & LOC3).
        assert (STF3 : stk psegsUS m3 (ac_sp F - 352) (ac_sp F)).
        { assert (FULL3 : rw_cells psegsUS m3 (ac_sp F - 352) ([CB 248 loc3] ++ map C8 sv)).
          { apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC3|].
            cbn [cells_size csize Nat.add]. replace (ac_sp F - 352 + Z.of_nat 248) with (ac_sp F - 352 + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia).
            exact SV3. }
          pose proof (stk_of_rw_cells psegsUS m3 _ _ FULL3) as S.
          rewrite length_app in S || idtac.
          replace (ac_sp F - 352 + Z.of_nat (cells_size ([CB 248 loc3] ++ map C8 sv))) with (ac_sp F) in S; [exact S|].
          rewrite cells_size_app || idtac. cbn [cells_size csize]. rewrite cells_size_map_C8_12SU, LSV. lia. }
        assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)) by (apply (stk_merge psegsUS m3 (ac_lo F) (ac_sp F - 352) (ac_sp F)); [exact STK3| exact STF3| lia]).
        assert (MC3 : MemInvSUc librep hp F d2 st3 m3 c2).
        { exists LA2, LBL2.
          repeat (split; [first [ exact V3 | exact REL2 | exact WF2 | exact CH3 | exact SCR3 | exact HP3 | exact CB3 | exact LR3
                                | exact AEF3 | exact SO3 | exact PAY3 | exact CFG3 | exact IB12 | exact IB22 | exact IB32 | exact ERR3
                                | exact UP3 | exact UR3 | exact SYS3 | exact SB3 | exact MEMI3 | exact ST3 | exact AUX3 ]|]).
          

          lazymatch goal with
          | |- _ /\ _ =>
              split; [ exact GZB2
                     | destruct ASTRm2 as (saAS & CKAS & AOKAS); exists saAS; split; [| exact AOKAS];
                       assert (ZAAS : Z.of_nat (cells_size [CB 40001 saAS]) = 40001) by (vm_compute; reflexivity);
                       assert (IAAS : SU_SC_ASTR + 40001 <= 2^40) by (clear - CKAS; unfold SU_SC_ASTR; cbn; lia);
                       eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact RP3| exact CKAS| |];
                       rewrite ZAAS;
                       [ clear - CKAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP;
                         right; left; cbn; lia
                       | intros aAS HaAS XaAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in XaAS;
                         clear - HaAS XaAS IAAS AL ALO ARS; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *; try unfold ARM_STACK_SU in *;
                         lia ] ]
          | |- _ => exact GZB2
          end. }
        assert (PR03 : presSU F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU F) m m3).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR02|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono; [| exact PR23].
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.winVSU_W15SU F). }
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
        eapply (su12_s2 _ (ac_sp F - 352) pv 0 m3 FR2 fc2); [lia| | intros X; exfalso; lia].
        intros _. apply evt_done. cbn beta iota zeta.
        apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC3|].
        split; [exact SV3|].
        split; [exact LOC3|].
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.presSU_mono;
            [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_lib.W15SU_arm F)| exact PR03]. }
        eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem SU_A12_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A12.SU_A12_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp gz_defrep gz_infrep gz_rhinv gz_whinv
    GZCLOSE_STACK_SU LR_FRAME LR_VM LR_HP_NZ LR_FA_READY Z12S BK12S BKK12S KILL_SU HPUT_SU GZS_LE TW WD ZA DC NOTE.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A12.SU_A12_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 12%N
             su12_core BK12S BKK12S).
  Qed.
End Arm12SU.
