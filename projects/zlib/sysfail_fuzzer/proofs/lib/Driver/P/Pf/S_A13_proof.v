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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require H_hsetS.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS deflateReset_siteOS note_siteGS minvc_reframe_hS
     LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LR_DBLK_S.                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.                                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A13.                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudKS.                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rw_cells_nil13S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_13S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
Definition al16S13 (x : Z) : Prop := x mod 16 = 0.
Definition al8S13 (x : Z) : Prop := x mod 8 = 0.

                                                                                            
Lemma hexdigits_aux_length13S : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length13S : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length13S 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux13S : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc ->
  Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw13S : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat.
    apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux13S. constructor.
Qed.
Lemma udigits_aux_length13S : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length13S : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length13S 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length13S : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length13S (- v)). pose proof (udecZ_length13S v). destruct (v <? 0); cbn [length]; lia. Qed.
                                                                            
Definition ZF_def_reset13S : list Z := str "def_reset rc=%d adler=%08lx"%string ++ [10] ++ [0].
Lemma zline_def_reset13S : forall rcx adler, -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_reset13S [PA_i rcx; PA_lu adler] (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof.
  intros. unfold ZF_def_reset13S. pp_zline.
  all: rewrite <- (concat_x8_pieces adler) by lia; unfold Printf_convs.x0w_pieces; cbv zeta; rewrite !List.concat_app; cbn [concat app];
       rewrite ?app_nil_r; reflexivity.
Qed.
Lemma reset_line13S_len : forall rcx adler,
  1 <= zlength (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ DslZlib.nl) <= 239.
Proof.
  intros. unfold zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length13S rcx) as L2. pose proof (hexw_length13S 8 adler) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_line13S_bytes : forall rcx adler,
  Forall (fun ch => 0 <= ch < 256) (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ DslZlib.nl).
Proof.
  intros. unfold DslZlib.nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw13S| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma arg_lu_of13S : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact R. Qed.
Lemma rc_okZ_eq13S : forall r, ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.
Lemma nthN_set_nthN_same13S : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma set_nth_twice13S : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twice13S : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twice13S. Qed.
Lemma sd_h_twice13S : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros [] h1 h2. reflexivity. Qed.
Lemma d_h_sd_h13S : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma s13_exit_depi : S13_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.
Lemma s13_entry_arm : S13_ENTRY = S_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

Section Arm13P.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
                                                                                                                          
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_DEF_HN_CLEAR : LibRepDef_r2.LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt librep hp.
                                                                                                                                
  Hypothesis LR_DBLK : LR_DBLK_S.LR_DBLK_lawS librep.
  Hypothesis Z13S : zstepS 13%N = ZArmsGen.op_def_reset_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK13S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 13%N.
  Hypothesis BKK13S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 13%N.
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis want_def_site_stmtOS : want_def_site_stmtOS.want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
                                                                                                                                   
  Hypothesis deflateReset_siteOS : deflateReset_siteOS.deflateReset_siteOS_body librep hp.
  Hypothesis minvc_reframe_hS : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.

  Theorem s13_core : ArmBudKS.arm_stmtSxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 13%N.
  Proof.
    unfold ArmBudKS.arm_stmtSxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZROOM XK DBLK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 13%N d) with (zstepS 13%N d).
    rewrite Z13S. unfold ZArmsGen.op_def_reset_r2.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_site_stmtOS.want_def_mPS.
    rewrite <- s13_entry_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (WD : (want_def_site_stmtOS.WD_DEPTH_S <=? 32768) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    assert (RD0 : (deflateReset_siteOS.DEFLATERESET_DEPTH_S <=? 32768) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD0.
    assert (ND : (S_VNOTE_DEPTH <=? 32768) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : al16S13 (ac_sp F - 336)) by (unfold al16S13; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8S13 (ac_sp F - 336)) by (unfold al8S13; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8S13 (ac_sp F - 336 + 112)) by (unfold al8S13; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
                                                                                        
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [112; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 112 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [CB 112 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w112 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 112 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 112) with 112 in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w112)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
                                                       
    apply PA_fr_lib.implM_prefix'.
    eapply (sp13_s0 _ (ac_sp F - 336) (Z_to_bv 64 w112) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold S_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsS m1 (ac_sp F - 336) [CB 112 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsS m1 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
                                                                      
    eapply implMD_bind.
    { eapply (want_def_site_stmtOS LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F (ac_sp F - 336) [] d st m1 c (ac_sp F - 336 + 112)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil13S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold want_def_site_stmtOS.ZD_TICKS_S; lia.
      - lia.
      - right. unfold S_DS_FRAME, S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      - assert (XK1 : ExitKitP.exit_kitP m1).
        { apply (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1); [| exact XK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (HI1 & _).
          cbn [outside]. split; [| exact I]. intros R. clear - HI1 R AL ALO ARS. lia. }
        exact (proj2 (proj2 XK1)).
      - gzt. clear - RM2. lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S13_RET_WD) by (unfold S13_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOS.hnWinOS F (ac_sp F - 336 + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| unfold S_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_13S, LSV in Ha; unfold S_DS_FRAME, S_DS_SAVES_OFF in Ha; unfold winVS in X; lia. }
    assert (PR02 : presS F (S_A15_lib.W15S F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold S_DS_FRAME. cbv beta in Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold S_DS_FRAME; lia]. }
                                          
    apply PA_fr_lib.implM_prefix'.
    eapply (sp13_s1 _ pv m2 FR2 fc2); [exact PVR| |].
    -                                                                       
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (S_A15_lib.locals_closeS m2 (ac_sp F - 336) l0 w' l2 LC02 N2 LC22) as (loc2 & LOC2).
      unfold arm_postS. rewrite s13_exit_depi.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LOC2|].
      split.
      { eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR02]. }
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -                                         
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. subst pv.
      apply evt_done. cbn beta iota zeta.
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn beta iota zeta.
                                                                              
      assert (DBLK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d2).
      { pose proof MC2 as (LA2 & LBL2 & _ & _ & _ & _ & _ & _ & _ & LR2 & _). exact (LR_DBLK _ _ _ _ _ LR2). }
                                              
      apply PA_fr_lib.implM_prefix'. eapply evt_cut.
      { eapply (deflateReset_siteOS F (ac_sp F - 336) [] d2 st2 m2 c2 slot z ds hnv).
        - exact AOK.
        - exact MC2.
        - apply rw_cells_nil13S; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - exact DI2.
        - exact DBLK2.
        - exact SLT.
        - exact NTH.
        - unfold S13_RET_RESET. vm_compute. reflexivity.
        - exact FRM2. }
      intros ms3 PO3. unfold deflateReset_siteOS.dreset_postOS in PO3. rewrite ER in PO3.
      destruct PO3 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3
                       & FC3 & PR23).
      rewrite (ret_pc_even S13_RET_RESET) by (unfold S13_RET_RESET; cbn; lia).
      set (d3 := LibRepDef_r2.def_slot_set d2 slot (zr_strm zr) ds' hnv) in *.
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
      lazymatch type of GZ3 with _ /\ _ => destruct GZ3 as [GZ3 ASTRm] | _ => idtac end.
      assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ (di_wf _ DI2)).
      assert (KEEP3 : forall A cs, rw_cells psegsS m2 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                        rw_cells psegsS m3 A cs).
      { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR23| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      assert (N3 : rw_cells psegsS m3 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP3; [exact N2| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC03 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP3; [exact LC02| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC23 : rw_cells psegsS m3 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP3; [exact LC22| lia| cbn; unfold S_V_OFF; lia]).
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP3; [exact SV2| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]).
      assert (PR03 : presS F (S_A15_lib.W15S F) m m3).
      { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply P_fr_lib.presS_mono; [| exact PR23]. intros a X. left. exact X. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
      { unfold d3, LibRepDef_r2.def_slot_set. rewrite d_h_sd_h13S. apply nthN_set_nthN_same13S. rewrite HL2. lia. }
      assert (MF03 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d d3).
      { eapply mf_trans; [exact MF2| unfold d3, LibRepDef_r2.def_slot_set; eapply S_A15_lib.hstore_mf0S; exact MF2| gzt; lia| lia]. }
                                          
      eapply (sp13_s2 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) (zr_rc zr) hnv m3 FR2 fc3);
        [lia| lia| lia| unfold S_V_OFF; lia| exact RCR| exact HNR| exact MEMI3| exact N3| |].
      +                                                      
        intros RNZ. apply evt_done.
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_]; [exfalso; unfold Z_OK in E; lia|].
        change (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) with d3.
                                                                                                           
        pose proof (LibRepCur_def_cnt_r2 F d3 st2 m3 c2 slot (zr_strm zr) ds' AOK MC3 SLT ltac:(rewrite NTH3; reflexivity))
          as (_ & _ & _ & ADL & _ & _ & ADR & _).
        assert (OB3 : d_out_bytes d3 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF03) as OBH; gzt; clear -OBH RM3; lia).
        apply PA_fr_lib.implM_prefix'.
        eapply (sp13_t _ (ac_sp F - 336) (ac_sp F + S_V_OFF) (nthN slot (pws c2) 0) (zr_rc zr) (Z_to_bv 64 (zs_adler (zr_strm zr))) m3 FR2 fc3);
          [lia| lia| lia| exact RCR| exact ADL|].
        apply evt_done.
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st2 m3 c2 ZF_def_reset13S _
                    [PA_i (zr_rc zr); PA_lu (zs_adler (zr_strm zr))] S13_FMT [] []).
          - exact AOK.
          - exact MC3.
          - apply rw_cells_nil13S; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil13S; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static app].
            split; [apply S_A15_lib.arg_i_ofS; exact RCR|]. split; [apply arg_lu_of13S; exact ADR| exact I].
          - try unfold DslZlib.nl. apply zline_def_reset13S; [exact RCR| exact ADR].
          - unfold ZF_def_reset13S; vm_compute; reflexivity.
          - apply reset_line13S_len.
          - apply reset_line13S_bytes.
          - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
          - exact OB3.
          - exact FRM3. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                         & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        set (l1 := s"def_reset rc=" ++ _ ++ _) in *.
        assert (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 1) d (PA_model.vnote_d true l1 d3)).
        { eapply mf_trans; [exact MF03| apply PA_model.vnote_d_mf; [subst l1; apply reset_line13S_len|
            pose proof (mf_pc _ _ _ MF03) as Q1; pose proof (mf_fe _ _ _ MF03) as Q2; clear - Q1 Q2; lia]| gzt; lia| lia]. }
        apply implMD_ret.
        rewrite (ret_pc_even S13_RET_NOTE) by (unfold S13_RET_NOTE; cbn; lia).
        eapply (sp13_x _ m6 FR6 fc6).
        assert (KEEP6 : forall A cs, rw_cells psegsS m3 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m6 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR6| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        destruct (S_A15_lib.locals_closeS m6 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc6 & LOC6).
        { apply KEEP6; [exact LC03| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact N3| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact LC23| lia| cbn; unfold S_V_OFF; lia]. }
        apply evt_done. unfold arm_postS. cbv beta iota. rewrite rc_okZ_eq13S, s13_exit_depi.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM6|]. split; [destruct (zr_rc zr =? 0); lia|].
        split; [eexists; exact MC6|].
        split; [apply KEEP6; [exact SV3| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]|].
        split; [exact LOC6|].
        split.
        { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR03]|].
          eapply P_fr_lib.presS_mono; [| exact PR6]. intros a X. left. exact X. }
        eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
      +                                                                       
        intros RZ. apply evt_done.
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [_|E]; [| exfalso; unfold Z_OK in E; lia].
        set (n4 := Z.land hnv (Z.lnot DEF_USED)).
        set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
        assert (N4R : 0 <= n4 < 2^64).
        { unfold n4. change (Z.lnot DEF_USED) with (-257).
          assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
          { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
            rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
          rewrite E. apply Z.mod_pos_bound. lia. }
        pose proof (S_A15_lib.u8_pre_ofS hp F d3 st2 m3 c2 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC2 & _ & _ & _).
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e4 -> nthN j (pws c2) 0 <> nthN slot (pws c2) 0).
        { intros j Hj Kj. eapply (LR_WORDS_APART m3 d3 (pws c2) LA3 LBL3 j slot LR3); [lia| exact SLT| lia| | |].
          - assert (INj : In (nthN j (d_h d3) h_empty) (d_h d3)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF3). lia. }
            pose proof (proj1 (LR_KINDS m3 d3 (pws c2) LA3 LBL3 LR3) _ INj) as ((KDj & _) & _).
            destruct (KDj Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
          - rewrite NTH3. discriminate.
          - intros (_ & f & Ef). rewrite NTH3 in Ef. cbn in Ef. discriminate Ef. }
        destruct (H_hsetS.hsetS_rel hp (ac_pay F) (ac_cfg F) d3 c2 slot e4 (nthN slot (pws c2) 0) n4 REL3 WF3 WFC2 SLT eq_refl
                    ltac:(rewrite NTH3; reflexivity) FIRST eq_refl ltac:(apply LR_HP_SOME; lia) ltac:(lia) N4R
                    ltac:(unfold e4; cbn; unfold K_DEF; lia)) as (EHS & REL4 & WFC4 & PWS4).
        change (h_kind e4) with 3 in EHS, REL4, WFC4, PWS4.
        set (c4 := H_hsetS.hset_cS c2 slot 3 (nthN slot (pws c2) 0) n4) in *.
                                                                                                                
        assert (PWS4' : pws c4 = pws c2) by exact PWS4. clear PWS4. rename PWS4' into PWS4.
                                                       
        destruct (proj1 (VAT_hsplit psegsS m3 (ac_sp F + S_V_OFF) c2 (wf_h_len c2 WFC2)) V3) as (VLO & VH & VHI).
        change (Z.land hnv (-257)) with n4.
        replace (ac_sp F + S_V_OFF + 208) with (ac_sp F + S_V_OFF + 208 + 24 * Z.of_nat 0) by lia.
        change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
        apply PA_fr_lib.implM_prefix'.
        eapply (sp13_hset_loop 16 0 _ (ac_sp F + S_V_OFF) c2 (nthN slot (pws c2) 0) n4 m3 FR2 fc3);
          [reflexivity| lia| exact WFC2| reflexivity| exact VLO| exact VH| exact VHI| exact MEMI3| lia| exact N4R| lia| unfold VSIZE; lia|].
        intros y10 y13 y15 m4 MU4 WM4 MEMI4 V4.
        rewrite EHS in V4.
        assert (ED4 : sd_h d3 (set_nthN slot (d_h d3) e4) = sd_h d2 (set_nthN slot (d_h d2) e4)).
        { unfold d3, LibRepDef_r2.def_slot_set. rewrite sd_h_twice13S, d_h_sd_h13S, set_nthN_twice13S. reflexivity. }
        rewrite ED4 in REL4.
        set (d4 := sd_h d2 (set_nthN slot (d_h d2) e4)) in *.
        assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
        { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. lia. }
        assert (LR4 : librep m3 d4 (pws c4) LA3 LBL3).
        { rewrite PWS4. rewrite <- ED4.
          exact (LR_DEF_HN_CLEAR m3 d3 (pws c2) LA3 LBL3 slot (zr_strm zr) ds' hnv LR3 SLT NTH3 HNR STS). }
        assert (DI4 : dinv d4) by (unfold d4, e4; apply S_A15_lib.hstore_dinvS; [exact DI2| reflexivity| unfold K_DEF; lia| exact N4R]).
        assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F))
          by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; lia| exact I]]).
                                                                                                                      
        assert (GZ4 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d4) g).
        { unfold d4. rewrite d_h_sd_h13S. intros i g Hi Hg.
          change (d_steps (sd_h d2 (set_nthN slot (d_h d2) e4))) with (d_steps d3).
          eapply (S_A15_lib.gz_bound_refileS d2 slot _ e4 (d_steps d3) GzBoundS.gz_runU);
            [rewrite HL2; lia| unfold e4; cbn; intros g' X; discriminate X| | exact Hi| exact Hg].
          intros i' g' Hi' Hg'. apply (GZ3 i' g' Hi'). unfold d3, LibRepDef_r2.def_slot_set. rewrite d_h_sd_h13S. exact Hg'. }
        assert (MC4 : MemInvSc librep hp F d4 st2 m4 c4).
        { eapply (minvc_reframe_hS LR_FRAME LR_VM F d3 d4 st2 m3 m4 [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] c2 c4 LA3 LBL3);
            try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact CBK3| exact LR4| exact AEF3| exact SO3
                      | exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact SYS3| exact SB3
                      | exact AUX3| exact GZ4| (split; [exact GZ4| exact ASTRm])| exact AOK| exact MU4| exact WM4| exact MEMI4| exact ST4| exact V4| exact REL4
                      | exact (di_wf _ DI4)| reflexivity].
          all: try (repeat constructor; cbn; unfold S_V_OFF; lia). }
        assert (PR34 : presS F (winVS F) m3 m4).
        { eapply (PA_hnO.presS_storeO F st2 (LA3 ++ LBL3) m3 m4 (winVS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
            [exact HP3| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| exact MU4| exact WM4| intros a Ha; unfold winVS; lia]. }
        assert (KEEP4 : forall A cs, rw_cells psegsS m3 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m4 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR34| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        assert (N4 : rw_cells psegsS m4 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP4; [exact N3| lia| cbn; unfold S_V_OFF; lia]).
        assert (LC04 : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP4; [exact LC03| lia| cbn; unfold S_V_OFF; lia]).
        assert (LC24 : rw_cells psegsS m4 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP4; [exact LC23| lia| cbn; unfold S_V_OFF; lia]).
        assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
          by (apply KEEP4; [exact SV3| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]).
        assert (PR04 : presS F (S_A15_lib.W15S F) m m4).
        { eapply PA_fr_lib.presS_trans; [exact PR03|]. eapply P_fr_lib.presS_mono; [| exact PR34]. intros a X. left. exact X. }
        assert (MF04 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d d4).
        { eapply mf_trans; [exact MF2| unfold d4; eapply S_A15_lib.hstore_mf0S; exact MF2| gzt; lia| lia]. }
        assert (NTH4 : nthN slot (d_h d4) h_empty = e4).
        { unfold d4. rewrite d_h_sd_h13S. apply nthN_set_nthN_same13S. rewrite HL2. lia. }
        rewrite RZ in *.
                                                
        pose proof (LibRepCur_def_cnt_r2 F d4 st2 m4 c4 slot (zr_strm zr) ds' AOK MC4 SLT ltac:(rewrite NTH4; reflexivity))
          as (_ & _ & _ & ADL & _ & _ & ADR & _).
        rewrite PWS4 in ADL.
        assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF04) as OBH; gzt; clear -OBH RM3; lia).
        eapply (sp13_t _ (ac_sp F - 336) (ac_sp F + S_V_OFF) (nthN slot (pws c2) 0) 0 (Z_to_bv 64 (zs_adler (zr_strm zr))) m4 FR2 fc3);
          [lia| lia| lia| lia| exact ADL|].
        apply evt_done.
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 st2 m4 c4 ZF_def_reset13S _
                    [PA_i 0; PA_lu (zs_adler (zr_strm zr))] S13_FMT [] []).
          - exact AOK.
          - exact MC4.
          - apply rw_cells_nil13S; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil13S; lia.
          - vm_compute; reflexivity.
          - cbn [Pf_iface.args_static app].
            split; [apply S_A15_lib.arg_i_ofS; lia|]. split; [apply arg_lu_of13S; exact ADR| exact I].
          - try unfold DslZlib.nl. apply zline_def_reset13S; [lia| exact ADR].
          - unfold ZF_def_reset13S; vm_compute; reflexivity.
          - apply reset_line13S_len.
          - apply reset_line13S_bytes.
          - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
          - exact OB4.
          - exact FRM3. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                         & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        set (l1 := s"def_reset rc=" ++ _ ++ _) in *.
        assert (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 1) d (PA_model.vnote_d true l1 d4)).
        { eapply mf_trans; [exact MF04| apply PA_model.vnote_d_mf; [subst l1; apply reset_line13S_len|
            pose proof (mf_pc _ _ _ MF04) as Q1; pose proof (mf_fe _ _ _ MF04) as Q2; clear - Q1 Q2; lia]| gzt; lia| lia]. }
        apply implMD_ret.
        rewrite (ret_pc_even S13_RET_NOTE) by (unfold S13_RET_NOTE; cbn; lia).
        eapply (sp13_x _ m6 FR6 fc6).
        assert (KEEP6 : forall A cs, rw_cells psegsS m4 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m6 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR6| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        destruct (S_A15_lib.locals_closeS m6 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc6 & LOC6).
        { apply KEEP6; [exact LC04| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact N4| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact LC24| lia| cbn; unfold S_V_OFF; lia]. }
        apply evt_done. unfold arm_postS. cbv beta iota. rewrite rc_okZ_eq13S, s13_exit_depi.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM6|]. split; [cbn; lia|].
        split; [eexists; exact MC6|].
        split; [apply KEEP6; [exact SV4| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_13S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]|].
        split; [exact LOC6|].
        split.
        { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR04]|].
          eapply P_fr_lib.presS_mono; [| exact PR6]. intros a X. left. exact X. }
        eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

  Theorem S_A13_proof : S_A13.S_A13_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A13.S_A13_stmt.
    exact (ArmBudKS.arm_stmtSxB_ofK0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 13%N
             s13_core BK13S BKK13S).
  Qed.
End Arm13P.
