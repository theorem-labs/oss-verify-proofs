(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A7_zlines.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A07_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A07.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_def_site_stmtOS deflateGetDictionary_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS keep_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma cs_mapC8_7 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma dgd_refused_nil7 : forall ds rcv dd, deflateGetDictionary_m ds = (rcv, dd) -> rcv <> Z_OK -> dd = [].
Proof.
  intros ds rcv dd E NE. unfold deflateGetDictionary_m in E. destruct (Deflate.deflateStateCheck ds); inversion E; subst; [reflexivity|].
  exfalso. apply NE. reflexivity.
Qed.

 
Definition dgetdict_line7 (rcv n : Z) : list Z := s"def_getdict rc=" ++ sdecZ rcv ++ s" n=" ++ udecZ n ++ nl.
Lemma dgetdict_line7_len : forall r n, 1 <= zlength (dgetdict_line7 r n) <= 239.
Proof.
  intros r n. unfold dgetdict_line7, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dgetdict_line7_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (dgetdict_line7 r n).
Proof.
  intros r n. unfold dgetdict_line7, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_7 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li7 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_7].
Ltac lu7 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_7;
                      apply Z.mod_small; clear - H; lia].

Lemma implMD_bind_assoc7 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C)
    (d : dstate bptr DslZlibS.zt DslZlibS.zobj) st Q ms,
  implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.
 
Lemma rw_cells_C8_eq7 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma rw_cells_nil7 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma rw_cells_presS_keep7 : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsS m A cs -> presS F Wn m m' -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.



Lemma exit_kitS_pres7 : forall (F : actxS) (W : Z -> Prop) (m m' : word -> option byte),
  presS F W m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
Proof.
  intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
  intros a Ha HC. apply (PR a Ha).
  pose proof (ExitKitP.exit_kit_cells_imgP a HC) as (R & N1 & N2 & N3 & N4).
  right; right. split; [unfold GLOBALS_TOP in *; lia|]. unfold plib_wS. tauto.
Qed.

Section Arm7S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_SER_NOWIN13 : LR_SER_NOWIN13_lawS librep.    
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis Z7S : zstepS 7%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_getdict_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK7S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 7%N.
  Hypothesis BKK7S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 7%N.
   
  Hypothesis WD : want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis DGD : deflateGetDictionary_siteOS_stmt librep hp.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.
  Hypothesis KEEP : keep_siteOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

   
  Lemma S_A07_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 7%N ->
    S_A07.S_A07_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    intros CORE. unfold S_A07.S_A07_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 7%N
             CORE BK7S BKK7S).
  Qed.

   
  Lemma zjunk4_range7 : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
  Proof.
    intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
    rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia.
  Qed.
  Lemma junk4_le4_7 : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
  Proof.
    intros bs L. unfold le4. pose proof (zjunk4_range7 bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^64). rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
  Qed.
  Lemma rw_cells_cb4_c4_7 : forall m A pre (j : list byte) post,
    rw_cells psegsS m A (pre ++ CB 4 j :: post) -> rw_cells psegsS m A (pre ++ C4 (Z_to_bv 64 (zjunk j)) :: post).
  Proof.
    intros m A pre j post H.
    assert (L : length j = 4%nat).
    { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [WJ _]]. exact WJ. }
    eapply rw_cells_recast; [exact H| | |].
    - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
      apply cells_wf_app. split; [exact W1|]. cbn. tauto.
    - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite junk4_le4_7 by exact L. reflexivity.
    - rewrite !cells_size_app. cbn [cells_size csize]. lia.
  Qed.

   
  Lemma presS_store7 : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
    munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
    presS F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.

   
  Lemma presS_mono7 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
  Proof.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

   
  Theorem getdict7_S_A : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 7%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    set (frame := CB 232 loc :: map C8 sv).
    assert (FRM : rw_cells psegsS m SPD frame).
    { subst frame. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = S_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_7, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 7%N d) with (zstepS 7%N d).
    rewrite Z7S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_getdict_r2.
    rewrite <- S_DG_ENTRY_arm. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ds_s0 _ m FR fc).
    apply evt_done.
    eapply implMD_bind.
    { assert (WDD : WD_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (WD LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F SPD frame d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1
                 | (left; reflexivity)
                 | (rewrite FRS; unfold S_DS_FRAME in *; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_S in *; lia)
                 | (unfold ZD_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact (proj2 (proj2 XK))    
                 | (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (idtac "UNSOLVED-WD"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S_DG_RET_WD) by (unfold S_DG_RET_WD; cbn; lia).
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
     
    subst frame.
    pose proof (rw_cells_split_CB psegsS m2 SPD [] 232 loc (map C8 sv) [112; 4; 116]%nat FRM2 ltac:(reflexivity)) as FS2.
    cbn [mk_CB_cells app] in FS2.
    lazymatch type of FS2 with rw_cells _ _ _ (CB 112 ?b1 :: CB 4 ?b2 :: CB 116 ?b3 :: _) =>
      set (lo1 := b1) in FS2; set (jd := b2) in FS2; set (hi1 := b3) in FS2 end.
    pose proof (rw_cells_cb4_c4_7 m2 SPD [CB 112 lo1] jd (CB 116 hi1 :: map C8 sv) FS2) as FS2'. cbn [app] in FS2'. clear FS2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FS2') as [FLO FR1]. cbn [cells_size csize Nat.add] in FR1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR1) as [FDL FHI]. cbn [cells_size csize Nat.add] in FHI.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FHI) as [FHB FSV]. cbn [cells_size csize Nat.add] in FSV.
    clear FS2' FR1 FHI.
    replace (SPD + Z.of_nat 112) with (SPD + 112) in FDL by lia.
    replace (SPD + Z.of_nat 112 + Z.of_nat 4) with (SPD + 116) in FHB by lia.
    replace (SPD + Z.of_nat 112 + Z.of_nat 4 + Z.of_nat 116) with (SPD + S_DS_SAVES_OFF) in FSV by (unfold S_DS_SAVES_OFF; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    lazymatch type of ELA with _ = _ ++ [_; (p3, A3, ?t3); _; _] => set (T3S := t3) in ELA end.
    assert (IN3L : In (p3, A3, T3S) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (@ATOP_hi rc) as AH.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ds_s1 _ SPD pv (A3 + 16) (Z_to_bv 64 (zjunk jd)) m2 FR2 fc2).
    { unfold ARM_STACK_S in *. lia. }
    { unfold S_DS_FRAME, S_TR_FRAME in *. lia. }
    { exact PVR. }
    { clear - Y1 Y4 AH. lia. }
    { exact MEMI2. }
    { exact FDL. }
    { exact SD24. }
    -  
      intros m3 PV0 DL3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      set (W3 := [(SPD + 112, SPD + 116)]) in MU3.
      assert (WB3 : PA_fr_lib.wbelow W3 (ac_lo F) (ac_sp F + S_V_OFF + 648)).
      { subst W3. repeat constructor; cbn; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
      assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m2 (ac_lo F) (SPD + 112) (ac_sp F) ST2 ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SL SR].
        destruct (stk_split psegsS m2 (SPD + 112) (SPD + 116) (ac_sp F) SR ltac:(unfold S_DS_FRAME in *; lia)) as [_ SR2].
        assert (S1 : stk psegsS m3 (ac_lo F) (SPD + 112)).
        { eapply stk_transport_disjoint; [exact SL| exact MU3| exact WM3|]. subst W3. cbn. lia. }
        assert (S2 : stk psegsS m3 (SPD + 112) (SPD + 116)).
        { pose proof (stk_of_rw_cells psegsS m3 _ _ DL3) as X.
          assert (E4 : SPD + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 0)]) = SPD + 116) by (cbn; lia).
          rewrite E4 in X. exact X. }
        assert (S3 : stk psegsS m3 (SPD + 116) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact SR2| exact MU3| exact WM3|]. subst W3. cbn. lia. }
        eapply (stk_merge psegsS m3 _ (SPD + 112)); [exact S1| |unfold S_DS_FRAME, ARM_STACK_S in *; lia].
        eapply (stk_merge psegsS m3 _ (SPD + 116)); [exact S2| exact S3| unfold S_DS_FRAME, ARM_STACK_S in *; lia]. }
      assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3|].
        rewrite vcells_size. subst W3. unfold S_V_OFF, S_DS_FRAME in *. cbn. lia. }
      assert (MC3 : MemInvSc librep hp F d2 st2 m3 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st2 m2 m3 W3 c2 c2);
          first [ exact AOK | exact MC2 | exact MU3 | exact WM3 | exact WB3 | exact MI3 | exact ST3 | exact V3 | exact REL2 | exact WF2
                | reflexivity | apply Z.le_refl ]. }
       
      assert (LO3 : rw_cells psegsS m3 SPD [CB 112 lo1]).
      { eapply rw_cells_transport; [exact FLO| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (HB3 : rw_cells psegsS m3 (SPD + 116) [CB 116 hi1]).
      { eapply rw_cells_transport; [exact FHB| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (SV3 : rw_cells psegsS m3 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact FSV| exact MU3| exact WM3|]. subst W3. cbn. unfold S_DS_SAVES_OFF. lia. }
      assert (LB3 : rw_cells psegsS m3 SPD ([] ++ [CB 112 lo1; C4 (Z_to_bv 64 0); CB 116 hi1] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO3|]. cbn [cells_size csize].
        change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DL3|]. cbn [cells_size csize].
        change (Z.of_nat 4) with 4. replace (SPD + 112 + 4) with (SPD + 116) by lia. exact HB3. }
      pose proof (rw_cells_merge psegsS m3 _ [] _ [] LB3) as LB3'. cbn [app cells_size csize Nat.add] in LB3'.
       
      assert (PR3 : presS F (winArmS F) m m3).
      { eapply PA_fr_lib.presS_trans.
        - eapply presS_mono7; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity].
        - eapply (presS_store7 F st2 (LA2 ++ LBL2) m2 m3 (winArmS F) (SPD + 112) (SPD + 116)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
          intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
      unfold arm_postS. cbv beta iota.
      exists (Z_to_bv 64 S_DG_RET_WD), u0, u1, u2, (Z_to_bv 64 (ac_sp F + S_V_OFF)), (Z_to_bv 64 pv), q1, q2, q3, q4, q5, q6, q7,
        s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, u3, u4, u5, u6, FR2, fc2, m3.
      eexists.
      split; [unfold wz; reflexivity|].
      split; [exact FC2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC3|].
      split; [exact SV3|].
      split; [exact LB3'|].
      split; [exact PR3|].
      exact AF2.
    -  
      intros m3 PNZ DL3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
       
      assert (HPS : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
      assert (W13 : dslp_win13 ds = false) by exact (LR_SER_NOWIN13 m2 d2 (pws c2) LA2 LBL2 slot z ds LR2 HPS).
       
      set (W3 := [(SPD + 112, SPD + 116)]) in MU3.
      assert (WB3 : PA_fr_lib.wbelow W3 (ac_lo F) (ac_sp F + S_V_OFF + 648)).
      { subst W3. repeat constructor; cbn; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
      assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m2 (ac_lo F) (SPD + 112) (ac_sp F) ST2 ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SL SR].
        destruct (stk_split psegsS m2 (SPD + 112) (SPD + 116) (ac_sp F) SR ltac:(unfold S_DS_FRAME in *; lia)) as [_ SR2].
        assert (S1 : stk psegsS m3 (ac_lo F) (SPD + 112)).
        { eapply stk_transport_disjoint; [exact SL| exact MU3| exact WM3|]. subst W3. cbn. lia. }
        assert (S2 : stk psegsS m3 (SPD + 112) (SPD + 116)).
        { pose proof (stk_of_rw_cells psegsS m3 _ _ DL3) as X.
          assert (E4 : SPD + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 0)]) = SPD + 116) by (cbn; lia).
          rewrite E4 in X. exact X. }
        assert (S3 : stk psegsS m3 (SPD + 116) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact SR2| exact MU3| exact WM3|]. subst W3. cbn. lia. }
        eapply (stk_merge psegsS m3 _ (SPD + 112)); [exact S1| |unfold S_DS_FRAME, ARM_STACK_S in *; lia].
        eapply (stk_merge psegsS m3 _ (SPD + 116)); [exact S2| exact S3| unfold S_DS_FRAME, ARM_STACK_S in *; lia]. }
      assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3|].
        rewrite vcells_size. subst W3. unfold S_V_OFF, S_DS_FRAME in *. cbn. lia. }
      assert (MC3 : MemInvSc librep hp F d2 st2 m3 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st2 m2 m3 W3 c2 c2);
          first [ exact AOK | exact MC2 | exact MU3 | exact WM3 | exact WB3 | exact MI3 | exact ST3 | exact V3 | exact REL2 | exact WF2
                | reflexivity | apply Z.le_refl ]. }
      assert (LO3 : rw_cells psegsS m3 SPD [CB 112 lo1]).
      { eapply rw_cells_transport; [exact FLO| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (HB3 : rw_cells psegsS m3 (SPD + 116) [CB 116 hi1]).
      { eapply rw_cells_transport; [exact FHB| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (SV3 : rw_cells psegsS m3 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact FSV| exact MU3| exact WM3|]. subst W3. cbn. unfold S_DS_SAVES_OFF. lia. }
      assert (SD24m3 : rw_cells psegsS m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. subst W3. cbn. unfold PDSL_STATICS.
        unfold ARM_STACK_S, S_DS_FRAME in *. lia. }
      assert (PR23 : presS F (winArmS F) m2 m3).
      { eapply (presS_store7 F st2 (LA2 ++ LBL2) m2 m3 (winArmS F) (SPD + 112) (SPD + 116)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      rewrite <- PWSL.
      eapply evt_cut.
      { eapply (DGD F d2 st2 m3 c2 slot z ds hnv (A3 + 16) SPD (SPD + 112) [CB 112 lo1] (Z_to_bv 64 0)).
        all: first [ exact AOK | exact MC3 | exact SLT | exact NTH | exact W13 | exact SD24m3 | exact LO3 | exact DL3 | exact FC2
                   | (clear - Y1 Y4 AH; lia)
                   | (cbn [cells_size csize]; unfold S_DS_FRAME in *; lia)
                   | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold DGD_DEPTH_S, ARM_STACK_S in *; lia)
                   | (unfold S_DS_SAVES_OFF; lia)
                   | (unfold S_DG_RET_DGD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                   | (idtac "UNSOLVED-DGD"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ms5 PO5. unfold dgd_postOS in PO5. rewrite EGD in PO5.
      destruct PO5 as (w0 & w1 & w2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & w3 & w4 & w5 & w6 & fc5 & m5 & -> & FC5 & RCR & MC5 & DLC5
                       & DLR & DDB & SD24m5 & DICTB5 & LO5 & PR35).
      apply evt_done.
      rewrite (ret_pc_even S_DG_RET_DGD) by (unfold S_DG_RET_DGD; cbn; lia).
       
      assert (DLRZ : 0 <= zlength dd <= 32768) by (pose proof (zlength_nonneg' dd); lia).
      assert (DLC5' : rw_cells psegsS m5 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
      { destruct (Z.eqb_spec rcv Z_OK) as [_|NE]; [exact DLC5|]. rewrite (dgd_refused_nil7 _ _ _ EGD NE). exact DLC5. }
      clear DLC5.
      assert (HB5 : rw_cells psegsS m5 (SPD + 116) [CB 116 hi1]).
      { eapply (rw_cells_presS_keep7 F _ m3 m5); [exact HB3| exact PR35| lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
        intros a Ha X. cbn in Ha. lia. }
      assert (SV5 : rw_cells psegsS m5 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presS_keep7 F _ m3 m5); [exact SV3| exact PR35| unfold S_DS_SAVES_OFF; lia|
          rewrite cs_mapC8_7, LSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
        intros a Ha X. rewrite cs_mapC8_7, LSV in Ha. unfold S_DS_SAVES_OFF in Ha. lia. }
      set (frame5 := CB 112 lo1 :: C4 (Z_to_bv 64 (zlength dd)) :: CB 116 hi1 :: map C8 sv).
      assert (FR5 : rw_cells psegsS m5 SPD frame5).
      { subst frame5. change (CB 112 lo1 :: C4 (Z_to_bv 64 (zlength dd)) :: CB 116 hi1 :: map C8 sv)
          with ([CB 112 lo1] ++ [C4 (Z_to_bv 64 (zlength dd))] ++ [CB 116 hi1] ++ map C8 sv).
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO5|]. cbn [cells_size csize]. change (Z.of_nat 112) with 112.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DLC5'|]. cbn [cells_size csize]. change (Z.of_nat 4) with 4.
        replace (SPD + 112 + 4) with (SPD + 116) by lia.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HB5|]. cbn [cells_size csize]. change (Z.of_nat 116) with 116.
        replace (SPD + 116 + 116) with (SPD + S_DS_SAVES_OFF) by (unfold S_DS_SAVES_OFF; lia). exact SV5. }
      assert (FRS5 : Z.of_nat (cells_size frame5) = S_DS_FRAME).
      { subst frame5. cbn [cells_size csize]. rewrite cs_mapC8_7, LSV. reflexivity. }
      pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & C6B5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5
                         & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZ5).
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
      assert (OB2 : d_out_bytes d2 + 239 * 2 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF2). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold GzCloseM.GZCLOSE_TICKS_S in *. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ds_s2 _ SPD rcv (zlength dd) m5 FR2 fc5); [unfold ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_TR_FRAME in *; lia
        | exact RCR| lia| exact MEMI5| exact DLC5'|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d2 st2 m5 c2 ZF_def_getdict_rc (dgetdict_line7 rcv (zlength dd))
                  [PA_i rcv; PA_u (zlength dd)] AddrPS.a_dsl_step_21 [] frame5);
           
          [ exact AOK
          | exact MC5
          | exact FR5
          | rewrite FRS5; unfold S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [li7 RCR|]; split; [lu7 DLRZ| exact I]
          | unfold dgetdict_line7, nl; apply A7_zlines.zline_def_getdict; [exact RCR| lia]
          | vm_compute; reflexivity
          | apply dgetdict_line7_len
          | apply dgetdict_line7_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF; lia
          | lia
          | exact FC5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6 & MC6
                       & FRM6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
       
      set (l1 := dgetdict_line7 rcv (zlength dd)) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dgetdict_line7_len).
      assert (DI6 : dinv (PA_model.vnote_d true l1 d2)) by (apply PA_model.vnote_d_dinv; [lia| lia| exact DI2]).
      assert (MF26 : mf 1 d2 (PA_model.vnote_d true l1 d2)) by (apply PA_model.vnote_d_mf; [lia| exact PC2]).
      set (d6 := PA_model.vnote_d true l1 d2) in *.
      rewrite (ret_pc_even S_DG_RET_NOTE) by (unfold S_DG_RET_NOTE; cbn; lia).
       
      assert (FRM6s : rw_cells psegsS m6 SPD ([CB 112 lo1] ++ [C4 (Z_to_bv 64 (zlength dd))] ++ [CB 116 hi1] ++ map C8 sv))
        by exact FRM6.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FRM6s) as [LO6 R6]. cbn [cells_size csize Nat.add] in R6.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R6) as [DL6 R6']. cbn [cells_size csize Nat.add] in R6'.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R6') as [HB6 SV6]. cbn [cells_size csize Nat.add] in SV6.
      clear FRM6s R6 R6'.
      replace (SPD + Z.of_nat 112) with (SPD + 112) in DL6 by lia.
      replace (SPD + Z.of_nat 112 + Z.of_nat 4) with (SPD + 116) in HB6 by lia.
      replace (SPD + Z.of_nat 112 + Z.of_nat 4 + Z.of_nat 116) with (SPD + S_DS_SAVES_OFF) in SV6 by (unfold S_DS_SAVES_OFF; lia).
      assert (SD24m6 : rw_cells psegsS m6 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24m5| exact MU6| exact WM6|]. unfold noteW_GS, PDSL_STATICS. cbn.
        unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. lia. }
      assert (T3V : T3S = 32784) by reflexivity.
      assert (DICTB6 : bytes_at psegsS m6 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DICTB5| exact MU6|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
        cbn [disjoint_from fst snd]. unfold zlength in DLRZ. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. lia. }
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & C6B6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                         & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZ6).
       
      assert (PR06 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [| eapply presS_mono7; [| exact PR56]; intros a X; left; exact X].
        eapply PA_fr_lib.presS_trans; [| eapply presS_mono7; [| exact PR35]; intros a X; cbv beta in X; right;
          unfold winDS, S_DS_SAVES_OFF; subst SPD; lia].
        eapply PA_fr_lib.presS_trans; [| exact PR23].
        eapply presS_mono7; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 1) d d6) by (eapply mf_trans; [exact MF2| exact MF26| vm_compute; discriminate| lia]).
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ds_s3 _ SPD rcv (zlength dd) (A3 + 16) m6 FR6 fc6);
        [unfold ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_TR_FRAME in *; lia| exact RCR| lia| clear - Y1 Y4 AH; lia| exact MEMI6
        | exact DL6| exact SD24m6| |].
      +  
        intros NRZ.
        assert (RNZ : rcv <> 0) by (intros ->; apply NRZ; split; [reflexivity| lia]).
        destruct ((rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
        apply evt_done. apply PSpMD.implMD_ret_bind. apply implMD_ret.
        eapply (ds_s5 _ rcv m6 FR6 fc6); [exact RCR|].
        replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ; reflexivity).
        apply evt_done.
        assert (LB6 : rw_cells psegsS m6 SPD ([] ++ [CB 112 lo1; C4 (Z_to_bv 64 (zlength dd)); CB 116 hi1] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO6|]. cbn [cells_size csize].
          change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DL6|]. cbn [cells_size csize].
          change (Z.of_nat 4) with 4. replace (SPD + 112 + 4) with (SPD + 116) by lia. exact HB6. }
        pose proof (rw_cells_merge psegsS m6 _ [] _ [] LB6) as LB6'. cbn [app cells_size csize Nat.add] in LB6'.
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| vm_compute; discriminate]).
        unfold arm_postS. cbv beta iota.
        do 30 eexists. eexists.
        split; [reflexivity|].
        split; [exact FC6|].
        split; [unfold ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|].
        split; [exact LB6'|].
        split; [exact PR06|].
        exact AF6.
      +  
        intros R0 DLE. subst rcv.
        destruct ((0 =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_DICT in CND.
            clear - CND DLE. lia. }
        apply evt_done.
        assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF26); pose proof (mf_fe _ _ _ MF26); lia).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF2) as O2. pose proof (mf_out_bytes _ _ _ MF26) as O6. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
          unfold GzCloseM.GZCLOSE_TICKS_S in O2. clear - O2 O6 RM3. lia. }
        assert (NV : forall a, ac_sp F - S_DS_FRAME <= a < ac_sp F -> ~ winVS F a).
        { intros a Ha X. unfold winVS, S_V_OFF in X. lia. }
        assert (SPB : 0 <= SPD <= 2^64) by (unfold SPD, ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; lia).
        apply implMD_bind_assoc7.
        eapply implMD_bind.
        {  
          eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d6 st6 m6 _ (s"  dict") dd S_STR_DICT (A3 + 16) 0 []);
            [ exact AOK | exact MC6
            | apply rw_cells_nil7; exact SPB
            | cbn [cells_size]; unfold S_DS_FRAME in *; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; apply Z.le_refl
            | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
            | vm_compute; reflexivity
            | cbn; lia
            | lia
            | exact DDB
            | exact DICTB6
            | clear - Y1; lia
            | rewrite T3V in Y4; unfold zlength in *; clear - Y1 Y4 AH DLRZ; lia
            | exact OB6
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (n0 & n1 & n2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & n3 & n4 & n5 & n6 & FR7 & fc7 & m7 & -> & FC7 & Ed7 & MC7
                         & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7.
        rewrite (ret_pc_even S_DG_RET_REPORT) by (unfold S_DG_RET_REPORT; cbn; lia).
        set (l2 := firstn 239 (report_line (s"  dict") 0 dd)) in *.
        assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
        assert (MF7 : mf 1 d6 (PA_model.vnote_d true l2 d6)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC6]).
        assert (DI7 : dinv (PA_model.vnote_d true l2 d6)) by (apply PA_model.vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
        set (d7 := PA_model.vnote_d true l2 d6) in *.
        assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF7); pose proof (mf_fe _ _ _ MF7); lia).
         
        assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_7, LSV; reflexivity).
        assert (DL7 : rw_cells psegsS m7 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m6 m7); [exact DL6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LO7 : rw_cells psegsS m7 SPD [CB 112 lo1]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m6 m7); [exact LO6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (HB7 : rw_cells psegsS m7 (SPD + 116) [CB 116 hi1]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m6 m7); [exact HB6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (SV7 : rw_cells psegsS m7 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presS_keep7 F (winVS F) m6 m7); [exact SV6| exact PR7| unfold S_DS_SAVES_OFF; subst SPD; lia
            | rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (SD7 : rw_cells psegsS m7 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
        { eapply rw_cells_transport; [exact SD24m6| exact MU7| exact WM7|].
          unfold noteW_GS, PDSL_STATICS. cbn. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. lia. }
        assert (DICTB7 : bytes_at psegsS m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB6| exact MU7|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
          cbn [disjoint_from fst snd]. unfold zlength in DLRZ. rewrite T3V in Y4. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & _ & _ & _).
         
        apply PA_fr_lib.implM_prefix'.
        eapply (ds_s4 _ SPD (zlength dd) (A3 + 16) m7 FR7 fc7);
          [unfold ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_TR_FRAME in *; lia| lia| clear - Y1 Y4 AH; lia| exact MEMI7| exact DL7| exact SD7|].
        apply evt_done.
         
        destruct (proj1 (MemInvSc_NL librep hp F d7 st7 m7 _) MC7) as (LA7 & LBL7 & NL7 & LR7).
        pose proof NL7 as (_ & _ & _ & _ & SCR7 & HP7 & _).
        pose proof SCR7 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA7 & SCC7 & _ & _ & _).
        pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) SCC7) as [_ SCC34']. cbn [cells_size csize Nat.add] in SCC34'.
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC34') as [SD24' _]. cbn [cells_size csize Nat.add] in SD24'.
        replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24' by lia.
        lazymatch type of ELA7 with _ = _ ++ [_; (pp3, A3', ?t3); _; _] => set (T3S' := t3) in ELA7 end.
        assert (IN3L7 : In (pp3, A3', T3S') (ac_lb F ++ LA7 ++ LBL7)).
        { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; cbn; tauto. }
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN3L7) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
        assert (EA3 : A3' = A3).
        { pose proof (rw_cells_C8_eq7 _ _ _ _ SD7 SD24') as E. apply (f_equal bv_unsigned) in E.
          rewrite !unsigned_lit in E by (clear - X1 X4 Y1 Y4 AH; lia). clear - E; lia. }
        subst A3'.
         
        assert (PR07 : presS F (winArmS F) m m7).
        { eapply PA_fr_lib.presS_trans; [exact PR06|]. eapply presS_mono7; [| exact PR7]. intros a Ha. left. exact Ha. }
        pose proof (exit_kitS_pres7 F _ m m7 PR07 XK) as XK7.
        assert (MF07k : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 1 + 1) d d7)
          by (eapply mf_trans; [exact MF06| exact MF7| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]).
        assert (TR7 : d_alloc_n d7 + GzCloseM.GZCLOSE_TICKS_S < 2^31).
        { pose proof (mf_alloc_n _ _ _ MF07k) as AN. unfold ARM_TICKS_MAX in RM2. unfold GzCloseM.GZCLOSE_TICKS_S in *.
          lia. }
        eapply implMD_bind.
        {  
          assert (KDP : KEEP_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
          eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD [] d7 st7 m7 _ LA7 LBL7 K_RAW dd (A3 + 16) (pp3, A3, T3S'));
            [ exact AOK | exact NL7 | exact LR7
            | apply rw_cells_nil7; exact SPB
            | cbn [cells_size]; unfold S_DS_FRAME in *; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; apply Z.le_refl
            | unfold ARM_STACK_S in *; lia
            | exact DI7 | exact PC7
            | left; reflexivity
            | exact DDB
            | unfold zlength in *; clear - DLRZ; lia
            | exact DICTB7 | exact IN3L7
            | cbn [blk_addr blk_size fst snd]; lia
            | cbn [blk_addr blk_size fst snd]; unfold T3S' in *; unfold zlength in *; clear - DLRZ; lia
            | unfold S_DG_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
            | exact FC7
            | exact (proj2 (proj2 XK7))
            | exact TR7 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (ra8 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR8 & fc8 & m8 & c8 & -> & FC8
                         & MC8 & FRc8 & PR8 & DI8 & MF8).
        cbn [snd] in MC8, DI8, MF8.
        apply implMD_ret.
        rewrite (ret_pc_even S_DG_RET_KEEP) by (unfold S_DG_RET_KEEP; cbn; lia).
        unfold wz in *.
        eapply (ds_s5k _ 0 m8 FR8 fc8); [lia|].
        replace (if 0 =? 0 then 0 else 1) with (ZArmsD.rc_okZ 0) by (unfold ZArmsD.rc_okZ; reflexivity).
        apply evt_done.
         
        assert (DL8 : rw_cells psegsS m8 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m7 m8); [exact DL7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LO8 : rw_cells psegsS m8 SPD [CB 112 lo1]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m7 m8); [exact LO7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (HB8 : rw_cells psegsS m8 (SPD + 116) [CB 116 hi1]).
        { eapply (rw_cells_presS_keep7 F (winVS F) m7 m8); [exact HB7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (SV8 : rw_cells psegsS m8 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presS_keep7 F (winVS F) m7 m8); [exact SV7| exact PR8| unfold S_DS_SAVES_OFF; subst SPD; lia
            | rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LB8 : rw_cells psegsS m8 SPD ([] ++ [CB 112 lo1; C4 (Z_to_bv 64 (zlength dd)); CB 116 hi1] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO8|]. cbn [cells_size csize].
          change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DL8|]. cbn [cells_size csize].
          change (Z.of_nat 4) with 4. replace (SPD + 112 + 4) with (SPD + 116) by lia. exact HB8. }
        pose proof (rw_cells_merge psegsS m8 _ [] _ [] LB8) as LB8'. cbn [app cells_size csize Nat.add] in LB8'.
        assert (PR08 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PR06|]. eapply PA_fr_lib.presS_trans.
          - eapply presS_mono7; [| exact PR7]. intros a Ha. left. exact Ha.
          - eapply presS_mono7; [| exact PR8]. intros a Ha. left. exact Ha. }
        assert (MF07 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 1 + 1) d d7)
          by (eapply mf_trans; [exact MF06| exact MF7| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]).
        assert (MF08 : arm_frame d d8).
        { eapply mf_arm_frame; [eapply mf_trans; [exact MF07| exact MF8| unfold GzCloseM.GZCLOSE_TICKS_S in *; lia
            | unfold GzCloseM.GZCLOSE_TICKS_S in *; lia]| vm_compute; discriminate]. }
        unfold arm_postS. cbv beta iota.
        do 30 eexists. eexists.
        split; [reflexivity|].
        split; [exact FC8|].
        split; [unfold ZArmsD.rc_okZ; cbv [Z_OK DSL_OK]; cbn; lia|].
        split; [exists c8; exact MC8|].
        split; [exact SV8|].
        split; [exact LB8'|].
        split; [exact PR08|].
        exact MF08.
  Qed.

   
  Theorem S_A07_proof : S_A07.S_A07_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof. exact (S_A07_of_core getdict7_S_A). Qed.
End Arm7S.
