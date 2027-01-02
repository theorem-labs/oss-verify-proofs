(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlines.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.    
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
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require LocalePresS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A17_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A17.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_inf_site_stmtOS inflateGetDictionary_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS keep_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k a d) st Q ms -> implM psegsS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.
 
Lemma rw_cells_C8_eq17 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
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
 
Lemma rw_cells_presS_keep17 {rc : runConstT} : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsS m A cs -> presS F Wn m m' -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.
 
Lemma igd_refused_nil17 : forall s rcv dd, InflateApi2.inflateGetDictionary_m s = (rcv, dd) -> rcv <> Z_OK -> dd = [].
Proof.
  intros s rcv dd E NE. unfold InflateApi2.inflateGetDictionary_m in E.
  destruct (Inflate.inflateStateCheck s); [inversion E; reflexivity|].
  destruct (is_whave s =? 0); inversion E; subst; exfalso; apply NE; reflexivity.
Qed.
Lemma udigits_aux_length17 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length17 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length17 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length17 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length17 (- v)). pose proof (udecZ_length17 v). destruct (v <? 0); cbn [length]; lia. Qed.
 
Definition getdict_line17 (rcv n : Z) : list Z := s"inf_getdict rc=" ++ sdecZ rcv ++ s" n=" ++ udecZ n ++ nl.
Lemma getdict_line17_len : forall r n, 1 <= zlength (getdict_line17 r n) <= 239.
Proof.
  intros r n. unfold getdict_line17, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length17 r) as L1. pose proof (udecZ_length17 n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma getdict_line17_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (getdict_line17 r n).
Proof.
  intros r n. unfold getdict_line17, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma mod64_mod32_17 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
 
Local Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_17].
Local Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_17; apply Z.mod_small; clear - H; lia].

Section Arm17S.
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
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis Z17S : zstepS 17%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_getdict raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK17S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 17%N.
  Hypothesis BKK17S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 17%N.
   
  Hypothesis WI : want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis IGD : inflateGetDictionary_siteOS_stmt librep hp.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.
  Hypothesis KEEP : keep_siteOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

   
  Check (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 17%N : Prop).
  Check (S_A17.S_A17_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp : Prop).

   
  Lemma S_A17_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 17%N ->
    S_A17.S_A17_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK17S BKK17S.
    intros CORE. unfold S_A17.S_A17_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 17%N
             CORE BK17S BKK17S).
  Qed.

   
  Lemma cs_mapC8_17 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
  Proof using. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

   
  Lemma zjunk4_range17 : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
  Proof using.
    intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
    rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia.
  Qed.
  Lemma junk4_le4_17 : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
  Proof using.
    intros bs L. unfold le4. pose proof (zjunk4_range17 bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^64). rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
  Qed.
  Lemma rw_cells_cb4_c4_17 : forall m A pre (j : list byte) post,
    rw_cells psegsS m A (pre ++ CB 4 j :: post) -> rw_cells psegsS m A (pre ++ C4 (Z_to_bv 64 (zjunk j)) :: post).
  Proof using.
    intros m A pre j post H.
    assert (L : length j = 4%nat).
    { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [WJ _]]. exact WJ. }
    eapply rw_cells_recast; [exact H| | |].
    - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
      apply cells_wf_app. split; [exact W1|]. cbn. tauto.
    - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite junk4_le4_17 by exact L. reflexivity.
    - rewrite !cells_size_app. cbn [cells_size csize]. lia.
  Qed.

   
  Lemma presS_store17 : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
    munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
    presS F W m m'.
  Proof using.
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

   
  Lemma presS_mono17 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
  Qed.

   
  Lemma sc_dict_addr17 : S_SC_DICT = PDSL_STATICS + 24.
  Proof using. unfold S_SC_DICT, PDSL_STATICS. reflexivity. Qed.

   
  Theorem getdict_S : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 17%N.
  Proof using HPUT IGD KEEP KEEPFILE KILL LR_FA_READY LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE REPORT TW WI Z17S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof XK as (_ & _ & LOC0).    
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                      & MEMI & ST & AUX & GZ).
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
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_17, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 17%N d) with (zstepS 17%N d).
    rewrite Z17S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_getdict.
    rewrite <- S_G_ENTRY_arm. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (sg_s0 _ SPD (ac_sp F + S_V_OFF) m FR fc).
    { unfold ARM_STACK_S in *. lia. }    
    { unfold S_DS_FRAME, S_TR_FRAME in *. lia. }
    apply evt_done.
    eapply implMD_bind.
    { assert (WD : WI_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (WI LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F SPD frame d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1 | exact LOC0
                 | (clear - RM2; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (left; reflexivity)
                 | (rewrite FRS; unfold S_DS_FRAME in *; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_S in *; lia)
                 | (unfold ZI_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S_G_RET_WI) by (unfold S_G_RET_WI; cbn; lia).
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
     
    subst frame.
    pose proof (rw_cells_split_CB psegsS m2 SPD [] 232 loc (map C8 sv) [112; 4; 116]%nat FRM2 ltac:(reflexivity)) as FS2.
    cbn [mk_CB_cells app] in FS2.
    lazymatch type of FS2 with rw_cells _ _ _ (CB 112 ?b1 :: CB 4 ?b2 :: CB 116 ?b3 :: _) =>
      set (lo1 := b1) in FS2; set (jd := b2) in FS2; set (hi1 := b3) in FS2 end.
    pose proof (rw_cells_cb4_c4_17 m2 SPD [CB 112 lo1] jd (CB 116 hi1 :: map C8 sv) FS2) as FS2'. cbn [app] in FS2'. clear FS2.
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
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (sg_s1 _ SPD (ac_sp F + S_V_OFF) pv (A3 + 16) (Z_to_bv 64 (zjunk jd)) m2 FR2 fc2).
    { unfold ARM_STACK_S in *. lia. }
    { unfold S_DS_FRAME, S_TR_FRAME in *. lia. }
    { exact PVR. }
    { clear - Y1 Y4 AH. lia. }
    { exact MEMI2. }
    { exact FDL. }
    { rewrite sc_dict_addr17. exact SD24. }
    -  
      intros m3 PV0 DL3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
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
        - eapply presS_mono17; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity].
        - eapply (presS_store17 F st2 (LA2 ++ LBL2) m2 m3 (winArmS F) (SPD + 112) (SPD + 116)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
          intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
       
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
      unfold arm_postS. cbv beta iota.
      exists (Z_to_bv 64 S_G_RET_WI), u0, u1, u2, (Z_to_bv 64 (ac_sp F + S_V_OFF)), (Z_to_bv 64 pv), q1, q2, q3, q4, q5, q6, q7,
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
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
       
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
      { eapply (presS_store17 F st2 (LA2 ++ LBL2) m2 m3 (winArmS F) (SPD + 112) (SPD + 116)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      rewrite <- PWSL.
      eapply evt_cut.
      { eapply (IGD F d2 st2 m3 c2 slot z ist hnv (A3 + 16) SPD (SPD + 112) [CB 112 lo1] (Z_to_bv 64 0)).
        all: first [ exact AOK | exact MC3 | exact SLT | exact NTH | exact SD24m3 | exact LO3 | exact DL3 | exact FC2
                   | (clear - Y1 Y4 AH; lia)
                   | (cbn [cells_size csize]; unfold S_DS_FRAME in *; lia)
                   | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold IGD_DEPTH_S, ARM_STACK_S in *; lia)
                   | (unfold S_DS_SAVES_OFF; lia)
                   | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                   | (unfold S_G_RET_IGD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                   ]. }
      cbv beta. intros ms5 PO5. unfold igd_postOS in PO5. rewrite EGD in PO5.
      destruct PO5 as (w0 & w1 & w2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & w3 & w4 & w5 & w6 & fc5 & m5 & -> & FC5 & RCR & MC5 & DLC5
                       & DLR & DDB & SD24m5 & DICTB5 & LO5 & PR35).
      apply evt_done.
      rewrite (ret_pc_even S_G_RET_IGD) by (unfold S_G_RET_IGD; cbn; lia).
      unfold wz in *.
       
      assert (DLC5' : rw_cells psegsS m5 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
      { destruct (rcv =? Z_OK) eqn:ER; [exact DLC5|].
        apply Z.eqb_neq in ER. rewrite (igd_refused_nil17 _ _ _ EGD ER). exact DLC5. }
      assert (DLR' : 0 <= zlength dd <= 32768) by (unfold zlength in *; lia).
      pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & C6B5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5
                         & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZ5).
      assert (OB2 : d_out_bytes d2 + 239 * 2 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF2) as OBm. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
        unfold GzCloseM.GZCLOSE_TICKS_S in OBm. clear - OBm RM3. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (sg_s2 _ SPD (ac_sp F + S_V_OFF) rcv (zlength dd) m5 FR2 fc5);
        [unfold ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_TR_FRAME in *; lia| exact RCR| lia| exact MEMI5| exact DLC5'|].
      apply evt_done.
      eapply implMD_bind.
      {  
        assert (SPB : 0 <= SPD <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL ESPD AAB AB47; lia).
        eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d2 st2 m5 c2 ZF_inf_getdict_rc _ [PA_i rcv; PA_u (zlength dd)] S_FMT_INF_GETDICT [] []);
          [ exact AOK | exact MC5
          | apply rw_cells_nil17; exact SPB
          | cbn [cells_size]; unfold S_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; apply Z.le_refl
          | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; clear - ALS; lia
          | cbn [u64s map app]; apply bytes_at_nil; exact SPB
          | vm_compute; reflexivity
          | cbn [args_static_S Pf_iface.args_static Pf_iface.arg_static app]; split; [li17 RCR|]; split; [lu17 DLR'| exact I]
          | unfold nl; apply U_zlines.zline_inf_getdict; [exact RCR| clear - DLR'; lia]
          | vm_compute; reflexivity
          | apply getdict_line17_len
          | apply getdict_line17_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF, S_DS_FRAME in *; clear - ESPD; lia
          | clear - OB2; lia
          | exact FC5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6 & MC6
                       & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6.
      rewrite (ret_pc_even S_G_RET_NOTE) by (unfold S_G_RET_NOTE; cbn; lia).
      unfold wz in *.
      set (l1 := s"inf_getdict rc=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply getdict_line17_len).
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
      assert (MF6 : mf 1 d2 (PA_model.vnote_d true l1 d2)) by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC2]).
      set (d6 := PA_model.vnote_d true l1 d2) in *.
       
      assert (PR03 : presS F (winArmS F) m m3).
      { eapply PA_fr_lib.presS_trans; [eapply presS_mono17; [| exact PR2]| exact PR23].
        intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (PR06 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PR03|]. eapply PA_fr_lib.presS_trans.
        - eapply presS_mono17; [| exact PR35]. intros a Ha. cbv beta in Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia.
        - eapply presS_mono17; [| exact PR6]. intros a Ha. left. exact Ha. }
       
      assert (NV : forall a, ac_sp F - S_DS_FRAME <= a < ac_sp F -> ~ winVS F a).
      { intros a Ha X. unfold winVS, S_V_OFF in X. lia. }
      assert (DL6 : rw_cells psegsS m6 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
      { eapply (rw_cells_presS_keep17 F (winVS F) m5 m6); [exact DLC5'| exact PR6| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
      assert (LO6 : rw_cells psegsS m6 SPD [CB 112 lo1]).
      { eapply (rw_cells_presS_keep17 F (winVS F) m5 m6); [exact LO5| exact PR6| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
      assert (HB6 : rw_cells psegsS m6 (SPD + 116) [CB 116 hi1]).
      { eapply (rw_cells_presS_keep17 F (winVS F) m5 m6); [| exact PR6| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
        - eapply (rw_cells_presS_keep17 F _ m3 m5); [exact HB3| exact PR35| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha X. cbv beta in X. cbn in Ha. lia.
        - intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
      assert (SV6 : rw_cells psegsS m6 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
      { assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_17, LSV; reflexivity).
        eapply (rw_cells_presS_keep17 F (winVS F) m5 m6); [| exact PR6| unfold S_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
        - eapply (rw_cells_presS_keep17 F _ m3 m5); [exact SV3| exact PR35| unfold S_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha X. cbv beta in X. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. lia.
        - intros a Ha. apply NV. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _ & _).
       
      assert (SD6 : rw_cells psegsS m6 S_SC_DICT [C8 (Z_to_bv 64 (A3 + 16))]).
      { rewrite sc_dict_addr17. eapply rw_cells_transport; [exact SD24m5| exact MU6| exact WM6|].
        unfold noteW_GS, PDSL_STATICS. cbn. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. clear - ALO ALS AL ESPD. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (sg_s3 _ SPD (ac_sp F + S_V_OFF) rcv (zlength dd) (A3 + 16) m6 FR6 fc6);
        [unfold ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_TR_FRAME in *; lia| exact RCR| lia| clear - Y1 Y4 AH; lia| exact MEMI6
        | exact DL6| exact SD6| |].
      +  
        intros NRZ.
        assert (RNZ : rcv <> 0) by (intros ->; apply NRZ; split; [reflexivity| lia]).
        apply evt_done.
        destruct ((rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
        apply implMD_ret_bind17. apply implMD_ret.
        eapply (sg_s5 _ rcv m6 FR6 fc6); [exact RCR|].
        apply evt_done.
        assert (LB6 : rw_cells psegsS m6 SPD ([] ++ [CB 112 lo1; C4 (Z_to_bv 64 (zlength dd)); CB 116 hi1] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO6|]. cbn [cells_size csize].
          change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DL6|]. cbn [cells_size csize].
          change (Z.of_nat 4) with 4. replace (SPD + 112 + 4) with (SPD + 116) by lia. exact HB6. }
        pose proof (rw_cells_merge psegsS m6 _ [] _ [] LB6) as LB6'. cbn [app cells_size csize Nat.add] in LB6'.
        assert (MF06 : mf (16 + 1) d d6).
        { eapply mf_trans; [exact MF2| exact MF6| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| vm_compute; discriminate]).
        unfold arm_postS. cbv beta iota.
        exists (Z_to_bv 64 S_G_RET_NOTE), o0, o1, o2, (Z_to_bv 64 (ac_sp F + S_V_OFF)),
          (Z_to_bv 64 (if rcv =? 0 then 32768 else bv_unsigned k0)), k1, k2, k3,
          (Z_to_bv 64 (if rcv =? 0 then zlength dd else bv_unsigned k4)), k5, k6, k7,
          (Z_to_bv 64 (S_SC_DICT + 180)), s3, s4, s5, s6, s7, s8, s9, s10, s11, o3, o4, o5, o6, FR6, fc6, m6.
        eexists.
        split; [unfold wz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity|].
        split; [exact FC6|].
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|].
        split; [exact LB6'|].
        split; [exact PR06|].
        exact AF6.
      +  
        intros R0 DLE. subst rcv.
        apply evt_done.
        destruct ((0 =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_DICT in CND.
            clear - CND DLE. lia. }
         
        assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { pose proof (mf_out_bytes _ _ _ MF2) as O2. pose proof (mf_out_bytes _ _ _ MF6) as O6. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
          unfold GzCloseM.GZCLOSE_TICKS_S in O2. clear - O2 O6 RM3. lia. }
        assert (OB2' : d_out_bytes d2 + 239 < 2^63) by (clear - OB2; lia).
        assert (DI6 : dinv d6) by (subst d6; apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB2'| exact DI2]).
        assert (DICTB6 : bytes_at psegsS m6 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB5| exact MU6|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
          cbn [disjoint_from fst snd]. unfold T3S in *. unfold zlength in DLR'. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *.
          clear - Y1 Y4 Y5 ALO ALS AL ESPD DLR'. lia. }
        apply implMD_bind_assoc17.
        eapply implMD_bind.
        {  
          assert (SPB : 0 <= SPD <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL ESPD AAB AB47; lia).
          eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d6 st6 m6 _ (s"  dict") dd S_STR_DICT (A3 + 16) 0 []);
            [ exact AOK | exact MC6
            | apply rw_cells_nil17; exact SPB
            | cbn [cells_size]; unfold S_DS_FRAME in *; clear - ESPD; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; apply Z.le_refl
            | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; clear - ALS; lia
            | vm_compute; reflexivity
            | cbn; lia
            | lia
            | exact DDB
            | exact DICTB6
            | clear - Y1; lia
            | unfold T3S in *; unfold zlength in *; clear - Y1 Y4 AH DLR'; lia
            | exact OB6
            | exact FC6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (n0 & n1 & n2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & n3 & n4 & n5 & n6 & FR7 & fc7 & m7 & -> & FC7 & Ed7 & MC7
                         & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7.
        rewrite (ret_pc_even S_G_RET_REPORT) by (unfold S_G_RET_REPORT; cbn; lia).
        set (l2 := firstn 239 (report_line (s"  dict") 0 dd)) in *.
        assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
        assert (MF7 : mf 1 d6 (PA_model.vnote_d true l2 d6)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC6]).
        assert (DI7 : dinv (PA_model.vnote_d true l2 d6)) by (apply PA_model.vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
        set (d7 := PA_model.vnote_d true l2 d6) in *.
        assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF7); pose proof (mf_fe _ _ _ MF7); lia).
         
        assert (DL7 : rw_cells psegsS m7 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m6 m7); [exact DL6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LO7 : rw_cells psegsS m7 SPD [CB 112 lo1]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m6 m7); [exact LO6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (HB7 : rw_cells psegsS m7 (SPD + 116) [CB 116 hi1]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m6 m7); [exact HB6| exact PR7| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_17, LSV; reflexivity).
        assert (SV7 : rw_cells psegsS m7 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presS_keep17 F (winVS F) m6 m7); [exact SV6| exact PR7| unfold S_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (SD7 : rw_cells psegsS m7 S_SC_DICT [C8 (Z_to_bv 64 (A3 + 16))]).
        { rewrite sc_dict_addr17 in *. eapply rw_cells_transport; [exact SD6| exact MU7| exact WM7|].
          unfold noteW_GS, PDSL_STATICS. cbn. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. clear - ALO ALS AL ESPD. lia. }
        assert (DICTB7 : bytes_at psegsS m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB6| exact MU7|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
          cbn [disjoint_from fst snd]. unfold T3S in *. unfold zlength in DLR'. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *.
          clear - Y1 Y4 Y5 ALO ALS AL ESPD DLR'. lia. }
        pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & _ & _ & _).
         
        apply PA_fr_lib.implM_prefix'.
        eapply (sg_s4 _ SPD (ac_sp F + S_V_OFF) (zlength dd) (A3 + 16) m7 FR7 fc7);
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
        { rewrite <- sc_dict_addr17 in SD24'. pose proof (rw_cells_C8_eq17 _ _ _ _ SD7 SD24') as E. apply (f_equal bv_unsigned) in E.
          rewrite !unsigned_lit in E by (clear - X1 X4 Y1 Y4 AH; lia). clear - E; lia. }
        subst A3'.
         
        assert (LOC7 : GzLocaleP.LOCALE_OK psegsS m7 (Z_to_bv 64 RATP))
          by exact (LocalePresS.LOCALE_OK_presS F _ m6 m7 PR7 (LocalePresS.LOCALE_OK_presS F _ m m6 PR06 LOC0)).
        eapply implMD_bind.
        {  
          assert (SPB : 0 <= SPD <= 2^64) by (unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; clear - ALO ALS AL ESPD AAB AB47; lia).
          assert (KD : KEEP_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
          eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD [] d7 st7 m7 _ LA7 LBL7 K_RAW dd (A3 + 16) (pp3, A3, T3S'));
            [ exact AOK | exact NL7 | exact LR7
            | apply rw_cells_nil17; exact SPB
            | cbn [cells_size]; unfold S_DS_FRAME in *; clear - ESPD; lia
            | unfold SPD, S_DS_FRAME; clear - A16; lia
            | unfold SPD; apply Z.le_refl
            | unfold ARM_STACK_S in *; clear - ALS KD; lia
            | exact DI7 | exact PC7
            | left; reflexivity
            | exact DDB
            | unfold zlength in *; clear - DLR'; lia
            | exact DICTB7 | exact IN3L7
            | cbn [blk_addr blk_size fst snd]; lia
            | cbn [blk_addr blk_size fst snd]; unfold T3S' in *; unfold zlength in *; clear - DLR'; lia
            | unfold S_G_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
            | exact FC7
            | exact LOC7
            | clear - RM2 MF2 MF6 MF7; destruct MF2, MF6, MF7; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (ra8 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR8 & fc8 & m8 & c8 & -> & FC8
                         & MC8 & FRc8 & PR8 & DI8 & MF8).    
        cbn [snd] in MC8, DI8, MF8.
        apply implMD_ret.
        rewrite (ret_pc_even S_G_RET_KEEP) by (unfold S_G_RET_KEEP; cbn; lia).
        unfold wz in *.
        eapply sg_kr.
        eapply (sg_s5 _ 0 m8 FR8 fc8); [lia|].
        apply evt_done.
         
        assert (DL8 : rw_cells psegsS m8 (SPD + 112) [C4 (Z_to_bv 64 (zlength dd))]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m7 m8); [exact DL7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LO8 : rw_cells psegsS m8 SPD [CB 112 lo1]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m7 m8); [exact LO7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (HB8 : rw_cells psegsS m8 (SPD + 116) [CB 116 hi1]).
        { eapply (rw_cells_presS_keep17 F (winVS F) m7 m8); [exact HB7| exact PR8| subst SPD; lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. cbn in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (SV8 : rw_cells psegsS m8 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presS_keep17 F (winVS F) m7 m8); [exact SV7| exact PR8| unfold S_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
          intros a Ha. apply NV. rewrite CSV in Ha. unfold S_DS_SAVES_OFF in Ha. subst SPD. unfold S_DS_FRAME in *. lia. }
        assert (LB8 : rw_cells psegsS m8 SPD ([] ++ [CB 112 lo1; C4 (Z_to_bv 64 (zlength dd)); CB 116 hi1] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO8|]. cbn [cells_size csize].
          change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DL8|]. cbn [cells_size csize].
          change (Z.of_nat 4) with 4. replace (SPD + 112 + 4) with (SPD + 116) by lia. exact HB8. }
        pose proof (rw_cells_merge psegsS m8 _ [] _ [] LB8) as LB8'. cbn [app cells_size csize Nat.add] in LB8'.
        assert (PR08 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PR06|]. eapply PA_fr_lib.presS_trans.
          - eapply presS_mono17; [| exact PR7]. intros a Ha. left. exact Ha.
          - eapply presS_mono17; [| exact PR8]. intros a Ha. left. exact Ha. }
        assert (MF06b : mf (16 + 1) d d6).
        { eapply mf_trans; [exact MF2| exact MF6| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
        assert (MF07 : mf (16 + 1 + 1) d d7) by (eapply mf_trans; [exact MF06b| exact MF7| lia| lia]).
        assert (MF08 : mf (16 + 1 + 1 + 15) d d8).
        { eapply mf_trans; [exact MF07| exact MF8| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
        assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| vm_compute; discriminate]).
        unfold arm_postS. cbv beta iota.
        exists ra8, v0, v1, v2, (Z_to_bv 64 (ac_sp F + S_V_OFF)), e0, e1, e2, e3, e4, e5, e6, e7,
          (Z_to_bv 64 (S_SC_DICT + 180)), s3, s4, s5, s6, s7, s8, s9, s10, s11, v3, v4, v5, v6, FR8, fc8, m8.
        eexists.
        split; [unfold wz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity|].
        split; [exact FC8|].
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; cbn; lia|].
        split; [exists c8; exact MC8|].
        split; [exact SV8|].
        split; [exact LB8'|].
        split; [exact PR08|].
        exact AF8.
  Qed.

   
  Theorem S_A17_proof : S_A17.S_A17_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK17S BKK17S HPUT IGD KEEP KEEPFILE KILL LR_FA_READY LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE REPORT TW WI Z17S. exact (S_A17_of_core getdict_S). Qed.
End Arm17S.
