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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S stage_siteS_stmt flag_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib PA_hnO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A01_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A03_rows.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A18_H.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_mut.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A01.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import compressBound_seg_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zc_libDPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require zc_minvcS PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Printf_zlines12.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS keep_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma implMD_bind_assoc1 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C)
    (d : dstate bptr DslZlibS.zt DslZlibS.zobj) st Q ms,
  implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

Lemma cs_mapC8_1 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma s1_entry_arm : S1P_ENTRY = S_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.
Lemma s1_exit_depi : S1P_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.
 
Lemma s1_armed_statics : S1P_ARMED = PDSL_STATICS.
Proof. vm_compute. reflexivity. Qed.
Lemma s1_src_cell : S1P_SRC_CELL = PDSL_STATICS + 8.
Proof. vm_compute. reflexivity. Qed.
Lemma s1_dst_cell : S1P_DST_CELL = PDSL_STATICS + 16.
Proof. vm_compute. reflexivity. Qed.
 
Ltac s1_closed := repeat match goal with
  | |- _ /\ _ => split
  | |- _ \/ _ => first [ (left; vm_compute; first [reflexivity | discriminate | (intro; discriminate)])
                       | (right; vm_compute; first [reflexivity | discriminate | (intro; discriminate)]) ]
  | |- _ => vm_compute; first [reflexivity | discriminate | (intro; discriminate)]
  end.
Lemma s1_statics_img : AddrPS.img_lo <= PDSL_STATICS + 8 /\ PDSL_STATICS + 24 <= AddrPS.img_hi
                       /\ (PAEF_BLOCK + 12 <= PDSL_STATICS + 8 \/ PDSL_STATICS + 24 <= PAEF_BLOCK + 8).
Proof. s1_closed. Qed.
Lemma s1_statics_rclient : forall LB SP, rclient_range LB SP (PDSL_STATICS + 8) 16.
Proof. intros LB SP. unfold rclient_range. right; left. s1_closed. Qed.
Lemma s1_img_hi : AddrPS.img_hi < 2^40.
Proof. vm_compute. reflexivity. Qed.
 
Lemma s1_byte_range : forall v P k, 0 <= S_A03_rows.s3_byte v P k < 256.
Proof. intros v P k. unfold S_A03_rows.s3_byte. destruct (_ <? _); [apply zbyte_at_range| lia]. Qed.
Lemma s1_lvl_eq : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 11) with 11. lia. Qed.
 
Lemma dinv_sd_alloc_n1 : forall (d : DS) t, dinv d -> 0 <= t < 2^31 -> d_alloc_n d <= t -> dinv (sd_alloc_n d t).
Proof.
  intros d t [W L A H00 HBY HID] Ht Hle. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  eapply ids_ok_mono; [exact HID| exact Hle].
Qed.
 
Lemma mf_zc1 : forall (d : DS) e n', d_pc d <= d_fe d -> d_alloc_n d <= n' <= d_alloc_n d + 5 ->
  mf 5 d (sd_alloc_n (sd_t d (DslZlibS.zt_set_errno (d_t d) e)) n').
Proof. intros d e n' PC TK. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl. Qed.
 
Lemma cbm_range1 : forall n, 0 <= Deflate.compressBound_m n < 2^64.
Proof.
  intros n. unfold Deflate.compressBound_m. unfold wrap64. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

 
Lemma le8_bytes1 : forall l : list byte, length l = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite le8_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
Lemma rw_cells_cb8_c8_1 : forall m A pre (j : list byte) post,
  rw_cells psegsS m A (pre ++ CB 8 j :: post) -> rw_cells psegsS m A (pre ++ C8 (Z_to_bv 64 (bytes_le_to_Z j)) :: post).
Proof.
  intros m A pre j post H.
  assert (L : length j = 8%nat).
  { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [WJ _]]. exact WJ. }
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite le8_bytes1 by exact L. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

 
Lemma s1_u8_val0 : forall v P, u8_val v P = S_A03_rows.s3_byte v P 0.
Proof. intros v P. unfold u8_val, S_A03_rows.s3_byte. rewrite Z.add_0_r. reflexivity. Qed.
Lemma s1_u8_pc0 : forall v, mv_pc v <= mv_frame_end v -> u8_pc v = S_A03_rows.s3_pc v 1.
Proof. intros v H. unfold u8_pc, S_A03_rows.s3_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.
Lemma s1_pre_next : forall vA v P n, 0 <= n -> u8_pre vA v P -> u8_pre vA (set_pc v (S_A03_rows.s3_pc v n)) P.
Proof.
  intros vA v P n N0 (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  assert (R : mv_pc v <= S_A03_rows.s3_pc v n <= mv_frame_end v) by (unfold S_A03_rows.s3_pc; lia).
  split. { destruct WF; split; cbn; try assumption. unfold zu64 in *. lia. }
  cbn. repeat split; try assumption; lia.
Qed.
 
Lemma rw_cells_C8_eq1 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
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

 
Definition c1_line1 (lvl n : Z) : list Z := s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ nl.
Definition c1_line2 (rcz dl : Z) : list Z := s"  rc=" ++ sdecZ rcz ++ s" dlen=" ++ udecZ dl ++ nl.
Lemma c1_line1_len : forall l n, 1 <= zlength (c1_line1 l n) <= 239.
Proof.
  intros l n. unfold c1_line1, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length l) as L1. pose proof (PA_model.udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ l). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma c1_line2_len : forall r n, 1 <= zlength (c1_line2 r n) <= 239.
Proof.
  intros r n. unfold c1_line2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma c1_line1_bytes : forall l n, Forall (fun ch => 0 <= ch < 256) (c1_line1 l n).
Proof.
  intros l n. unfold c1_line1, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma c1_line2_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (c1_line2 r n).
Proof.
  intros r n. unfold c1_line2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_1 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
 
Ltac li1 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_1].
Ltac llu1 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
                       apply Z.mod_small; clear - H; lia].

Lemma rw_cells_nil1 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma presS_munch1 {rc : runConstT} : forall F (W : Z -> Prop) (WS : list (Z * Z)) m m',
  munch WS m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F W a -> outside WS a) ->
  presS F W m m'.
Proof.
  intros F W WS m m' MU WM HO a Ha HC.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. apply HO; assumption.
Qed.
Lemma presS_mono1 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.


Lemma exit_kitS_pres1 : forall (F : actxS) (W : Z -> Prop) (m m' : word -> option byte),
  presS F W m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
Proof.
  intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
  intros a Ha HC. apply (PR a Ha).
  pose proof (ExitKitP.exit_kit_cells_imgP a HC) as (R & N1 & N2 & N3 & N4).
  right; right. split; [unfold GLOBALS_TOP in *; lia|]. unfold plib_wS. tauto.
Qed.

 
Local Open Scope dmd_scope.
Definition k1S (inb : list Z) (n : Z) (dlen : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  lv <- DslPrimD.dsl_choice 11 ;;
  f2 <- DslPrimD.dsl_flag ;;
  ' (rcz, out, dlen') <- zliftZC raw_malloc raw_free req_zc G0
       (fun hk => if f2 then Deflate.compress2_m hk dlen inb (-1 + Z.of_N lv) else Deflate.compress_m hk dlen inb) ;;
  znote ps_so set_so_ps (s"compress lvl=" ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s" in=" ++ udecZ n ++ nl) ;;;
  (if ((rcz =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool
   then zreport ps_so set_so_ps (s"  out") rcz out ;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out
   else znote ps_so set_so_ps (s"  rc=" ++ sdecZ rcz ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
  ret (ZArmsD.rc_okZ rcz).
 
Definition k2S (lvl n rcz : Z) (out : list Z) (dlen' : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  znote ps_so set_so_ps (s"compress lvl=" ++ sdecZ lvl ++ s" in=" ++ udecZ n ++ nl) ;;;
  (if ((rcz =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool
   then zreport ps_so set_so_ps (s"  out") rcz out ;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out
   else znote ps_so set_so_ps (s"  rc=" ++ sdecZ rcz ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
  ret (ZArmsD.rc_okZ rcz).
Local Close Scope dmd_scope.

Section Arm1S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  

  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
   
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
   
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis Z1S : zstepS 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK1S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 1%N.
  Hypothesis BKK1S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 1%N.
   
  Hypothesis STAGE : stage_siteS_stmt librep hp.
  Hypothesis CBOUND : compressBound_seg_r2_stmt.
  Hypothesis FLAG : P_dsl_flag_S_stmt.
  Hypothesis ZC : zc_libDPS.zc_libDPS.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.
  Hypothesis KEEP : keep_siteOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

   
  Lemma ztr01 : forall m d ps LA LBL, librep m d ps LA LBL -> - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31.
  Proof using LR_ZTINV.
    intros m d ps LA LBL LR. pose proof (LR_ZTINV m d ps LA LBL LR) as ZT.
    unfold ZtInvU.ztinv in ZT. destruct ZT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER).
    unfold ZtInvU.ZT_ERRNO_RANGE in ZER. exact ZER.
  Qed.

   
  Lemma S_A01_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1%N ->
    S_A01.S_A01_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK1S BKK1S.
    intros CORE. unfold S_A01.S_A01_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1%N
             CORE BK1S BKK1S).
  Qed.

   
  Lemma choice_sim1 : forall (PAY CFG : Z) (dd : DS) (cc : vmc) (n : N), vm_rel hp PAY CFG dd cc -> vm_wf dd -> (n =? 0)%N = false ->
    fst (choiceD n dd) = (Z.to_N (u8_val cc (to_bytes (d_prog dd))) mod n)%N
    /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
    /\ vm_wf (snd (choiceD n dd)) /\ PA_model.dkeep dd (snd (choiceD n dd)) /\ PA_model.prstep dd (snd (choiceD n dd))
    /\ d_prog (snd (choiceD n dd)) = d_prog dd.
  Proof using.
    intros PAY CFG dd cc n R W Hn. pose proof (PA_model.u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1).
    pose proof (PA_model.u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. rewrite A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|].
    destruct K1 as [X _]. exact X.
  Qed.

  

  Lemma tail1 : forall (F : actxS) (d : DS) (m : mem) (sv : list word) (lo1 hi1 : list byte)
      (d7 : DS) (st7 : PState) (m7 : mem) (c7 : vmc) (lvl n rcz A1 A2 K : Z) (out : list Z) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> arm_room d -> length sv = 13%nat -> frm0 fc ->
    MemInvSc librep hp F d7 st7 m7 c7 -> dinv d7 -> mf K d d7 -> 0 <= K <= 8 ->
    presS F (winArmS F) m m7 -> ExitKitP.exit_kitP m ->
    rw_cells psegsS m7 (ac_sp F - S_DS_FRAME) (CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv) ->
    rw_cells psegsS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] ->
    rw_cells psegsS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
    rblock_range A1 8208 -> rblock_range A2 16400 ->
    bytes_at psegsS m7 (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
    -2^31 <= rcz < 2^31 -> -2^31 <= lvl < 2^31 -> 0 <= n < 2^64 ->
    implM psegsS (k2S lvl n rcz out (zlength out) d7) st7
      (arm_postS librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR (Z_to_bv 64 S1P_RET_NOTE) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 n) (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 S1P_FMT1)
               (Z_to_bv 64 lvl) (Z_to_bv 64 n) x14 x15 x16 x17
               (Z_to_bv 64 rcz) (Z_to_bv 64 lvl) (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 AddrPS.f_dsl_note) fc None m7 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LR_FRAME LR_VM NOTE REPORT TW.
    intros F d m sv lo1 hi1 d7 st7 m7 c7 lvl n rcz A1 A2 K out FR fc
           x5 x6 x7 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM LSV FC MC7 DI7 MF7 KR PR7 XK FRM7 SC17 SC27 RB1 RB2 OUT7 OBY OLEN RCR LVR NR.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof RB1 as (Y11 & Y12 & Y13 & Y14 & Y15). pose proof RB2 as (Y21 & Y22 & Y23 & Y24 & Y25).
    pose proof (zlength_nonneg out) as OL0.
    assert (OLR : 0 <= zlength out <= 16384) by lia.
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    set (frame7 := CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv) in *.
    assert (FRS : Z.of_nat (cells_size frame7) = 336) by (subst frame7; cbn [cells_size csize]; rewrite cs_mapC8_1, LSV; reflexivity).
    assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF7); pose proof (mf_fe _ _ _ MF7); lia).
    assert (OB7 : d_out_bytes d7 + 239 * 2 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MF7). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3 KR H. lia. }
    assert (SPB : 0 <= SPD <= 2^64) by (unfold SPD, ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; lia).
    unfold k2S.
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d7 st7 m7 c7 ZF_compress_lvl (c1_line1 lvl n) [PA_i lvl; PA_lu n] S1P_FMT1 []
                frame7);
        [ exact AOK | exact MC7 | exact FRM7
        | rewrite FRS; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD, S_DS_FRAME; clear - A16; lia
        | unfold SPD; lia
        | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; unfold SPD in *; lia
        | cbn [u64s map app concat]; apply bytes_at_nil; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [li1 LVR|]; split; [llu1 NR| exact I]
        | unfold c1_line1, nl; apply Printf_zlines12.zline_compress; [exact LVR| exact NR]
        | vm_compute; reflexivity
        | apply c1_line1_len
        | apply c1_line1_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SPD, S_DS_FRAME, S_V_OFF; lia
        | lia
        | exact FC ]. }
    cbv beta. intros [] d8 st8 ms8 PO8.
    destruct PO8 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR8 & fc8 & m8 & -> & FC8 & Ed8 & MC8
                     & FRM8 & PR78 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
    set (l1 := c1_line1 lvl n) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply c1_line1_len).
    assert (DI8 : dinv (PA_model.vnote_d true l1 d7)) by (apply PA_model.vnote_d_dinv; [lia| lia| exact DI7]).
    assert (MF78 : mf 1 d7 (PA_model.vnote_d true l1 d7)) by (apply PA_model.vnote_d_mf; [lia| exact PC7]).
    set (d8 := PA_model.vnote_d true l1 d7) in *.
    rewrite (ret_pc_even S1P_RET_NOTE) by (unfold S1P_RET_NOTE; cbn; lia).
    unfold wz in *.
     
    assert (FRM8s : rw_cells psegsS m8 SPD ([CB 112 lo1] ++ [C8 (Z_to_bv 64 (zlength out))] ++ [CB 112 hi1] ++ map C8 sv))
      by exact FRM8.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FRM8s) as [_ R8]. cbn [cells_size csize Nat.add] in R8.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R8) as [DL8 _]. clear FRM8s R8.
    replace (SPD + Z.of_nat 112) with (SPD + 112) in DL8 by lia.
    assert (SC18 : rw_cells psegsS m8 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SC17| exact MU8| exact WM8|]. unfold noteW_GS, PDSL_STATICS. cbn.
      unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
    assert (SC28 : rw_cells psegsS m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SC27| exact MU8| exact WM8|]. unfold noteW_GS, PDSL_STATICS. cbn.
      unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
    assert (OUT8 : bytes_at psegsS m8 (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUT7| exact MU8|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
      cbn [disjoint_from fst snd]. unfold zlength in OLEN. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
    pose proof MC8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI8 & _ & _ & _).
    assert (PR08 : presS F (winArmS F) m m8).
    { eapply PA_fr_lib.presS_trans; [exact PR7|]. eapply presS_mono1; [| exact PR78]. intros a X; left; exact X. }
    assert (MF08 : mf (K + 1) d d8) by (eapply mf_trans; [exact MF7| exact MF78| lia| lia]).
    assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF78); pose proof (mf_fe _ _ _ MF78); lia).
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF78); lia).
    assert (SPR : 0 <= SPD < 2^64) by (unfold SPD, ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; lia).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ps1_s8 _ SPD rcz (A2 + 16) (zlength out) m8 FR8 fc8);
      [ exact RCR | clear - Y21 Y24 AH; lia | exact MEMI8 | rewrite s1_dst_cell; exact SC28 | exact SPR | lia | exact DL8 | | ].
    -  
      intros NZ.
      destruct ((rcz =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool eqn:CND.
      { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
        unfold Z_OK, SC_OUT in *. cbn [Z.of_N] in CN2. clear - NZ CN1 CN2. lia. }
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d8 st8 m8 _ ZF_rc (c1_line2 rcz (zlength out)) [PA_i rcz; PA_lu (zlength out)]
                  S1P_FMT3 [] frame7);
          [ exact AOK | exact MC8 | exact FRM8
          | rewrite FRS; unfold SPD, S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; unfold SPD in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [li1 RCR|]; split; [llu1 OLR| exact I]
          | unfold c1_line2, nl; apply Printf_zlines12.zline_rc_dlen; [exact RCR| lia]
          | vm_compute; reflexivity
          | apply c1_line2_len
          | apply c1_line2_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SPD, S_DS_FRAME, S_V_OFF; lia
          | exact OB8
          | exact FC8 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR9 & fc9 & m9 & -> & FC9 & Ed9 & MC9
                       & FRM9 & PR89 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
      set (l2 := c1_line2 rcz (zlength out)) in *.
      assert (LL2 : 1 <= zlength l2 <= 239) by (subst l2; apply c1_line2_len).
      assert (MF89 : mf 1 d8 (PA_model.vnote_d true l2 d8)) by (apply PA_model.vnote_d_mf; [lia| exact PC8]).
      set (d9 := PA_model.vnote_d true l2 d8) in *.
      rewrite (ret_pc_even S1P_RET_NOTE2) by (unfold S1P_RET_NOTE2; cbn; lia).
      apply implMD_ret.
      unfold wz in *.
      eapply (ps1_s10n _ SPD rcz m9 FR9 fc9); [exact RCR|].
      replace (if rcz =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcz) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done. rewrite s1_exit_depi.
       
      assert (FRM9s : rw_cells psegsS m9 SPD ([] ++ [CB 112 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ map C8 sv))
        by exact FRM9.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_; _; _] _) FRM9s) as [LB9 SV9]. cbn [cells_size csize Nat.add] in SV9.
      replace (SPD + Z.of_nat 232) with (SPD + S_DS_SAVES_OFF) in SV9 by (unfold S_DS_SAVES_OFF; lia).
      assert (LB9e : rw_cells psegsS m9 SPD ([] ++ [CB 112 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ []))
        by (cbn [app]; exact LB9).
      pose proof (rw_cells_merge psegsS m9 _ [] _ [] LB9e) as LB9'. cbn [app cells_size csize Nat.add] in LB9'.
      assert (PR09 : presS F (winArmS F) m m9).
      { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply presS_mono1; [| exact PR89]. intros a X; left; exact X. }
      assert (AF9 : arm_frame d d9).
      { eapply mf_arm_frame; [eapply mf_trans; [exact MF08| exact MF89| lia| lia]|]. unfold ARM_OUT_MAX, ARM_NOTES_MAX. lia. }
      unfold arm_postS. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC9|].
      split; [unfold ZArmsD.rc_okZ; destruct (rcz =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC9|].
      split; [exact SV9|].
      split; [exact LB9'|].
      split; [exact PR09|].
      exact AF9.
    -  
      intros R0 DLE. subst rcz.
      destruct ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool eqn:CND.
      2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_OUT in CND.
          cbn [Z.of_N] in CND. clear - CND DLE. lia. }
      apply evt_done.
      apply implMD_bind_assoc1.
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d8 st8 m8 _ (s"  out") out S1P_FMT2 (A2 + 16) 0 frame7);
          [ exact AOK | exact MC8 | exact FRM8
          | rewrite FRS; unfold SPD, S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold S_VNOTE_DEPTH, ARM_STACK_S in *; unfold SPD in *; lia
          | vm_compute; reflexivity
          | cbn; lia
          | lia
          | exact OBY
          | exact OUT8
          | clear - Y21; lia
          | unfold zlength in *; clear - Y21 Y24 AH OLEN; lia
          | exact OB8
          | exact FC8 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR9 & fc9 & m9 & -> & FC9 & Ed9 & MC9
                       & FRM9 & PR89 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9.
      rewrite (ret_pc_even S1P_RET_REPORT) by (unfold S1P_RET_REPORT; cbn; lia).
      set (l2 := firstn 239 (report_line (s"  out") 0 out)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
      assert (MF89 : mf 1 d8 (PA_model.vnote_d true l2 d8)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC8]).
      assert (DI9 : dinv (PA_model.vnote_d true l2 d8)) by (apply PA_model.vnote_d_dinv; [exact LL2| exact OB8| exact DI8]).
      set (d9 := PA_model.vnote_d true l2 d8) in *.
      assert (PC9 : d_pc d9 <= d_fe d9) by (pose proof (mf_pc _ _ _ MF89); pose proof (mf_fe _ _ _ MF89); lia).
      unfold wz in *.
       
      assert (FRM9s : rw_cells psegsS m9 SPD ([CB 112 lo1] ++ [C8 (Z_to_bv 64 (zlength out))] ++ [CB 112 hi1] ++ map C8 sv))
        by exact FRM9.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FRM9s) as [_ R9]. cbn [cells_size csize Nat.add] in R9.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) R9) as [DL9 _]. clear FRM9s R9.
      replace (SPD + Z.of_nat 112) with (SPD + 112) in DL9 by lia.
      assert (SC19 : rw_cells psegsS m9 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SC18| exact MU9| exact WM9|]. unfold noteW_GS, PDSL_STATICS. cbn.
        unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
      assert (SC29 : rw_cells psegsS m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SC28| exact MU9| exact WM9|]. unfold noteW_GS, PDSL_STATICS. cbn.
        unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
      assert (OUT9 : bytes_at psegsS m9 (A2 + 16) (to_bytes out)).
      { eapply bytes_at_transport; [exact OUT8| exact MU9|]. unfold noteW_GS. rewrite PA_fr_lib.to_bytes_length.
        cbn [disjoint_from fst snd]. unfold zlength in OLEN. unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *. unfold SPD in *. lia. }
      pose proof MC9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & _ & _ & _).
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ps1_s9 _ SPD (A1 + 16) (A2 + 16) (zlength out) m9 FR9 fc9);
        [ clear - Y11 Y14 AH; lia | clear - Y21 Y24 AH; lia | exact MEMI9 | rewrite s1_src_cell; exact SC19
        | rewrite s1_dst_cell; exact SC29 | exact SPR | lia | exact DL9 |].
      eapply ps1_keep.
      apply evt_done.
       
      destruct (proj1 (MemInvSc_NL librep hp F d9 st9 m9 _) MC9) as (LA9 & LBL9 & NL9 & LR9).
      pose proof NL9 as (_ & _ & _ & _ & SCR9 & HP9 & _).
      pose proof SCR9 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA9 & SCC9 & _ & _ & _).
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC9) as [_ SCC9']. cbn [cells_size csize Nat.add] in SCC9'.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC9') as [SD16' _]. cbn [cells_size csize Nat.add] in SD16'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SD16' by lia.
      lazymatch type of ELA9 with _ = _ ++ [_; _; (pp2, A2', ?t2); _] => set (T2S' := t2) in ELA9 end.
      assert (IN2L9 : In (pp2, A2', T2S') (ac_lb F ++ LA9 ++ LBL9)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; right; right; left; reflexivity. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN2L9) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
      assert (EA2 : A2' = A2).
      { pose proof (rw_cells_C8_eq1 _ _ _ _ SC29 SD16') as E. apply (f_equal bv_unsigned) in E.
        rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E.
        clear - E X1 X4 Y21 Y24 AH. rewrite !Z.mod_small in E by lia. lia. }
      subst A2'.
       
      assert (PR09 : presS F (winArmS F) m m9).
      { eapply PA_fr_lib.presS_trans; [exact PR08|]. eapply presS_mono1; [| exact PR89]. intros a X; left; exact X. }
      pose proof (exit_kitS_pres1 F _ m m9 PR09 XK) as XK9.
      assert (MF09 : mf (K + 1 + 1) d d9) by (eapply mf_trans; [exact MF08| exact MF89| lia| lia]).
      assert (TR9 : d_alloc_n d9 + GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { pose proof (mf_alloc_n _ _ _ MF09) as AN. unfold ARM_TICKS_MAX in RM2. unfold GzCloseM.GZCLOSE_TICKS_S in *.
        clear - AN RM2 KR. lia. }
      eapply implMD_bind.
      { assert (KDP : KEEP_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
        eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD frame7 d9 st9 m9 _ LA9 LBL9 K_ZBUF out (A2 + 16) (pp2, A2, T2S'));
          [ exact AOK | exact NL9 | exact LR9 | exact FRM9
          | rewrite FRS; unfold SPD, S_DS_FRAME in *; lia
          | unfold SPD, S_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold SPD in *; clear - KDP ALS; lia
          | exact DI9 | exact PC9
          | right; reflexivity
          | exact OBY
          | unfold zlength in *; clear - OLEN; lia
          | exact OUT9 | exact IN2L9
          | cbn [blk_addr blk_size fst snd]; lia
          | cbn [blk_addr blk_size fst snd]; unfold T2S' in *; unfold zlength in *; clear - OLEN; lia
          | vm_compute; reflexivity
          | exact FC9
          | exact (proj2 (proj2 XK9))
          | exact TR9 ]. }
      cbv beta. intros [] d10 st10 ms10 PO10.
      destruct PO10 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR10 & fc10 & m10 & c10 & -> & FC10
                        & MC10 & FRM10 & PR910 & DI10 & MF910).
      cbn [snd] in MC10, DI10, MF910.
      apply implMD_ret.
      rewrite (ret_pc_even S1P_RET_KEEP) by (unfold S1P_RET_KEEP; cbn; lia).
      unfold wz in *.
      eapply (ps1_s10 _ SPD 0 m10 FR10 fc10); [lia|].
      replace (if 0 =? 0 then 0 else 1) with (ZArmsD.rc_okZ 0) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done. rewrite s1_exit_depi.
       
      assert (FRM10s : rw_cells psegsS m10 SPD ([] ++ [CB 112 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ map C8 sv))
        by exact FRM10.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_; _; _] _) FRM10s) as [LB10 SV10]. cbn [cells_size csize Nat.add] in SV10.
      replace (SPD + Z.of_nat 232) with (SPD + S_DS_SAVES_OFF) in SV10 by (unfold S_DS_SAVES_OFF; lia).
      assert (LB10e : rw_cells psegsS m10 SPD ([] ++ [CB 112 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ []))
        by (cbn [app]; exact LB10).
      pose proof (rw_cells_merge psegsS m10 _ [] _ [] LB10e) as LB10'. cbn [app cells_size csize Nat.add] in LB10'.
      assert (PR010 : presS F (winArmS F) m m10).
      { eapply PA_fr_lib.presS_trans; [exact PR09|]. eapply presS_mono1; [| exact PR910]. intros a X; left; exact X. }
      assert (AF10 : arm_frame d d10).
      { pose proof (mf_trans _ _ _ _ _ (mf_trans _ _ _ _ _ MF08 MF89 ltac:(lia) ltac:(lia)) MF910 ltac:(lia)
                      ltac:(first [ (vm_compute; discriminate) | (unfold GzCloseM.GZCLOSE_TICKS_S; lia) | lia ])) as MF010.
        eapply mf_arm_frame; [exact MF010|].
        first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia)
              | (unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia)
              | (match goal with |- ?G => idtac "AF10:" G end; fail 1) ]. }
      unfold arm_postS. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC10|].
      split; [unfold ZArmsD.rc_okZ; cbv [Z_OK DSL_OK]; cbn; lia|].
      split; [exists c10; exact MC10|].
      split; [exact SV10|].
      split; [exact LB10'|].
      split; [exact PR010|].
      exact AF10.
  Qed.

  

  Lemma join1 : forall (F : actxS) (d : DS) (st : PState) (m : mem) (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32)
      (inb : list Z) (dl src : Z) (dJ : DS) (cJ : vmc) (mJ : mem)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> arm_room d -> length sv = 13%nat -> frm0 fc ->
    MemInvSc librep hp F dJ st mJ cJ -> dinv dJ -> mf 0 d dJ -> d_pc dJ <= d_fe dJ ->
    presS F (winVS F) m mJ -> ExitKitP.exit_kitP m ->
    rw_cells psegsS mJ (ac_sp F - S_DS_FRAME) (CB 232 loc :: map C8 sv) ->
    0 <= src < 2^64 -> rw_cells psegsS mJ (PDSL_STATICS + 8) [C8 (Z_to_bv 64 src)] -> bytes_at psegsS mJ src (to_bytes inb) ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dl <= 16384 ->
    implM psegsS (k1S inb (zlength inb) dl dJ) st (arm_postS librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (zlength inb)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 dl) x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S1P_JOIN) fc None mJ (seg_rom psegsS)).
  Proof using FLAG HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM LR_ZTINV NOTE REPORT TW ZC.
    intros F d st m sv loc FR fc inb dl src dJ cJ mJ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM LSV FC MCJ DIJ MF0J PCJ PRJ XK FRMJ SRCR SRCJ INBJ IBY ILEN DLR.
    pose proof MCJ as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    set (n := zlength inb) in *.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [SCI SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2) as [SCO _]. cbn [cells_size csize Nat.add] in SCO.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SCO by lia.
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y11 & Y12 & Y13 & Y14 & Y15). cbn in Y11, Y12, Y13, Y14, Y15.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (Y21 & Y22 & Y23 & Y24 & Y25). cbn in Y21, Y22, Y23, Y24, Y25.
    assert (ESRC : src = A1 + 16).
    { pose proof (rw_cells_C8_eq1 _ _ _ _ SRCJ SCI) as E. apply (f_equal bv_unsigned) in E.
      rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E.
      rewrite !Z.mod_small in E by lia. exact E. }
    subst src.
     
    pose proof (PA_lib.u8_pre_ofA hp F dJ st mJ cJ LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (EJ1 & EJ2 & EJrest).
    set (P := to_bytes (d_prog dJ)) in *.
    assert (PB : u8ro psegsS mJ (mv_prog cJ) P) by (rewrite EJ1; exact PAY).
    assert (PCFE : mv_pc cJ <= mv_frame_end cJ) by (destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X).
     
    unfold k1S.
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
    destruct (choice_sim1 (ac_pay F) (ac_cfg F) dJ cJ 11%N REL WF eq_refl) as (CHV & RC & WC & KC & PSC & EPC).
    fold P in CHV. rewrite (s1_u8_val0 cJ P) in CHV. rewrite (s1_u8_pc0 cJ PCFE) in RC.
    set (cC := set_pc cJ (S_A03_rows.s3_pc cJ 1)) in *.
    set (dC := snd (choiceD 11 dJ)) in *.
    set (lv := fst (choiceD 11 dJ)) in *.
    assert (PRC : u8_pre (ac_sp F + S_V_OFF) cC P) by (subst cC; apply s1_pre_next; [lia| exact PRE]).
    pose proof RC as (_ & _ & EPCC & _ & EFEC & _).
    assert (PCC : d_pc dC <= d_fe dC) by (rewrite <- EPCC, <- EFEC; destruct PRC as (_ & _ & _ & _ & _ & X & _); exact X).
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC RC WC) as (KF & RF & WFF & KCF). rewrite EPC in KF, RF. fold P in KF, RF.
    assert (FOKC : flag_ok cC).
    { pose proof RC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      pose proof (vw_bits _ WC) as RB. pose proof (vw_nbits _ WC) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
    pose proof (PA_model.flagD_mf dC PCC) as MFCF. pose proof (PA_model.flagD_dinv dC) as DIF.
    destruct (PA_model.flagD dC) as [f2 dF] eqn:EFF. cbn [fst snd] in KF, RF, WFF, KCF, MFCF, DIF |- *.
    set (cF := flag_vmc cC P) in *.
     
     
    pose proof (rw_cells_split_CB psegsS mJ SPD [] 232 loc (map C8 sv) [112; 8; 112]%nat FRMJ ltac:(reflexivity)) as FS.
    cbn [mk_CB_cells app] in FS.
    lazymatch type of FS with rw_cells _ _ _ (CB 112 ?b1 :: CB 8 ?b2 :: CB 112 ?b3 :: _) =>
      set (lo1 := b1) in FS; set (sl := b2) in FS; set (hi1 := b3) in FS end.
    pose proof (rw_cells_cb8_c8_1 mJ SPD [CB 112 lo1] sl (CB 112 hi1 :: map C8 sv) FS) as FS'. cbn [app] in FS'. clear FS.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FS') as [FLO FR1]. cbn [cells_size csize Nat.add] in FR1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR1) as [FSL FHI]. cbn [cells_size csize Nat.add] in FHI.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FHI) as [FHB FSV]. cbn [cells_size csize Nat.add] in FSV.
    clear FS' FR1 FHI.
    replace (SPD + Z.of_nat 112) with (SPD + 112) in FSL by lia.
    assert (IMGH : AddrPS.img_hi < 2^40) by (vm_compute; reflexivity).
    apply PA_fr_lib.implM_prefix'.
    eapply (ps1_s5 _ SPD (ac_sp F + S_V_OFF) dl cJ P (Z_to_bv 64 (bytes_le_to_Z sl)) mJ FR fc).
    all: first [ exact FSL | exact V | exact PB | exact MEMI | exact PRE
               | (unfold SPD, S_DS_FRAME, ARM_STACK_S in *; clear - IMGH ALO ALS AL; lia)
               | (unfold SPD, S_DS_FRAME, S_TR_FRAME in *; clear - AAB AB47; lia)
               | (unfold SPD, S_DS_FRAME, S_V_OFF in *; lia)
               | (rewrite EJ1, EJ2; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; clear - PTOP ALO ALS AL; lia)
               | idtac ].
    intros m5 z10 z11 z12 SL5 V5 PB5 MI5 MU5 WM5.
    eapply evt_cut.
    { eapply (FLAG SPD (ac_sp F + S_V_OFF) cC P m5 FR fc); [exact V5| exact PB5| exact MI5| exact PRC| exact FOKC]. }
    cbv beta. intros ms6 (r1 & r11 & r12 & r13 & r14 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6).
    rewrite (ret_pc_even S1P_RET_FLAG2) by (unfold S1P_RET_FLAG2; cbn; lia).
    rewrite <- KF.
     
    assert (SCI6 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SCI| exact MU5| exact WM5|]| exact MU6| exact WM6|];
        cbn [disjoint_from cells_size csize]; unfold S_V_OFF, PDSL_STATICS in *; unfold SPD in *; clear - ALO ALS AL;
        unfold S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (SCO6 : rw_cells psegsS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SCO| exact MU5| exact WM5|]| exact MU6| exact WM6|];
        cbn [disjoint_from cells_size csize]; unfold S_V_OFF, PDSL_STATICS in *; unfold SPD in *; clear - ALO ALS AL;
        unfold S_DS_FRAME, ARM_STACK_S in *; lia. }
     
    assert (MU56 : munch [(SPD + 112, SPD + 120); (ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24);
                          (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] mJ m6).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU5]| eapply munch_weaken; [| exact MU6]];
        unfold sub_fp; cbn [outside]; clear; intros; lia. }
    assert (WM56 : wmono psegsS mJ m6) by (eapply wmono_trans; [exact WM5| exact WM6]).
    assert (SL6 : rw_cells psegsS m6 (SPD + 112) [C8 (Z_to_bv 64 dl)]).
    { eapply rw_cells_transport; [exact SL5| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize].
      unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia. }
    assert (STF : stk psegsS m6 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS mJ (ac_lo F) (SPD + 112) (ac_sp F) ST ltac:(unfold SPD, ARM_STACK_S, S_DS_FRAME in *; lia)) as [SL SR].
      destruct (stk_split psegsS mJ (SPD + 112) (SPD + 120) (ac_sp F) SR ltac:(unfold SPD, S_DS_FRAME in *; lia)) as [_ SR2].
      assert (S1 : stk psegsS m6 (ac_lo F) (SPD + 112)).
      { eapply stk_transport_disjoint; [exact SL| exact MU56| exact WM56|]. cbn. unfold S_V_OFF in *. unfold SPD in *.
        unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
      assert (S2 : stk psegsS m6 (SPD + 112) (SPD + 120)).
      { pose proof (stk_of_rw_cells psegsS m6 _ _ SL6) as X.
        assert (E8 : SPD + 112 + Z.of_nat (cells_size [C8 (Z_to_bv 64 dl)]) = SPD + 120) by (cbn; lia).
        rewrite E8 in X. exact X. }
      assert (S3 : stk psegsS m6 (SPD + 120) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SR2| exact MU56| exact WM56|]. cbn. unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia. }
      eapply (stk_merge psegsS m6 _ (SPD + 112)); [exact S1| |unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (stk_merge psegsS m6 _ (SPD + 120)); [exact S2| exact S3| unfold SPD, S_DS_FRAME in *; lia]. }
    assert (MFJC : mf 0 dJ dC) by (apply PA_model.prstep_mf; [exact PSC| exact PCJ]).
    assert (MFJF : mf 0 dJ dF) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MFJC| exact MFCF| lia| lia]).
    assert (DSTF : d_steps dF = d_steps dJ)
      by exact (af_steps _ _ (mf_arm_frame 0 dJ dF MFJF ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (KJF : PA_model.dkeep dJ dF) by (eapply PA_model.dkeep_trans; [exact KC| exact KCF]).
    pose proof KJF as (EFP & EFC & EFF' & EFH & EFT & EFA & EFB & EFS & EFN & EFOB & EFOW & EFDG & EFTE).
    assert (EHVF : mv_h cF = mv_h cJ) by (subst cF cC; unfold flag_vmc; vmcbn; reflexivity).
    assert (EARF : mv_arena cF = mv_arena cJ) by (subst cF cC; unfold flag_vmc; vmcbn; reflexivity).
    assert (MCF : MemInvSc librep hp F dF st m6 cF).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dJ dF st mJ m6 _ cJ cF AOK MCJ MU56 WM56);
        try first [exact MI6| exact STF| exact V6| exact RF| exact WFF| exact EARF| exact EHVF| exact EFA| exact EFH| exact EFT| exact EFB
                  | exact EFP| exact EFC| exact EFS| exact EFN| exact DSTF| (rewrite DSTF; apply Z.le_refl)].
      unfold PA_fr_lib.wbelow.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|]).
      apply Forall_nil. }
     
     
    destruct (zc_minvcS.zc_preS librep hp F dF st m6 cF AOK MCF)
      as (LAF & LBLF & NLF & LRF & HPF & AEFF & ERRF & C6BF & AUXF & MEMIF & STKF & ALOF & ZSTKF & SPABF & AB47F & SP16F
          & SCHF & ALNF & CFGF & URF).
     
    pose proof NLF as (VF & RFF & WF6 & CHF & SCRF & HPF' & C6BF' & AEFF' & SOF & PAYF & CFGF' & IBF1 & IBF2 & IBF3 & ERRF' & UPF & URF'
                       & SYSF & SBF & MEMIF' & STF' & AUXF' & GZF).
    pose proof SCRF as (TF1 & TF2 & TF3 & TF4 & LA0F & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELAF & SCCF & JF1 & JF2 & JF3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCCF) as [SCIF SCCF2]. cbn [cells_size csize Nat.add] in SCCF2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCCF2) as [SCOF _]. cbn [cells_size csize Nat.add] in SCOF.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SCOF by lia. clear SCCF2.
    assert (INF1 : In (q1, B1, 8208) (ac_lb F ++ LAF ++ LBLF)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELAF; apply in_or_app; right; right; right; right; left; reflexivity. }
    assert (INF2 : In (q2, B2, 16400) (ac_lb F ++ LAF ++ LBLF)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELAF; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF1) as (W11 & W12 & W13 & W14 & W15). cbn in W11, W12, W13, W14, W15.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF2) as (W21 & W22 & W23 & W24 & W25). cbn in W21, W22, W23, W24, W25.
    assert (EB1 : B1 = A1).
    { pose proof (rw_cells_C8_eq1 _ _ _ _ SCIF SCI6) as E. apply (f_equal bv_unsigned) in E.
      rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E.
      clear - E W11 W14 Y11 Y14 AH. rewrite !Z.mod_small in E by lia. lia. }
    assert (EB2 : B2 = A2).
    { pose proof (rw_cells_C8_eq1 _ _ _ _ SCOF SCO6) as E. apply (f_equal bv_unsigned) in E.
      rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E.
      clear - E W21 W24 Y21 Y24 AH. rewrite !Z.mod_small in E by lia. lia. }
    subst B1 B2.
     
    assert (INB6 : bytes_at psegsS m6 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact INBJ| exact MU56|]. rewrite PA_fr_lib.to_bytes_length.
      cbn [disjoint_from fst snd]. unfold S_V_OFF in *. unfold SPD, n in *. clear - Y11 Y14 AH ALO ALS AL ILEN.
      unfold S_DS_FRAME, ARM_STACK_S in *. unfold zlength in ILEN. pose proof (Nat2Z.is_nonneg (length inb)). lia. }
    pose proof (rw_cells_split_CB psegsS m6 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; (16384 - Z.to_nat dl)%nat] JF2) as JS0.
    assert (SUMN : sum_nat [Z.to_nat dl; (16384 - Z.to_nat dl)%nat] = 16384%nat).
    { cbn [sum_nat]. rewrite Nat.add_0_r, Nat.add_comm. apply Nat.sub_add.
      rewrite <- zc_minvcS.n16384S. apply Z2Nat.inj_le; clear - DLR; lia. }
    specialize (JS0 SUMN). clear SUMN.
    cbn [mk_CB_cells app] in JS0.
    lazymatch type of JS0 with rw_cells _ _ _ (CB _ ?b1 :: CB _ ?b2 :: _) => set (jd := b1) in JS0; set (jr := b2) in JS0 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) JS0) as [JD _].
     
    assert (USPD : bv_unsigned (Z_to_bv 64 SPD) = SPD).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_small.
      unfold SPD in *. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. clear - ALO ALS AL AAB AB47. lia. }
    destruct (zc_minvcS.scr_apartS st (ac_lb F) LAF LBLF LA0F m6 (q4, B4, 32784) (q3, B3, 32784) (q2, A2, 16400) (q1, A1, 8208) HPF ELAF)
      as [APART12 _]. cbn [blk_addr blk_size fst snd] in APART12.
    pose proof (zlength_nonneg inb) as LNN.
    assert (ALN0 : 0 <= d_alloc_n dF) by (clear - ALNF; lia).
    assert (SLOT8 : (SPD + 112) mod 8 = 0) by (clear - SP16F; Z.div_mod_to_equations; lia).
    assert (TKS : d_alloc_n dF + zc_libDPS.ZC_TICKS < 2^31).
    { unfold zc_libDPS.ZC_TICKS. pose proof (mf_alloc_n _ _ _ MF0J) as X1. pose proof (mf_alloc_n _ _ _ MFJF) as X2.
      unfold ARM_TICKS_MAX in RM2. clear - X1 X2 RM2 ALNF. lia. }
    eapply (ps1_s6 _ SPD (Z.b2z f2) (A1 + 16) (A2 + 16) m6 FR fc);
      [ destruct f2; cbn; lia | clear - Y11 Y14 AH; lia | clear - Y21 Y24 AH; lia | exact MI6
      | rewrite s1_src_cell; exact SCI6 | rewrite s1_dst_cell; exact SCO6 | | ].
    -  
      intros FL0. destruct f2; [cbn in FL0; lia|]. apply evt_done. cbv iota.
       
      eapply implMD_bind.
      { eapply (@zc_libDPS.zc_compress _ ZC dF st (ac_lb F ++ LAF ++ LBLF) m6
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc
                  (ac_lo F) (ac_ab F) (A2 + 16) (SPD + 112) (A1 + 16) dl inb jd (Z_to_bv 64 (DslZlibS.zt_errno (d_t dF)))).
        all: rewrite ?USPD.
        all: try first [ exact HPF | exact AEFF | exact ERRF | exact C6BF | exact AUXF | exact MEMIF | exact STKF | exact ALOF
                       | exact SPABF | exact AB47F | exact SP16F | exact FC | exact SCHF | exact CFGF | exact INB6 | exact IBY | exact JD
                       | exact SL6 | exact URF | exact TKS | exact ALN0 | exact SLOT8 | reflexivity
                       | (unfold zc_libDPS.ZC_STACK_S; exact ZSTKF)
                       | (unfold S1P_RET_C; cbn; reflexivity) ].
        all: try (lazymatch goal with |- rclient_range _ _ _ _ => idtac end;
                  unfold rclient_range;
                  first [ (left; clear - SP16F; lia)
                        | (right; right; exists (q1, A1, 8208); split; [exact INF1| cbn [blk_addr blk_size fst snd];
                           unfold n in ILEN; clear - ILEN LNN; lia])
                        | (right; right; exists (q2, A2, 16400); split; [exact INF2| cbn [blk_addr blk_size fst snd];
                           clear - DLR; lia]) ]).
        all: first [ (unfold SPD, n in *; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                      clear - Y11 Y14 Y15 Y21 Y24 Y25 AH ALO ALS AL AAB AB47 SPABF DLR ILEN LNN APART12; lia)
                   | (idtac "UNSOLVED-ZC"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros [[rcz out] dlen'] d7 st7 ms7 PO7. cbv iota in PO7.
      destruct PO7 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR7 & fc7 & m7 & junk7 & -> & FC7
                       & HP7 & BRK7 & SO7 & ED7 & EE7 & TK7 & AEF7 & MEMI7 & STK7 & ERR7 & AUX7 & OL7 & OB7 & DST7 & DLC7 & _ & PR67
                       & RCR & EDL & _).
      rewrite USPD in STK7, PR67.
      rewrite (ret_pc_even S1P_RET_C) by (unfold S1P_RET_C; cbn; lia).
      assert (KS7 : (length out + Z.to_nat (dl - zlength out))%nat = Z.to_nat dl) by (unfold zlength in *; clear - OL7; lia).
      assert (ZCC : MemInvSc librep hp F d7 st7 m7 cF /\ presS F (winArmS F) m6 m7).
      { eapply (zc_minvcS.zc_closeS librep hp LR_FRAME_S LR_TSYS F dF d7 st st7 m6 m7 cF LAF LBLF
                  (DslZlibS.zt_errno (d_t d7)) (d_alloc_n d7) dl (SPD + 112) 0 (length out) (Z.to_nat (dl - zlength out))
                  (to_bytes out) junk7 LA0F q1 q2 q3 q4 A1 A2 B3 B4 (Z_to_bv 64 dlen') (Z_to_bv 64 0));
        [ exact AOK | exact NLF | exact LRF | exact ELAF | clear - DLR; lia | unfold SPD; lia
        | unfold SPD, S_DS_SAVES_OFF; lia | left; reflexivity
        | exact PR67 | exact HP7 | exact BRK7 | exact SO7 | exact ED7
        | unfold zc_libDPS.ZC_TICKS in *; clear - TK7 TKS ALN0; lia
        | exact AEF7 | exact MEMI7 | exact STK7 | exact ERR7 | exact AUX7 | exact DST7 | exact KS7
        | exact DLC7 | intros X; exfalso; apply X; reflexivity
        | destruct EE7 as [EJ|EJ]; rewrite EJ; [exact (ztr01 _ _ _ _ _ LRF) | unfold DslZlibS.ENOMEM; lia] ]. }
      destruct ZCC as [MC7 PR7].
      subst dlen'.
       
      assert (PCF : d_pc dF <= d_fe dF)
        by (pose proof (mf_pc _ _ _ MFJF) as X1; pose proof (mf_fe _ _ _ MFJF) as X2; clear - X1 X2 PCJ; lia).
      unfold zc_libDPS.ZC_TICKS in TK7, TKS.
      assert (MFF7 : mf 5 dF d7) by (rewrite ED7; apply mf_zc1; [exact PCF| clear - TK7; lia]).
      assert (DIF7 : dinv dF) by exact (DIF (PA_model.prstep_dinv _ _ PSC PCJ DIJ)).
      assert (DI7 : dinv d7).
      { rewrite ED7. apply dinv_sd_alloc_n1; [apply S_A18_H.dinv_sd_t18; exact DIF7| clear - TK7 TKS ALN0; lia| cbn; clear - TK7; lia]. }
      assert (MF07 : mf 5 d d7).
      { replace 5 with ((0 + 0) + 5) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF0J| exact MFJF| lia| lia]| exact MFF7| lia| lia]. }
       
      assert (NXF : forall a, (SPD <= a < SPD + 112 \/ SPD + 120 <= a < SPD + 336) ->
                              ~ zc_libDPS.zcX (A2 + 16) dl (SPD + 112) 0 a).
      { intros a Ha X. unfold zc_libDPS.zcX, PAEF_BLOCK in X. unfold SPD in *. unfold S_DS_FRAME, ARM_STACK_S in *.
        destruct X as [X|[X|[X|X]]];
          [clear - X Ha Y24 ALO ALS DLR; lia| clear - X Ha; lia| clear - X; lia| clear - X Ha AL ALO ALS; lia]. }
      assert (NXS : forall a, PDSL_STATICS + 8 <= a < PDSL_STATICS + 24 -> ~ zc_libDPS.zcX (A2 + 16) dl (SPD + 112) 0 a).
      { intros a Ha X. pose proof s1_statics_img as (I1 & I2 & I3). pose proof s1_img_hi as IH.
        unfold zc_libDPS.zcX in X. destruct X as [X|[X|[X|X]]].
        - clear - X Ha I1 I2 Y21 Y24 Y25 DLR. lia.
        - unfold SPD in X. unfold S_DS_FRAME, ARM_STACK_S in *. clear - X Ha I2 IH ALO ALS AL. lia.
        - clear - X; lia.
        - clear - X Ha I3; lia. }
      assert (FHB' : rw_cells psegsS mJ (SPD + 120) [CB 112 hi1]).
      { match type of FHB with rw_cells _ _ ?A _ => replace (SPD + 120) with A by lia; exact FHB end. }
      assert (FSV' : rw_cells psegsS mJ (SPD + 232) (map C8 sv)).
      { match type of FSV with rw_cells _ _ ?A _ => replace (SPD + 232) with A by lia; exact FSV end. }
      assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_1, LSV; reflexivity).
      assert (LO7 : rw_cells psegsS m7 SPD [CB 112 lo1]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FLO| exact MU56| exact WM56|]. cbn [disjoint_from cells_size csize].
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. cbn [cells_size csize] in Ha. lia. }
      assert (HI7 : rw_cells psegsS m7 (SPD + 120) [CB 112 hi1]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FHB'| exact MU56| exact WM56|]. cbn [disjoint_from cells_size csize].
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. cbn [cells_size csize] in Ha. lia. }
      assert (SV7 : rw_cells psegsS m7 (SPD + 232) (map C8 sv)).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FSV'| exact MU56| exact WM56|]. cbn [disjoint_from]. rewrite CSV.
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. rewrite CSV in Ha. lia. }
      assert (FRM7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME)
                       (CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv)).
      { change (CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv)
          with ([CB 112 lo1] ++ [C8 (Z_to_bv 64 (zlength out))] ++ [CB 112 hi1] ++ map C8 sv).
        fold SPD.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO7|]. cbn [cells_size csize]. change (Z.of_nat 112) with 112.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DLC7|]. cbn [cells_size csize]. change (Z.of_nat 8) with 8.
        replace (SPD + 112 + 8) with (SPD + 120) by lia.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HI7|]. cbn [cells_size csize]. change (Z.of_nat 112) with 112.
        replace (SPD + 120 + 112) with (SPD + 232) by lia. exact SV7. }
       
      assert (SC17 : rw_cells psegsS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| exact SCI6| |].
        - eapply zc_minvcS.rclient_range_subS; [apply s1_statics_rclient| lia| cbn [cells_size csize]; lia].
        - intros a Ha. apply NXS. cbn [cells_size csize] in Ha. lia. }
      assert (SC27 : rw_cells psegsS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| exact SCO6| |].
        - eapply zc_minvcS.rclient_range_subS; [apply s1_statics_rclient| lia| cbn [cells_size csize]; lia].
        - intros a Ha. apply NXS. cbn [cells_size csize] in Ha. lia. }
      assert (OUT7 : bytes_at psegsS m7 (A2 + 16) (to_bytes out)).
      { pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DST7) as [D1 _].
        pose proof (rw_cells_bytes_at _ _ _ _ D1) as X. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF1) as RB1. cbn [blk_addr blk_size fst snd] in RB1.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF2) as RB2. cbn [blk_addr blk_size fst snd] in RB2.
       
      assert (PRJ6 : presS F (winArmS F) mJ m6).
      { eapply presS_munch1; [exact MU56| exact WM56|]. intros a Ha HC. cbn [outside].
        unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
        - unfold winArmS, winVS, winDS in H2. unfold SPD, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *.
          repeat split; intros X; apply H2; first [ (left; lia) | (right; lia) ].
        - destruct HC as (b & Hb & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
          assert (AL2 : a < ac_lo F) by (clear - Hr Q4 ALO; lia).
          unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. clear - AL2 ALS. repeat split; intros X; lia.
        - assert (AL3 : a < ac_lo F) by (clear - HC AL ALO; lia).
          unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. clear - AL3 ALS. repeat split; intros X; lia. }
      assert (PR07 : presS F (winArmS F) m m7).
      { eapply PA_fr_lib.presS_trans; [eapply presS_mono1; [| exact PRJ]; intros a X; left; exact X|].
        eapply PA_fr_lib.presS_trans; [exact PRJ6| exact PR7]. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply ps1_s7c. apply evt_done.
      match goal with |- implM _ _ _ ?Q ?ms =>
        change (implM psegsS (k2S Z_DEFAULT_COMPRESSION n rcz out (zlength out) d7) st7 Q ms) end.
      eapply (tail1 F d m sv lo1 hi1 d7 st7 m7 cF Z_DEFAULT_COMPRESSION n rcz A1 A2 5 out FR7 fc7);
        [ exact AOK | exact ROOM | exact LSV | exact FC7 | exact MC7 | exact DI7 | exact MF07 | lia
        | exact PR07 | exact XK | exact FRM7 | exact SC17 | exact SC27 | exact RB1 | exact RB2 | exact OUT7 | exact OB7
        | clear - OL7 DLR; lia | exact RCR | unfold Z_DEFAULT_COMPRESSION; lia | unfold n in *; clear - ILEN LNN; lia ].
    -  
      intros FL1. destruct f2; [| cbn in FL1; lia]. apply evt_done. cbv iota.
       
      assert (ELV : -1 + Z.of_N lv = S_A03_rows.s3_byte cJ P 0 mod 11 - 1).
      { rewrite CHV. apply s1_lvl_eq. apply s1_byte_range. }
      assert (LVR2 : -1 <= S_A03_rows.s3_byte cJ P 0 mod 11 - 1 <= 9).
      { pose proof (Z.mod_pos_bound (S_A03_rows.s3_byte cJ P 0) 11 ltac:(lia)) as X. clear - X. lia. }
      rewrite ELV.
       
      eapply implMD_bind.
      { eapply (@zc_libDPS.zc_compress2 _ ZC dF st (ac_lb F ++ LAF ++ LBLF) m6
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc
                  (ac_lo F) (ac_ab F) (A2 + 16) (SPD + 112) (A1 + 16) dl (S_A03_rows.s3_byte cJ P 0 mod 11 - 1) inb jd (Z_to_bv 64 (DslZlibS.zt_errno (d_t dF)))).
        all: rewrite ?USPD.
        all: try first [ exact HPF | exact AEFF | exact ERRF | exact C6BF | exact AUXF | exact MEMIF | exact STKF | exact ALOF
                       | exact SPABF | exact AB47F | exact SP16F | exact FC | exact SCHF | exact CFGF | exact INB6 | exact IBY | exact JD
                       | exact SL6 | exact URF | exact TKS | exact ALN0 | exact SLOT8 | exact LVR2 | reflexivity
                       | (unfold zc_libDPS.ZC_STACK_S; exact ZSTKF)
                       | (unfold S1P_RET_C2; cbn; reflexivity) ].
        all: try (lazymatch goal with |- rclient_range _ _ _ _ => idtac end;
                  unfold rclient_range;
                  first [ (left; clear - SP16F; lia)
                        | (right; right; exists (q1, A1, 8208); split; [exact INF1| cbn [blk_addr blk_size fst snd];
                           unfold n in ILEN; clear - ILEN LNN; lia])
                        | (right; right; exists (q2, A2, 16400); split; [exact INF2| cbn [blk_addr blk_size fst snd];
                           clear - DLR; lia]) ]).
        all: first [ (unfold SPD, n in *; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *;
                      clear - Y11 Y14 Y15 Y21 Y24 Y25 AH ALO ALS AL AAB AB47 SPABF DLR ILEN LNN APART12; lia)
                   | (idtac "UNSOLVED-ZC"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros [[rcz out] dlen'] d7 st7 ms7 PO7. cbv iota in PO7.
      destruct PO7 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR7 & fc7 & m7 & junk7 & -> & FC7
                       & HP7 & BRK7 & SO7 & ED7 & EE7 & TK7 & AEF7 & MEMI7 & STK7 & ERR7 & AUX7 & OL7 & OB7 & DST7 & DLC7 & _ & PR67
                       & RCR & EDL & _).
      rewrite USPD in STK7, PR67.
      rewrite (ret_pc_even S1P_RET_C2) by (unfold S1P_RET_C2; cbn; lia).
      assert (KS7 : (length out + Z.to_nat (dl - zlength out))%nat = Z.to_nat dl) by (unfold zlength in *; clear - OL7; lia).
      assert (ZCC : MemInvSc librep hp F d7 st7 m7 cF /\ presS F (winArmS F) m6 m7).
      { eapply (zc_minvcS.zc_closeS librep hp LR_FRAME_S LR_TSYS F dF d7 st st7 m6 m7 cF LAF LBLF
                  (DslZlibS.zt_errno (d_t d7)) (d_alloc_n d7) dl (SPD + 112) 0 (length out) (Z.to_nat (dl - zlength out))
                  (to_bytes out) junk7 LA0F q1 q2 q3 q4 A1 A2 B3 B4 (Z_to_bv 64 dlen') (Z_to_bv 64 0));
        [ exact AOK | exact NLF | exact LRF | exact ELAF | clear - DLR; lia | unfold SPD; lia
        | unfold SPD, S_DS_SAVES_OFF; lia | left; reflexivity
        | exact PR67 | exact HP7 | exact BRK7 | exact SO7 | exact ED7
        | unfold zc_libDPS.ZC_TICKS in *; clear - TK7 TKS ALN0; lia
        | exact AEF7 | exact MEMI7 | exact STK7 | exact ERR7 | exact AUX7 | exact DST7 | exact KS7
        | exact DLC7 | intros X; exfalso; apply X; reflexivity
        | destruct EE7 as [EJ|EJ]; rewrite EJ; [exact (ztr01 _ _ _ _ _ LRF) | unfold DslZlibS.ENOMEM; lia] ]. }
      destruct ZCC as [MC7 PR7].
      subst dlen'.
       
      assert (PCF : d_pc dF <= d_fe dF)
        by (pose proof (mf_pc _ _ _ MFJF) as X1; pose proof (mf_fe _ _ _ MFJF) as X2; clear - X1 X2 PCJ; lia).
      unfold zc_libDPS.ZC_TICKS in TK7, TKS.
      assert (MFF7 : mf 5 dF d7) by (rewrite ED7; apply mf_zc1; [exact PCF| clear - TK7; lia]).
      assert (DIF7 : dinv dF) by exact (DIF (PA_model.prstep_dinv _ _ PSC PCJ DIJ)).
      assert (DI7 : dinv d7).
      { rewrite ED7. apply dinv_sd_alloc_n1; [apply S_A18_H.dinv_sd_t18; exact DIF7| clear - TK7 TKS ALN0; lia| cbn; clear - TK7; lia]. }
      assert (MF07 : mf 5 d d7).
      { replace 5 with ((0 + 0) + 5) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF0J| exact MFJF| lia| lia]| exact MFF7| lia| lia]. }
       
      assert (NXF : forall a, (SPD <= a < SPD + 112 \/ SPD + 120 <= a < SPD + 336) ->
                              ~ zc_libDPS.zcX (A2 + 16) dl (SPD + 112) 0 a).
      { intros a Ha X. unfold zc_libDPS.zcX, PAEF_BLOCK in X. unfold SPD in *. unfold S_DS_FRAME, ARM_STACK_S in *.
        destruct X as [X|[X|[X|X]]];
          [clear - X Ha Y24 ALO ALS DLR; lia| clear - X Ha; lia| clear - X; lia| clear - X Ha AL ALO ALS; lia]. }
      assert (NXS : forall a, PDSL_STATICS + 8 <= a < PDSL_STATICS + 24 -> ~ zc_libDPS.zcX (A2 + 16) dl (SPD + 112) 0 a).
      { intros a Ha X. pose proof s1_statics_img as (I1 & I2 & I3). pose proof s1_img_hi as IH.
        unfold zc_libDPS.zcX in X. destruct X as [X|[X|[X|X]]].
        - clear - X Ha I1 I2 Y21 Y24 Y25 DLR. lia.
        - unfold SPD in X. unfold S_DS_FRAME, ARM_STACK_S in *. clear - X Ha I2 IH ALO ALS AL. lia.
        - clear - X; lia.
        - clear - X Ha I3; lia. }
      assert (FHB' : rw_cells psegsS mJ (SPD + 120) [CB 112 hi1]).
      { match type of FHB with rw_cells _ _ ?A _ => replace (SPD + 120) with A by lia; exact FHB end. }
      assert (FSV' : rw_cells psegsS mJ (SPD + 232) (map C8 sv)).
      { match type of FSV with rw_cells _ _ ?A _ => replace (SPD + 232) with A by lia; exact FSV end. }
      assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_1, LSV; reflexivity).
      assert (LO7 : rw_cells psegsS m7 SPD [CB 112 lo1]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FLO| exact MU56| exact WM56|]. cbn [disjoint_from cells_size csize].
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. cbn [cells_size csize] in Ha. lia. }
      assert (HI7 : rw_cells psegsS m7 (SPD + 120) [CB 112 hi1]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FHB'| exact MU56| exact WM56|]. cbn [disjoint_from cells_size csize].
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. cbn [cells_size csize] in Ha. lia. }
      assert (SV7 : rw_cells psegsS m7 (SPD + 232) (map C8 sv)).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| | |].
        - eapply rw_cells_transport; [exact FSV'| exact MU56| exact WM56|]. cbn [disjoint_from]. rewrite CSV.
          unfold S_V_OFF in *. unfold SPD in *. unfold S_DS_FRAME in *. lia.
        - unfold rclient_range; left; lia.
        - intros a Ha. apply NXF. rewrite CSV in Ha. lia. }
      assert (FRM7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME)
                       (CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv)).
      { change (CB 112 lo1 :: C8 (Z_to_bv 64 (zlength out)) :: CB 112 hi1 :: map C8 sv)
          with ([CB 112 lo1] ++ [C8 (Z_to_bv 64 (zlength out))] ++ [CB 112 hi1] ++ map C8 sv).
        fold SPD.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LO7|]. cbn [cells_size csize]. change (Z.of_nat 112) with 112.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact DLC7|]. cbn [cells_size csize]. change (Z.of_nat 8) with 8.
        replace (SPD + 112 + 8) with (SPD + 120) by lia.
        apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HI7|]. cbn [cells_size csize]. change (Z.of_nat 112) with 112.
        replace (SPD + 120 + 112) with (SPD + 232) by lia. exact SV7. }
       
      assert (SC17 : rw_cells psegsS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| exact SCI6| |].
        - eapply zc_minvcS.rclient_range_subS; [apply s1_statics_rclient| lia| cbn [cells_size csize]; lia].
        - intros a Ha. apply NXS. cbn [cells_size csize] in Ha. lia. }
      assert (SC27 : rw_cells psegsS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply PSpPres.rpres_rw_cells; [exact PR67| exact SCO6| |].
        - eapply zc_minvcS.rclient_range_subS; [apply s1_statics_rclient| lia| cbn [cells_size csize]; lia].
        - intros a Ha. apply NXS. cbn [cells_size csize] in Ha. lia. }
      assert (OUT7 : bytes_at psegsS m7 (A2 + 16) (to_bytes out)).
      { pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) DST7) as [D1 _].
        pose proof (rw_cells_bytes_at _ _ _ _ D1) as X. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF1) as RB1. cbn [blk_addr blk_size fst snd] in RB1.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPF INF2) as RB2. cbn [blk_addr blk_size fst snd] in RB2.
       
      assert (PRJ6 : presS F (winArmS F) mJ m6).
      { eapply presS_munch1; [exact MU56| exact WM56|]. intros a Ha HC. cbn [outside].
        unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
        - unfold winArmS, winVS, winDS in H2. unfold SPD, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *.
          repeat split; intros X; apply H2; first [ (left; lia) | (right; lia) ].
        - destruct HC as (b & Hb & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
          assert (AL2 : a < ac_lo F) by (clear - Hr Q4 ALO; lia).
          unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. clear - AL2 ALS. repeat split; intros X; lia.
        - assert (AL3 : a < ac_lo F) by (clear - HC AL ALO; lia).
          unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. clear - AL3 ALS. repeat split; intros X; lia. }
      assert (PR07 : presS F (winArmS F) m m7).
      { eapply PA_fr_lib.presS_trans; [eapply presS_mono1; [| exact PRJ]; intros a X; left; exact X|].
        eapply PA_fr_lib.presS_trans; [exact PRJ6| exact PR7]. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply ps1_s7. apply evt_done.
      match goal with |- implM _ _ _ ?Q ?ms =>
        change (implM psegsS (k2S (S_A03_rows.s3_byte cJ P 0 mod 11 - 1) n rcz out (zlength out) d7) st7 Q ms) end.
      eapply (tail1 F d m sv lo1 hi1 d7 st7 m7 cF (S_A03_rows.s3_byte cJ P 0 mod 11 - 1) n rcz A1 A2 5 out FR7 fc7);
        [ exact AOK | exact ROOM | exact LSV | exact FC7 | exact MC7 | exact DI7 | exact MF07 | lia
        | exact PR07 | exact XK | exact FRM7 | exact SC17 | exact SC27 | exact RB1 | exact RB2 | exact OUT7 | exact OB7
        | clear - OL7 DLR; lia | exact RCR | clear - LVR2; lia | unfold n in *; clear - ILEN LNN; lia ].
  Qed.

   
  Theorem compress1_S_A : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1%N.
  Proof using CBOUND FLAG HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM LR_ZTINV NOTE REPORT STAGE TW Z1S ZC.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
    set (frame := CB 232 loc :: map C8 sv).
    assert (FRM : rw_cells psegsS m SPD frame).
    { subst frame. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = S_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_1, LSV. reflexivity. }
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 1%N d) with (zstepS 1%N d).
    rewrite Z1S. rewrite ZArmsGen.op_compress_hand. unfold ZArmsD.opD_compress.
    rewrite <- s1_entry_arm. unfold wz in *.
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite T1, T2. cbn [andb negb].
     
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [SCI SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2) as [SCO _]. cbn [cells_size csize Nat.add] in SCO.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SCO by lia.
    clear SCC2.
     
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y11 & Y12 & Y13 & Y14 & Y15). cbn in Y11, Y12, Y13, Y14, Y15.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (Y21 & Y22 & Y23 & Y24 & Y25). cbn in Y21, Y22, Y23, Y24, Y25.
    assert (SRC : rw_cells psegsS m S1P_SRC_CELL [C8 (Z_to_bv 64 (A1 + 16))]) by (rewrite s1_src_cell; exact SCI).
    assert (DST : rw_cells psegsS m S1P_DST_CELL [C8 (Z_to_bv 64 (A2 + 16))]) by (rewrite s1_dst_cell; exact SCO).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ps1_s0 _ SPD (A1 + 16) (A2 + 16) m FR fc);
      [ clear - Y11 Y14 AH; lia | clear - Y21 Y24 AH; lia | exact MEMI | exact SRC | exact DST | | | ].
    -  
      intros S0. exfalso. clear - S0 Y11. lia.
    -  
      intros _ D0. exfalso. clear - D0 Y21. lia.
    - intros _ _. apply evt_done.
       
      eapply implMD_bind.
      { eapply (STAGE F d st m c SPD (A1 + 16) 0%nat K_RAW FR fc).
        all: first [ exact AOK | exact MI | exact DI
                   | (replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SCI)
                   | (left; reflexivity)
                   | (clear - Y11 Y14 AH; lia)
                   | lia
                   | (unfold stage_consts_S.STAGE_DEPTHP, ARM_STACK_S in *; lia)
                   | (unfold SPD; lia)
                   | (unfold SPD, S_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                   | (idtac "UNSOLVED-STAGE"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros inb d1 st1 ms1 PO1. unfold stageP_post in PO1. cbv beta iota in PO1.
      destruct PO1 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m1 & c1 & -> & -> & MC1 & EH1 & EA1
                       & K01 & MF01 & DI1 & ILEN & IBY & INB1 & MU1 & WM1 & PR01).
      rewrite (ret_pc_even S1P_RET_STAGE) by (unfold S1P_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU1.
       
      pose proof MC1 as (LA1 & LBL1 & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & C6B1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1
                         & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
      pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1 REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & PRE1 & PPOS1 & PTOP1).
      pose proof REL1 as (E11 & E12 & Erest1).
      set (P := to_bytes (d_prog d1)) in *.
      assert (PB1 : u8ro psegsS m1 (mv_prog c1) P) by (rewrite E11; exact PAY1).
      assert (PCFE1 : mv_pc c1 <= mv_frame_end c1) by (destruct PRE1 as (_ & _ & _ & _ & _ & X & _); exact X).
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); lia).
      cbv zeta.
      pose proof REL1 as (_ & _ & EPC1 & _ & EFE1 & _).
      assert (PC1 : d_pc d1 <= d_fe d1) by (rewrite <- EPC1, <- EFE1; exact PCFE1).
       
      eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
      pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (KF2 & REL2 & WF2 & K12). fold P in KF2, REL2.
      assert (FOK1 : flag_ok c1).
      { pose proof REL1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF1) as RB. pose proof (vw_nbits _ WF1) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      pose proof (PA_model.flagD_mf d1 PC1) as MF12. pose proof (PA_model.flagD_dinv d1 DI1) as DI2.
      destruct (PA_model.flagD d1) as [kp1 d2] eqn:EF2. cbn [fst snd] in KF2, REL2, WF2, K12, MF12, DI2 |- *.
      set (c2 := flag_vmc c1 P) in *.
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ps1_s1 _ SPD m1 FR fc).
      apply (CBOUND _ n m1 FR fc); [clear - NR; lia|]. intros y11 y12 y13.
      rewrite (ret_pc_even S1P_RET_BOUND) by (unfold S1P_RET_BOUND; cbn; lia).
      eapply (ps1_s2 _ SPD m1 FR fc).
      eapply evt_cut.
      { eapply (FLAG SPD (ac_sp F + S_V_OFF) c1 P m1 FR fc); [exact V1| exact PB1| exact MEMI1| exact PRE1| exact FOK1]. }
      cbv beta. intros ms2 (q1 & q11 & q12 & q13 & q14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
       
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold S_V_OFF in *; lia]).
      assert (DST2 : d_steps d2 = d_steps d1)
        by exact (af_steps _ _ (mf_arm_frame 0 d1 d2 MF12 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
      pose proof K12 as (E2P & E2C & E2F & E2H & E2T & E2A & E2B & E2S & E2N & E2OB & E2OW & E2DG & E2TE).
      assert (EHV2 : mv_h c2 = mv_h c1 /\ mv_arena c2 = mv_arena c1) by (subst c2; unfold flag_vmc; vmcbn; split; reflexivity).
      destruct EHV2 as (EHV2 & EAR2).
      assert (MC2 : MemInvSc librep hp F d2 st m2 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1 m2 _ c1 c2 AOK MC1 MU2 WM2);
          try first [exact MI2| exact ST2| exact V2| exact REL2| exact WF2| exact EAR2| exact EHV2| exact E2A| exact E2H| exact E2T| exact E2B
                    | exact E2P| exact E2C| exact E2S| exact E2N| exact DST2| (rewrite DST2; apply Z.le_refl)].
        unfold PA_fr_lib.wbelow.
        repeat (apply Forall_cons; [cbn [fst snd]; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|]).
        apply Forall_nil. }
       
      assert (FRM1 : rw_cells psegsS m1 SPD frame).
      { eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1|]. rewrite FRS. cbn [disjoint_from].
        unfold stage_consts_S.STAGE_DEPTHP, S_V_OFF in *. unfold SPD in *. clear - Y11 Y14 AH ALO ALS AL. unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
      assert (FRM2 : rw_cells psegsS m2 SPD frame).
      { eapply rw_cells_transport; [exact FRM1| exact MU2| exact WM2|]. rewrite FRS. cbn [disjoint_from].
        unfold S_V_OFF in *. unfold SPD in *. clear - ALO ALS AL. unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
      assert (SCI1 : rw_cells psegsS m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SCI| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
        unfold stage_consts_S.STAGE_DEPTHP, S_V_OFF, PDSL_STATICS in *. unfold SPD in *. clear - Y11 Y12 Y13 Y14 Y15 AH ALO ALS AL.
        unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
      assert (SCI2 : rw_cells psegsS m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SCI1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
        unfold S_V_OFF, PDSL_STATICS in *. unfold SPD in *. clear - ALO ALS AL. unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
      assert (INB2 : bytes_at psegsS m2 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB1| exact MU2|]. rewrite PA_fr_lib.to_bytes_length.
        cbn [disjoint_from fst snd]. unfold S_V_OFF in *. unfold SPD, n in *. clear - Y11 Y14 AH ALO ALS AL NR.
        unfold S_DS_FRAME, ARM_STACK_S in *. unfold zlength in NR. lia. }
      assert (MF02 : mf 0 d d2) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF01| exact MF12| lia| lia]).
      assert (PC2 : d_pc d2 <= d_fe d2)
        by (pose proof (mf_pc _ _ _ MF12) as X1; pose proof (mf_fe _ _ _ MF12) as X2; clear - X1 X2 PC1; lia).
      assert (PR12 : presS F (winVS F) m1 m2).
      { eapply (PA_hnO.presS_storeO F st (LA1 ++ LBL1) m1 m2 (winVS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 584));
          [exact HP1| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| | exact WM2| intros a Ha; unfold winVS; lia].
        eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (PR02 : presS F (winVS F) m m2) by (eapply PA_fr_lib.presS_trans; [exact PR01| exact PR12]).
      rewrite (ret_pc_even S1P_RET_FLAG1) by (unfold S1P_RET_FLAG1; cbn; lia).
      rewrite <- KF2.
      eapply (ps1_s3 _ SPD (Z.b2z kp1) (Deflate.compressBound_m n) m2 FR fc); [destruct kp1; cbn; lia| apply cbm_range1| |].
      +  
        intros FL0. destruct kp1; [cbn in FL0; lia|]. apply evt_done.
         
        apply implMD_bind_assoc1.
        eapply (S_A18_H.implMD_run_bind18 (DslPrimD.dsl_bounded Lz SC_OUT) (A26D.boundedD SC_OUT));
          [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
        rewrite S_A18_H.bounded_val18 by (vm_compute; discriminate). cbn [fst snd].
        apply PSpMD.implMD_ret_bind.
         
        pose proof MC2 as (LA2 & LBL2 & VV2 & RR2 & WW2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                           & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2' & AUX2 & GZ2).
        pose proof (PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK VV2 RR2 WW2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
        pose proof RR2 as (E21 & _).
        assert (PB2' : u8ro psegsS m2 (mv_prog c2) (to_bytes (d_prog d2))) by (rewrite E21; unfold u8ro; exact PAY2).
        assert (OP2 : P_u16_u64.opnd_pre (ac_sp F + S_V_OFF) c2 (to_bytes (d_prog d2))).
        { pose proof PRE2 as (WFp & A8p & VPp & VBp & PLp & LEp & FEp & PPp & SEPp).
          refine (conj WFp (conj _ (conj VBp (conj PLp (conj LEp (conj FEp (conj _ SEPp))))))); lia. }
        destruct (PA_mut.u16_sim hp (ac_pay F) (ac_cfg F) d2 c2 RR2 WW2) as (EV & REL3 & WF3 & K23).
        pose proof PRE2 as (_ & _ & _ & _ & _ & LEpc2 & _).
        pose proof (P_u16_u64.u16_bounds (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2) LEpc2) as [UB _].
         
        apply PA_fr_lib.implM_prefix'.
        eapply evt_cut.
        { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c2 (to_bytes (d_prog d2)) m2 FR fc);
            [exact VV2| exact PB2'| exact MEMI2| exact OP2]. }
        intros ms3 (y11' & y12' & y13' & y14' & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
        unfold PA_mut.u16_val in EV. rewrite <- EV.
        rewrite (ret_pc_even S1P_RET_U16) by (unfold S1P_RET_U16; cbn; lia).
        eapply (ps1_s4 _ SPD (fst (A26D.u16D d2)) m3 FR fc); [rewrite EV; exact UB|].
         
        intros z10 z11' z12'. apply evt_done.
        set (u := fst (A26D.u16D d2)) in *.
        set (d3 := snd (A26D.u16D d2)) in *.
        set (c3 := set_pc c2 (PA_mut.u16_pc c2 (to_bytes (d_prog d2)))) in *.
        assert (UR' : 0 <= u < 65536) by (rewrite EV; exact UB).
        assert (EDL : Z.of_N ((Z.to_N u mod (SC_OUT + 1))%N) = u mod 16385).
        { rewrite S_A18_H.N_mod_to18 by (first [lia | (vm_compute; reflexivity)]).
          change (Z.of_N (SC_OUT + 1)) with 16385. rewrite Z2N.id; [reflexivity|]. apply Z.mod_pos_bound. lia. }
        match goal with |- implM _ _ _ _ ?ms =>
          change (implM psegsS (k1S inb n (Z.of_N ((Z.to_N u mod (SC_OUT + 1))%N)) d3)
                    st (arm_postS librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms) end.
        rewrite EDL.
         
        assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; unfold S_V_OFF in *; lia]).
        pose proof (PA_mut.u16D_prstep d2) as PS23.
        assert (MF23 : mf 0 d2 d3) by (apply PA_model.prstep_mf; [exact PS23| exact PC2]).
        assert (DI3 : dinv d3) by (eapply PA_model.prstep_dinv; [exact PS23| exact PC2| exact DI2]).
        assert (DST3 : d_steps d3 = d_steps d2)
          by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF23 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
        pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
        assert (EHV3 : mv_h c3 = mv_h c2) by (subst c3; destruct c2; reflexivity).
        assert (EAR3 : mv_arena c3 = mv_arena c2) by (subst c3; destruct c2; reflexivity).
        assert (MC3 : MemInvSc librep hp F d3 st m3 c3).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 _ c2 c3 AOK MC2 MU3 WM3);
            try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact EAR3| exact EHV3| exact E3A| exact E3H| exact E3T| exact E3B
                      | exact E3P| exact E3C| exact E3S| exact E3N| exact DST3| (rewrite DST3; apply Z.le_refl)].
          unfold PA_fr_lib.wbelow.
          repeat (apply Forall_cons; [cbn [fst snd]; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|]).
          apply Forall_nil. }
        assert (MF03 : mf 0 d d3) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF02| exact MF23| lia| lia]).
        assert (PC3 : d_pc d3 <= d_fe d3)
          by (pose proof (mf_pc _ _ _ MF23) as X1; pose proof (mf_fe _ _ _ MF23) as X2; clear - X1 X2 PC2; lia).
        assert (PR23 : presS F (winVS F) m2 m3).
        { eapply (PA_hnO.presS_storeO F st (LA2 ++ LBL2) m2 m3 (winVS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
            [exact HP2| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| exact MU3| exact WM3| intros a Ha; unfold winVS; lia]. }
        assert (PR03 : presS F (winVS F) m m3) by (eapply PA_fr_lib.presS_trans; [exact PR02| exact PR23]).
        assert (FRM3 : rw_cells psegsS m3 SPD frame).
        { eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3|]. rewrite FRS. cbn [disjoint_from].
          unfold S_V_OFF in *. unfold SPD in *. clear - ALO ALS AL. unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
        assert (SCI3 : rw_cells psegsS m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
        { eapply rw_cells_transport; [exact SCI2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
          unfold S_V_OFF, PDSL_STATICS in *. unfold SPD in *. clear - ALO ALS AL. unfold S_DS_FRAME, ARM_STACK_S in *. lia. }
        assert (INB3 : bytes_at psegsS m3 (A1 + 16) (to_bytes inb)).
        { eapply bytes_at_transport; [exact INB2| exact MU3|]. rewrite PA_fr_lib.to_bytes_length.
          cbn [disjoint_from fst snd]. unfold S_V_OFF in *. unfold SPD, n in *. clear - Y11 Y14 AH ALO ALS AL NR.
          unfold S_DS_FRAME, ARM_STACK_S in *. unfold zlength in NR. lia. }
        eapply (join1 F d st m sv loc FR fc inb (u mod 16385) (A1 + 16) d3 c3 m3).
        all: first [ exact AOK | exact ROOM | exact LSV | exact FC | exact MC3 | exact DI3 | exact MF03 | exact PC3 | exact PR03 | exact XK
                   | exact FRM3 | exact SCI3 | exact INB3 | exact IBY | exact ILEN
                   | (clear - Y11 Y14 AH; lia)
                   | (pose proof (Z.mod_pos_bound u 16385 ltac:(lia)); lia)
                   | (idtac "UNSOLVED-JOIN-U16"; match goal with |- ?G => idtac G end; fail 1) ].
      +  
        intros FL1. destruct kp1; [| cbn in FL1; lia]. apply evt_done.
        apply PSpMD.implMD_ret_bind.
        match goal with |- implM _ _ _ _ ?ms =>
          change (implM psegsS (k1S inb n (if Z.of_N SC_OUT <? Deflate.compressBound_m n then Z.of_N SC_OUT else Deflate.compressBound_m n) d2)
                    st (arm_postS librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms) end.
        assert (EMIN : (if Z.of_N SC_OUT <? Deflate.compressBound_m n then Z.of_N SC_OUT else Deflate.compressBound_m n)
                       = Z.min (Deflate.compressBound_m n) 16384).
        { change (Z.of_N SC_OUT) with 16384. destruct (Z.ltb_spec 16384 (Deflate.compressBound_m n)); lia. }
        rewrite EMIN.
        eapply (join1 F d st m sv loc FR fc inb (Z.min (Deflate.compressBound_m n) 16384) (A1 + 16) d2 c2 m2).
        all: first [ exact AOK | exact ROOM | exact LSV | exact FC | exact MC2 | exact DI2 | exact MF02 | exact PC2 | exact PR02 | exact XK
                   | exact FRM2 | exact SCI2 | exact INB2 | exact IBY | exact ILEN
                   | (clear - Y11 Y14 AH; lia)
                   | (pose proof (cbm_range1 n); lia)
                   | (idtac "UNSOLVED-JOIN"; match goal with |- ?G => idtac G end; fail 1) ].
  Qed.

   
  Theorem S_A01_proof : S_A01.S_A01_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK1S BKK1S CBOUND FLAG HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM LR_ZTINV NOTE REPORT STAGE TW Z1S ZC.
    exact (S_A01_of_core compress1_S_A). Qed.
End Arm1S.
