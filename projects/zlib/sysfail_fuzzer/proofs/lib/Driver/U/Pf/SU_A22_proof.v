(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_A22_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/KEv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec MState Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A22_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
 
 
 
 
Definition ZF_inf_sync_r2 : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu" ++ [10] ++ [0].

 
Lemma ZF_inf_sync_r2_ro : ro_bytes_b psegsUS SU22_FMT (zb ZF_inf_sync_r2) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.

 
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

 
Lemma nodup_app_disj : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y. induction l1 as [|z l1 IH]; intros ND Hx Hy E; [destruct Hx|].
  cbn [app map] in ND. apply NoDup_cons_iff in ND as [NI ND'].
  destruct Hx as [<-|Hx].
  - apply NI. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH ND' Hx Hy E).
Qed.

 
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

 
Lemma zline_inf_sync_r2 : forall n rc left tin,
  0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= left < 2^64 -> 0 <= tin < 2^64 ->
  renders ZF_inf_sync_r2 [PA_lu n; PA_i rc; PA_lu left; PA_lu tin]
          (s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ [10]).
Proof. intros. pp_zline. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun.
Import -(notations) DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmGrowW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_minv PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_site_stmtOSU stage_sitePSU stage_consts_r2 inflateSync_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU note_msg_siteOSU LibRepCur_r2 LibRepMsg_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A22.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A22_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module UFR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.
Module UMV := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.
Module UHN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.
Module UMD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.
Module UPF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.
Module UTW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.
Module URI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module UWI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_inf_site_stmtOSU.
Module UST := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_sitePSU.
Module USC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_consts_r2.
Module UIS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.inflateSync_siteSU.
Module UNG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_siteGSU.
Module UNM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.
Module ULC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2.
Module ULM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2.
Module UKS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.kill_stmtSU.
Module UHP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU.


#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Local Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

Definition sync_line_r2 (n rc left tin : Z) : list Z :=
  s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ nl.
Lemma sync_line_r2_len : forall a b c d, 1 <= zlength (sync_line_r2 a b c d) <= 239.
Proof.
  intros a b c d. unfold sync_line_r2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (udecZ_length c) as L3. pose proof (udecZ_length d) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (sdecZ b). generalize dependent (udecZ c). generalize dependent (udecZ d). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sync_line_r2_bytes : forall a b c d, Forall (fun ch => 0 <= ch < 256) (sync_line_r2 a b c d).
Proof.
  intros. unfold sync_line_r2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma vnote_d_obSU : forall fold l (d : DS), d_out_bytes (UMD.vnote_d fold l d) = d_out_bytes d + zlength l.
Proof. intros fold l d. unfold UMD.vnote_d. destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity. Qed.
Lemma nthN_set_nthN_eqSU {A} : forall (i : N) (l : list A) (v d : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros i l v d H. rewrite set_nthN_set_nth, nthN_nth. revert l H. induction (N.to_nat i) as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

 
Lemma SU22_ENTRY_arm : SU22_ENTRY = SU_ARM_ENTRY 22.
Proof. vm_compute. reflexivity. Qed.
Lemma SU22_DEPI_eq : SU22_DEPI = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.
Lemma implM_prefixSU : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegsUS (fun ms' => implM psegsUS c st Q ms') ms -> implM psegsUS c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

Lemma nodup_map_injSU : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|w l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|w' l' NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - apply IH; assumption.
Qed.

Lemma cells_size_map_C8SU : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

 
 
 
Section Arm22SU.
  Context {rc : runConstT}.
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
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis KILL_SU : UKS.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : UHP.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : UTW.towrite_stmt.
  Hypothesis WI : UWI.want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis STAGE : UST.stage_sitePSU_stmt librep hp.
  Hypothesis ZSYNC : UIS.inflateSync_siteSU_stmt librep hp.
  Hypothesis LibRepCur_inf_cells_r2 : ULC.LibRepCur_inf_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_inf_frame_r2 : ULC.LibRepCur_inf_frame_r2_stmt librep hp.
  Hypothesis LR_INF_MSG : ULM.LR_INF_MSG_stmt librep.
  Hypothesis NOTE : UNG.note_siteGSU_stmt.
  Hypothesis NOTE_MSG : UNM.note_msg_siteOSU_stmt.
  Hypothesis Z22S : zstepS 22%N = ZArmsGen.op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK22S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 22%N.
  Hypothesis BKK22S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 22%N.

  Lemma mf_hook_R0 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
    ArmKitP.mf k d (sd_alloc_n (sd_blocks d bl) n).
  Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

  Lemma presSU_monoSU : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|]. unfold pclientSU in *.
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
  Qed.

   
  Lemma presSU_heapSU : forall F st (L : list block) m m' (W : Z -> Prop) b l h,
    RMalloc_iface.RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> In b L -> blk_addr b <= l -> h <= blk_addr b + blk_size b ->
    munch [(l, h)] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof.
    intros F st L m m' W b l h HP AOK Hb Lb Hb2 MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ARS.
    assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
    pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
    pose proof (URI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclientSU, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - unfold SU_DS_FRAME in *. lia.
    - destruct HC as (b' & Hb' & Hr).
      assert (Hb'L : In b' (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb').
      assert (NE : blk_id b' <> blk_id b) by (eapply nodup_app_disj; [exact ND| exact Hb'| exact Hb]).
      destruct (URI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L HbL NE); lia.
    - lia.
  Qed.

  Theorem su22_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 22%N.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
    GZCLOSE_STACK_SU LR_FRAME LR_VM LR_ZSTRM LR_HP_NZ LR_FA_READY KILL_SU HPUT_SU GZS_LE TW WI STAGE ZSYNC
    LibRepCur_inf_cells_r2 LibRepCur_inf_frame_r2 LR_INF_MSG NOTE NOTE_MSG Z22S.
    unfold arm_stmtSUx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK MI DI ROOM NB0 LSV SVC LOC -> -> FRM FS GZR EXK.
    pose proof EXK as (_ & _ & LOCOK).
    destruct MI as [c MC].
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & STK & AUX & GZB).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof UFR.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 22%N d) with (zstepS 22%N d).
    rewrite Z22S. unfold ZArmsGen.op_inf_sync_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with UWI.want_inf_mPSU.
    rewrite <- SU22_ENTRY_arm. unfold wz in *.
     
    assert (FRC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)). split; [exact LOC|].
      replace (ac_sp F - SU_DS_FRAME + Z.of_nat (cells_size [CB 248 loc])) with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF)
        by (unfold SU_DS_SAVES_OFF; cbn; lia).
      exact SVC. }
    assert (FRS : Z.of_nat (cells_size ([CB 248 loc] ++ map C8 sv)) = SU_DS_FRAME).
    { rewrite cells_size_app, cells_size_map_C8SU, LSV. cbn [cells_size csize]. unfold SU_DS_FRAME. lia. }
    assert (WID : UWI.WI_DEPTH_SU GZCLOSE_STACK_SU <= 20608).
    { pose proof GZS_LE as G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S in G.
      unfold UWI.WI_DEPTH_SU, UWI.WI_FRAME_SU, UHP.HPUT_DEPTH_SU, UKS.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    assert (SDP : USC.STAGE_DEPTHP <= 65536) by (vm_compute; discriminate).
     
    apply implM_prefixSU. apply su22_s0. apply evt_done.
    eapply implMD_bind.
    eapply (WI KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv) d s m c 0).
    all: first [ exact AOK | exact MC | exact FRC | exact DI | exact RM1 | exact FRM | exact LOCOK | (left; reflexivity)
               | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
               | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
               | (unfold SU_DS_FRAME in *; clear - ARS WID; lia)
               | (unfold UWI.ZI_TICKS_SU; lia)
               | (unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia)
               | (unfold SU_DS_FRAME in *; lia)
               | idtac ].
    cbv beta. intros w d2 st2 ms2 PO2.
    unfold UWI.wiA_postOSU in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & FRC2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even SU22_RET_WI) by (unfold SU22_RET_WI; cbn; lia).
    unfold wz in *.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CBK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & STK2 & AUX2 & GZB2).
     
    unfold DslPrimD.tget. apply UFR.implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    assert (SCIN : AddrUS.d_sc_in = PDSL_STATICS + 8) by (unfold PDSL_STATICS; lia).
    rewrite <- SCIN in SI8.
     
    apply implM_prefixSU.
    eapply (su22_s1 _ (ac_sp F + SU_V_OFF) pv (A1 + 16) m2 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact SI8| | |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRC2) as [LOC2 SVC2].
      unfold arm_postSU. cbv beta iota zeta. rewrite <- SU22_DEPI_eq. apply evt_done.
      do 27 eexists. exists FR2, fc2, m2, loc.
      split; [unfold wz; reflexivity|]. split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|].
      split.
      { replace (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) with (ac_sp F - SU_DS_FRAME + Z.of_nat (cells_size [CB 248 loc]))
          by (unfold SU_DS_SAVES_OFF; cbn; lia). exact SVC2. }
      split; [exact LOC2|].
      split; [eapply presSU_monoSU; [| exact PR2]; intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]|].
      eapply ArmKitP.mf_arm_frame; [exact MF2| unfold GzCloseM.GZCLOSE_TICKS_S, ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    -  
      intros PNZ SNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; apply PNZ; exact WRES].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T1. cbn [negb].
       
      eapply implMD_bind.
      eapply (STAGE F d2 st2 m2 c2 (ac_sp F - SU_DS_FRAME) (A1 + 16) 0%nat K_ZBUF FR2 fc2).
      all: first [ exact AOK | exact MC2 | exact DI2
                 | (replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with AddrUS.d_sc_in by (rewrite SCIN; lia); exact SI8)
                 | (clear - Y1 Y4 AH; lia) | (right; reflexivity)
                 | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                 | (unfold SU_DS_FRAME in *; clear - ARS SDP; lia)
                 | lia
                 | idtac ].
      cbv beta. intros inb d3 st3 ms3 PO3. unfold UST.stageP_postSU in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3
                       & EH3 & EA3 & K23 & MF23 & DI3 & ILEN & IBF & IBY & MU3 & WM3 & PR23).
      rewrite (ret_pc_even SU22_RET_STAGE) by (unfold SU22_RET_STAGE; cbn; lia).
      unfold wz in *.
      change (Z.of_N (USC.scr_cap 0)) with 8192 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 8192) by (subst nst; zlen; lia).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (HPN3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH3; reflexivity).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & STK3 & AUX3 & GZB3).
       
      assert (SIm3 : rw_cells psegsUS m3 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI8| exact MU3| exact WM3|]. rewrite SCIN. unfold PDSL_STATICS, SU_DS_FRAME in *. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH SDP EVO. lia. }
       
      destruct (LibRepCur_inf_cells_r2 F d3 st2 m3 c3 slot z ist AOK MC3 SLT HPN3) as (PV0' & PVA & ni & ai & CNI & CAI).
      rewrite PWSL3 in PV0', PVA, CNI, CAI. rewrite Z.add_0_r in CNI.
       
      destruct (LR_INF_MSG m3 d3 (pws c3) LA3 LBL3 slot z ist hnv st2 (ac_lb F) LR3 HP3 SLT NTH3) as (ma3 & _ & _ & P8).
      rewrite PWSL3 in P8.
       
      apply implM_prefixSU.
      eapply (su22_s2 _ (ac_sp F + SU_V_OFF) pv (A1 + 16) nst ni ai m3 FR2 fc2);
        [lia| lia| exact P8| lia| lia| exact MEMI3| exact SIm3| exact CNI| exact CAI|].
      intros m4 CNI4 CAI4 MU34 WM34 MEMI4.
      assert (MU34' : munch [(pv, pv + 12)] m3 m4).
      { eapply munch_weaken; [| exact MU34]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| split; [lia| exact I]]. }
      assert (MC4 : MemInvSUc librep hp F d3 st2 m4 c3).
      { eapply (LibRepCur_inf_frame_r2 F d3 st2 m3 m4 c3 slot z ist (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 nst) AOK MC3 SLT HPN3);
          [rewrite PWSL3; exact MU34'| exact WM34| exact MEMI4| rewrite PWSL3, Z.add_0_r; exact CNI4| rewrite PWSL3; exact CAI4]. }
       
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SCC3) as [SI8' _]. rewrite <- SCIN in SI8'.
      assert (IN1L' : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; right; right; right; left; reflexivity).
      pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP3 IN1L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIm3 SI8' ltac:(clear - Y1 Y4 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EA. lia. }
      subst A1'. clear SI8'.
      destruct (LR_ZSTRM m3 d3 (pws c3) LA3 LBL3 slot (ZO_inf z ist) LR3 SLT HPN3 ltac:(right; exists z, ist; reflexivity)) as (sp_ & sA & st_ & INs & SA1 & SA2).
      rewrite PWSL3 in SA1, SA2.
      assert (INsL : In (sp_, sA, st_) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; apply UFR.In_lib_arena; exact INs).
      pose proof (URI.RHEAP_block_range_proof _ _ _ _ HP3 INsL) as (S1 & S2 & S3 & S4 & S5). cbn in S1, S2, S3, S4, S5.
      assert (NDs : (sp_, sA, st_) <> (p1', A1, 8208)).
      { intros E. apply (UMV.lib_arena_not_tail st2 (ac_lb F) LA3 LBL3 m3 (sp_, sA, st_) HP3 INs).
        rewrite E. unfold UMV.scr_tail. rewrite ELA3, length_app. cbn [length].
        replace (length LA0' + 4 - 3)%nat with (length LA0' + 1)%nat by lia.
        rewrite skipn_app, skipn_all2 by lia. replace (length LA0' + 1 - length LA0')%nat with 1%nat by lia. cbn.
        first [ left; reflexivity | right; left; reflexivity | right; right; left; reflexivity
              | right; right; right; left; reflexivity ]. }
      assert (SIm4 : rw_cells psegsUS m4 AddrUS.d_sc_in [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIm3| exact MU34'| exact WM34|]. rewrite SCIN. unfold PDSL_STATICS. cbn.
        clear - SA1 SA2 S1 S4 S5 AL AH. lia. }
      assert (NDI : blk_id (sp_, sA, st_) <> blk_id (p1', A1, 8208)).
      { intros E. apply NDs. exact (nodup_map_injSU blk_id _ _ _ (URI.RHEAP_blocks_nodup_proof _ _ _ HP3) INsL IN1L' E). }
      pose proof (URI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 INsL IN1L' NDI) as SAP. cbn in SAP.
      assert (LN : Z.of_nat (length (to_bytes inb)) = nst) by (subst nst; zlen; unfold to_bytes; rewrite length_map; reflexivity).
      assert (INBA4 : bytes_at psegsUS m4 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact IBY| exact MU34'|]. rewrite LN. cbn. clear - SAP SA1 SA2 NR. lia. }
       
      assert (RSE : bv_unsigned (Z_to_bv 64 SU22_RET_SYNC) mod 2 = 0) by (unfold SU22_RET_SYNC; vm_compute; reflexivity).
      apply evt_done.
      eapply implMD_bind.
      pose proof (ZSYNC F d3 st2 m4 c3 slot hnv z ist (A1 + 16) inb) as ZS. rewrite PWSL3 in ZS.
      eapply ZS; clear ZS.
      all: first [ exact AOK | exact MC4 | exact DI3 | exact SLT | exact NTH3 | exact INBA4 | exact IBF | exact FRM2 | exact RSE
                 | (unfold wz; exact SIm4)
                 | (unfold wz; rewrite Z.add_0_r; exact CNI4)
                 | (unfold wz; exact CAI4)
                 | idtac ].
      { exact (proj2 NR). }
      { unfold UIS.ZIS_TICKS_SU. rewrite J3N. pose proof (ArmKitP.mf_alloc_n _ _ _ MF2).
        unfold GzCloseM.GZCLOSE_TICKS_S in *. lia. }
      cbv beta. intros [ist' zr] d' st' ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & fr & -> & FRM5 & RCR & ED' & AN5
                       & LFR & MC5 & PR45 & CONS & AI5 & TI5 & TINR).
      fold nst in CONS, AI5.
      remember (d_alloc_n d') as n5 eqn:EN5 in AN5, ED'.
      subst d'.
      rewrite (ret_pc_even SU22_RET_SYNC) by (unfold SU22_RET_SYNC; cbn; lia).
      unfold wz in *.
      cbv beta iota zeta.
       
      unfold ZArmsGen.hstore. apply UFR.implMD_modify_bind. cbv beta.
       
      assert (FRC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
      { eapply rw_cells_transport; [exact FRC2| exact MU3| exact WM3|]. rewrite FRS. unfold SU_DS_FRAME in *. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 ALO ARS AL AH SDP EVO. lia. }
      assert (FRC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
      { eapply rw_cells_transport; [exact FRC3| exact MU34'| exact WM34|]. rewrite FRS. unfold SU_DS_FRAME in *. cbn.
        clear - SA1 SA2 S1 S4 ALO ARS AL AH. lia. }
      assert (FRC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
      { eapply (UHN.rw_cells_presSU_keepO F (winVSU F) m4 m5); [exact FRC4| exact PR45| lia| rewrite FRS; unfold SU_DS_FRAME in *; lia|].
        rewrite FRS. intros a Ha X. unfold winVSU, SU_DS_FRAME in *. lia. }
       
      pose proof MC5 as (LA5 & LBL5 & V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & CBK5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                         & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & STK5 & AUX5 & GZB5).
      apply implM_prefixSU.
      eapply (su22_s34 _ (ac_sp F + SU_V_OFF) pv (nst - zr_consumed zr) (zs_total_in (zr_strm zr)) (Z_to_bv 64 nst) (Z_to_bv 64 (zr_rc zr))
                m5 FR5 fc5); [lia| lia| lia| exact TINR| exact MEMI5| exact AI5| exact TI5|].
      apply evt_done.
      set (bl5 := fold_right blk_remove (d_blocks d3) fr) in *.
      set (d5h := sd_alloc_n (sd_blocks d3 bl5) n5) in *.
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
       
      assert (SVD : ac_lo F + SU_VNOTE_DEPTH <= ac_sp F - SU_DS_FRAME) by (unfold SU_VNOTE_DEPTH, SU_DS_FRAME in *; lia).
      assert (FMS : UPF.fmt_static SU22_FMT ZF_inf_sync_r2 = true)
        by (unfold UPF.fmt_static; rewrite ZF_inf_sync_r2_ro; vm_compute; reflexivity).
      assert (FPC : fp_calls (length ZF_inf_sync_r2) ZF_inf_sync_r2
                      [PA_lu nst; PA_i (zr_rc zr); PA_lu (nst - zr_consumed zr); PA_lu (zs_total_in (zr_strm zr))] = [])
        by (vm_compute; reflexivity).
      assert (OB5 : d_out_bytes d5a + 239 * 2 < 2^63).
      { subst d5a d5h. cbn [d_out_bytes sd_h sd_alloc_n sd_blocks]. rewrite J3OB. pose proof (ArmKitP.mf_out_bytes _ _ _ MF2).
        unfold GzCloseM.GZCLOSE_TICKS_S in *. lia. }
      eapply implMD_bind.
      eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) d5a st' m5 c3 ZF_inf_sync_r2 _
                [PA_lu nst; PA_i (zr_rc zr); PA_lu (nst - zr_consumed zr); PA_lu (zs_total_in (zr_strm zr))] SU22_FMT [] ([CB 248 loc] ++ map C8 sv)).
      1: exact AOK. 1: exact MC5. 1: exact FRC5.
      1: (rewrite FRS; unfold SU_DS_FRAME in *; lia).
      1: (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
      1: apply Z.le_refl.
      1: exact SVD.
      1: (cbn [u64s map]; apply bytes_at_nil; unfold SU_DS_FRAME in *; lia).
      1: exact FMS.
      1: { cbn [UPF.args_static UPF.arg_static app].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]| exact I]. }
      1: (unfold nl; apply zline_inf_sync_r2; lia).
      1: exact FPC.
      1: exact (sync_line_r2_len nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr))).
      1: exact (sync_line_r2_bytes nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr))).
      1: (unfold zlength; cbn [length Z.of_nat]; unfold SU_DS_FRAME; lia).
      1: (clear - OB5; lia).
      1: exact FRM5.
      cbv beta. intros [] d6 st6 ms6 PO6. unfold UNG.noteG_postSU in PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6
                       & Ed6 & MC6 & FRC6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      rewrite (ret_pc_even SU22_RET_NOTE) by (unfold SU22_RET_NOTE; cbn; lia).
      unfold wz in *.
      match type of MC6 with MemInvSUc _ _ _ ?D _ _ ?C => set (d6 := D) in *; set (c6 := C) in * end.
      assert (PWS6 : pws c6 = pws c3) by reflexivity.
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1).
      { subst d6. rewrite (proj1 (proj2 (UMD.vnote_d_same _ _ _))). subst d5a. cbn [d_h sd_h].
        apply nthN_set_nthN_eqSU. subst d5h. cbn [d_h sd_alloc_n sd_blocks]. rewrite J3H, (vw_h_len _ WF2). lia. }
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CBK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                         & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & STK6 & AUX6 & GZB6).
      destruct (LR_INF_MSG m6 d6 (pws c6) LA6 LBL6 slot (zr_strm zr) ist' hnv st6 (ac_lb F) LR6 HP6 SLT NTH6) as (ma & ZM & MSG6 & PV8).
      rewrite PWS6, PWSL3 in MSG6, PV8.
       
      apply implM_prefixSU.
      eapply (su22_s5 _ (ac_sp F + SU_V_OFF) pv m6 FR6 fc6). apply evt_done.
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { subst d6. rewrite vnote_d_obSU. pose proof (sync_line_r2_len nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr))) as LL.
        unfold sync_line_r2 in LL. lia. }
      eapply implMD_bind.
      eapply (NOTE_MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) d6 st6 m6 c6 (zr_strm zr) pv ma ([CB 248 loc] ++ map C8 sv)).
      1: exact AOK. 1: exact MC6. 1: exact FRC6.
      1: (rewrite FRS; unfold SU_DS_FRAME in *; lia).
      1: (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
      1: apply Z.le_refl.
      1: exact SVD.
      1: exact ZM.
      1: (unfold wz; exact MSG6).
      1: exact PV8.
      1: lia.
      1: (clear - PVA ALO; lia).
      1: exact OB6.
      1: exact FRM6.
      cbv beta. intros [] d7 st7 ms7 PO7. unfold UNG.noteG_postSU in PO7.
      destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7
                       & -> & FRM7 & Ed7 & MC7 & FRC7 & PR67 & MU67 & WM67).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      rewrite (ret_pc_even SU22_RET_MSG) by (unfold SU22_RET_MSG; cbn; lia).
      unfold wz in *.
      match type of MC7 with MemInvSUc _ _ _ ?D _ _ ?C => set (d7 := D) in *; set (c7 := C) in * end.
      assert (PWS7 : pws c7 = pws c3) by reflexivity.
      assert (NTH7 : nthN slot (d_h d7) h_empty = e1) by (subst d7; rewrite (proj1 (proj2 (UMD.vnote_d_same _ _ _))); exact NTH6).
      assert (HPN7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_inf (zr_strm zr) ist')) by (rewrite NTH7; reflexivity).
       
      apply implMD_ret.
      pose proof MC7 as (LA7 & LBL7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & CBK7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37
                         & ERR7 & UP7 & UR7 & SYS7 & SB7 & MEMI7 & STK7 & AUX7 & GZB7).
      destruct (LibRepCur_inf_cells_r2 F d7 st7 m7 c7 slot (zr_strm zr) ist' AOK MC7 SLT HPN7) as (_ & _ & ni7 & ai7 & CNI7 & CAI7).
      rewrite PWS7, PWSL3, Z.add_0_r in CNI7. rewrite PWS7, PWSL3 in CAI7.
      eapply (su22_s6 _ pv (zr_rc zr) ni7 ai7 m7 FR7 fc7); [lia| lia| exact RCR| exact MEMI7| exact CNI7| exact CAI7|].
      intros m8 CNI8 CAI8 MU78 WM78 MEMI8.
      assert (MU78' : munch [(pv, pv + 12)] m7 m8).
      { eapply munch_weaken; [| exact MU78]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| split; [lia| exact I]]. }
      assert (MC8 : MemInvSUc librep hp F d7 st7 m8 c7).
      { eapply (LibRepCur_inf_frame_r2 F d7 st7 m7 m8 c7 slot (zr_strm zr) ist' (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MC7 SLT HPN7);
          [rewrite PWS7, PWSL3; exact MU78'| exact WM78| exact MEMI8| rewrite PWS7, PWSL3, Z.add_0_r; exact CNI8| rewrite PWS7, PWSL3; exact CAI8]. }
      assert (FRC8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
      { eapply rw_cells_transport; [exact FRC7| exact MU78'| exact WM78|]. rewrite FRS. unfold SU_DS_FRAME in *. cbn.
        clear - PVA ALO ARS AL AH. lia. }
       
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (ArmKitP.mf_pc _ _ _ MF23); pose proof (ArmKitP.mf_fe _ _ _ MF23);
                                            pose proof (ArmKitP.mf_pc _ _ _ MF2); pose proof (ArmKitP.mf_fe _ _ _ MF2); lia).
      assert (MF35h : ArmKitP.mf 2 d3 d5h)
        by (subst d5h; apply mf_hook_R0; [lia| exact PC3| unfold UIS.ZIS_TICKS_SU in AN5; lia]).
      assert (MF5a : ArmKitP.mf 0 d5h d5a) by (subst d5a; exact (ArmGrowW.hstore_mf0 _ _ _ _ MF35h)).
      assert (MF05 : ArmKitP.mf (16 + 0 + 2 + 0) d d5a).
      { eapply ArmKitP.mf_trans; [eapply ArmKitP.mf_trans; [eapply ArmKitP.mf_trans; [| exact MF23| lia| lia]| exact MF35h| lia| lia]| exact MF5a| lia| lia].
        eapply ArmKitP.mf_mono; [exact MF2| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
      assert (PC5a : d_pc d5a <= d_fe d5a) by (pose proof (ArmKitP.mf_pc _ _ _ MF05); pose proof (ArmKitP.mf_fe _ _ _ MF05); lia).
      assert (MF06 : ArmKitP.mf (16 + 0 + 2 + 0 + 1) d d6).
      { eapply ArmKitP.mf_trans; [exact MF05| | lia| lia]. subst d6. apply UMD.vnote_d_mf; [| exact PC5a].
        exact (proj2 (sync_line_r2_len nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr)))). }
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (ArmKitP.mf_pc _ _ _ MF06); pose proof (ArmKitP.mf_fe _ _ _ MF06); lia).
      assert (MF07 : ArmKitP.mf (16 + 0 + 2 + 0 + 1 + 1) d d7).
      { eapply ArmKitP.mf_trans; [exact MF06| | lia| lia]. subst d7. apply UMD.vnote_d_mf; [| exact PC6].
        unfold UNM.nm_linePSU. destruct (zs_msg (zr_strm zr) =? MSG_NULL); [vm_compute; discriminate| unfold zlength; rewrite length_firstn; lia]. }
       
      assert (INsLA : In (sp_, sA, st_) (LA3 ++ LBL3)) by (apply in_or_app; left; apply UFR.In_lib_arena; exact INs).
      assert (PR34 : presSU F (fun _ => False) m3 m4).
      { eapply (presSU_heapSU F st2 (LA3 ++ LBL3) m3 m4 _ (sp_, sA, st_) pv (pv + 12)); [exact HP3| exact AOK| exact INsLA| cbn; lia| cbn; lia
                                                                                          | exact MU34'| exact WM34]. }
      destruct (LR_ZSTRM m7 d7 (pws c7) LA7 LBL7 slot (ZO_inf (zr_strm zr) ist') LR7 SLT HPN7 ltac:(right; exists (zr_strm zr), ist'; reflexivity))
        as (sp7 & sA7 & st7_ & INs7 & SB71 & SB72).
      rewrite PWS7, PWSL3 in SB71, SB72.
      assert (PR78 : presSU F (fun _ => False) m7 m8).
      { eapply (presSU_heapSU F st7 (LA7 ++ LBL7) m7 m8 _ (sp7, sA7, st7_) pv (pv + 12)); [exact HP7| exact AOK| | cbn; lia| cbn; lia
                                                                                         | exact MU78'| exact WM78].
        apply in_or_app; left. apply UFR.In_lib_arena. exact INs7. }
      assert (PRA : presSU F (winArmSU F) m m8).
      { assert (WV : forall a, winVSU F a -> winArmSU F a) by (intros a X; left; exact X).
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [| exact PR2]; intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]|].
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [exact WV| exact PR23]|].
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [| exact PR34]; intros a []|].
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [exact WV| exact PR45]|].
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [exact WV| exact PR56]|].
        eapply UFR.presSU_trans; [eapply presSU_monoSU; [exact WV| exact PR67]|].
        eapply presSU_monoSU; [| exact PR78]; intros a []. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRC8) as [LOC8 SVC8].
      unfold arm_postSU. cbv beta iota zeta. rewrite <- SU22_DEPI_eq. apply evt_done.
      do 27 eexists. exists FR7, fc7, m8, loc.
      split; [unfold wz; f_equal; f_equal; unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); reflexivity|].
      split; [exact FRM7|].
      split; [unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia|].
      split; [exists c7; exact MC8|].
      split.
      { replace (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) with (ac_sp F - SU_DS_FRAME + Z.of_nat (cells_size [CB 248 loc]))
          by (unfold SU_DS_SAVES_OFF; cbn; lia). exact SVC8. }
      split; [exact LOC8|].
      split; [exact PRA|].
      eapply ArmKitP.mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem SU_A22_proof : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A22.SU_A22_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
    GZCLOSE_STACK_SU LR_FRAME LR_VM LR_ZSTRM LR_HP_NZ LR_FA_READY KILL_SU HPUT_SU GZS_LE TW WI STAGE ZSYNC
    LibRepCur_inf_cells_r2 LibRepCur_inf_frame_r2 LR_INF_MSG NOTE NOTE_MSG Z22S BK22S BKK22S.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A22.SU_A22_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 22%N su22_core
             BK22S BKK22S).
  Qed.
End Arm22SU.
