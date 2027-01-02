(*                               for        /        (                           ;           ;       's yes         ):
   DU SITE PROOF note_counters_siteA_r2_proof (module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_counters_siteA_r2_proof)
   of                                           (         ). Route: 11-15 D17b/DU/Sp/A_notecnt.v:72 (note_counters_siteA): the
   r2 UBSan note_counters walk, then the dsl_note site at the caller's sp. Form as du/note_msg_siteO_r2_proof (      's shape):
   THE LEMMA note_counters_siteA_r2_of : note_siteG_r2_stmt -> note_counters_siteA_r2_stmt; THE THEOREM
   note_counters_siteA_r2_proof := the lemma at       's du/note_siteG_r2_proof (added       ,       's request).
   r2 UBSan code (symbol+offset;                                    ; no frame, no store):
     note_counters+0x0 [andi a2,a1,7] / +0x4 [bnez a2] -> the trap at +0x24 (not taken: s is 8-aligned);
     +0x8 a2 := total_in (s+16), +0xc a3 := total_out (s+40), +0x10 a5 := data_type (lw, s+88), +0x14 a4 := adler (s+96);
     +0x18..+0x1c a1 := the format "  tin=%lu tout=%lu adler=%08lx dtype=%d\n" (AddrU.a_note_counters_1); +0x20 [j dsl_note]
     with ra, sp, a0 = V unchanged: dsl_note runs at the caller's sp = SPF with the caller's frame [].
   Built modules used: DU/Sp/A_notecntL.zline_tin (the line), Printf_zfmts.ZF_tin, DslSpec/KitFacts (bytes_ok_*, repeatN_repeat,
   hexdigit_range, land15_range), DslSpec/ByteFacts.bytes_ok_repeat. Small pure lemmas proved here (RULING    ): udigits_aux_length,
   udecZ_length, sdecZ_length (11-15 D17b/DP/Sp/PA_model.v:67-82), hexdigits_aux_length, hex8_length, bytes_ok_hexdigits_aux,
   bytes_ok_hex8 (11-15 D17b/DP/Sp/PA_a26.v:458-474), rw_cells_nilO_r2 (11-15 PA_notemsg.v:109). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_notecntL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 LibRepCurDef_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** note_counters' format (r2 UBSan rodata, the AddrU name by content) *)
Definition A_FMT_tin_r2 : Z := AddrU.a_note_counters_1.   (** "  tin=%lu tout=%lu adler=%08lx dtype=%d\n" *)

(* ------------------------------------------------------------------ *)
(** ** Line lengths and bytes (RULING    ; 11-15 PA_model.v:67-82, PA_a26.v:458-474) *)
(* ------------------------------------------------------------------ *)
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
Lemma hexdigits_aux_length : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma hex8_length : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall f v acc, bytes_ok acc -> bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8 : forall v, bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

(** note_counters' line is 1 .. 239 bytes long (at most 6 + 24 + 6 + 24 + 7 + 20 + 7 + 25 + 1 = 120) *)
Lemma tin_line_len : forall a b c e,
  1 <= zlength (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DslZlib.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl) <= 239.
Proof.
  intros a b c e. pose proof (udecZ_length a) as L1. pose proof (udecZ_length b) as L2.
  pose proof (hex8_length c) as L3. pose proof (sdecZ_length e) as L4.
  (* in nat first: cbn under Z.of_nat leaves Pos.of_succ_nat terms *)
  assert (H : (1 <= length (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DslZlib.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl)
               <= 239)%nat).
  { unfold nl.
    (* the four rendered pieces as opaque lists (rewrite's keyed matching would unfold hex8's ++ body), so cbn computes only
       the literal strings' lengths *)
    set (p1 := udecZ a) in *. set (p2 := udecZ b) in *. set (p3 := DslZlib.hex8 c) in *. set (p4 := sdecZ e) in *.
    clearbody p1 p2 p3 p4. rewrite !length_app. cbn. lia. }
  unfold zlength. lia.
Qed.

(** an empty frame's cells (11-15 PA_notemsg.v:109 rw_cells_nilO) *)
Lemma rw_cells_nilO_r2 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(* ------------------------------------------------------------------ *)
(** ** The walk of the r2 UBSan note_counters (note_counters+0x0..+0x24) *)
(* ------------------------------------------------------------------ *)
Section NcWalk.
  Variables (F : bvmap 5 word) (fc : bv 32) (vA pv tin tout adler dtype : Z).

  Lemma nc_seg_r2 : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 tout)] ->
    rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 dtype)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 adler)] ->
    -2^31 <= dtype < 2^31 ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_FMT_tin_r2) (Z_to_bv 64 tin) (Z_to_bv 64 tout)
               (Z_to_bv 64 adler) (Z_to_bv 64 dtype) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_NOTE_r2) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_NOTE_COUNTERS_r2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PV8 PV0 PVH MI CIN COUT CDT CAD RDT K.
    unfold P_NOTE_COUNTERS_r2, P_DSL_NOTE_r2, A_FMT_tin_r2 in *.
    pose proof (land7_mod8 pv PV0 PV8) as PL7.
    (* andi a2,a1,7 ; bnez a2 -> the trap at note_counters+0x24: not taken *)
    zstep. rewrite PL7 in *. zstep. br_f Br. try clear Br.
    (* ld a2,16(a1) ; ld a3,40(a1) ; lw a5,88(a1) ; ld a4,96(a1) ; auipc a1 ; addi a1 ; j dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite sx32_small by lia.
    exact K.
  Qed.
End NcWalk.

(* ------------------------------------------------------------------ *)
(** ** The site from the dsl_note site (11-15 A_notecnt.v:72 note_counters_siteA) *)
(* ------------------------------------------------------------------ *)
Lemma note_counters_siteA_r2_of {rc : runConstT} : @note_siteG_r2_stmt rc -> @note_counters_siteA_r2_stmt rc.
Proof.
  intros NSG. unfold note_counters_siteA_r2_stmt. intros librep hp LR_FRAME LR_VM TW. unfold note_counters_siteA_r2_body.
  intros until fc. intros AOK MI ZC PV8 PV0 PVLO OBR FRM0.
  pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P in *.
  destruct ZC as (CIN & COUT & CDT & CAD & RIN & ROUT & RAD & RDT).
  pose proof (udecZ_length (zs_total_in z)) as L1. pose proof (udecZ_length (zs_total_out z)) as L2.
  pose proof (hex8_length (zs_adler z)) as L3. pose proof (sdecZ_length (zs_data_type z)) as L4.
  unfold ZArmsGen.note_counters. unfold wz in *.
  (* the walk first, then the note: Spec/Monad.implM_evt with the continuation "implM at the new state" *)
  eapply implM_evt; [| intros ms' H'; exact H'].
  eapply (nc_seg_r2 FR fc (ac_sp F + P_V_OFF) pv (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z));
    [exact PV8| exact PV0| lia| exact MEMI| exact CIN| exact COUT| exact CDT| exact CAD| exact RDT|].
  apply evt_done.
  eapply (NSG librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m c ZF_tin _
            [PA_lu (zs_total_in z); PA_lu (zs_total_out z); PA_lu (zs_adler z); PA_i (zs_data_type z)] A_FMT_tin_r2 [] []);
    [ exact AOK | exact MI | apply rw_cells_nilO_r2; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
    | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
    | vm_compute; reflexivity
    | cbn [app args_static_r2]; unfold arg_static_r2; rewrite !unsigned_lit by lia;
      split; [lia|]; split; [lia|]; split; [lia|]; split; [| exact I];
      split; [lia|]; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64);
      apply Z.mod_mod_divide; exists (2^32); reflexivity
    | unfold nl; apply A_notecntL.zline_tin; lia
    | vm_compute; reflexivity
    | apply tin_line_len
    | unfold nl; repeat first [apply bytes_ok_hex8| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                              | apply bytes_ok_app| apply bytes_ok_cons; [lia|]]
    | unfold zlength; cbn [length Z.of_nat]; lia
    | exact OBR
    | exact FRM0 ].
Qed.

(** THE SITE PROOF (      's request         a .DONE names a proof of the statement itself): the lemma at       's
    du/note_siteG_r2_proof. *)
Theorem note_counters_siteA_r2_proof {rc : runConstT} : @note_counters_siteA_r2_stmt rc.
Proof.
  exact (note_counters_siteA_r2_of (@note_siteG_r2_proof.note_siteG_r2_proof rc)).
Qed.
