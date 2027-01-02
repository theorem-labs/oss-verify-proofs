(*                               for        (                      ; RULING    ;       's message          fixed the shape):
   DU SITE PROOF note_msg_siteO_r2_proof (module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof) of
                                        (md5         ). Route: 11-15 PA_notemsg.v:117 (note_msg_siteO, w2 plain-tactic text), its
   walk 11-15 D17b/DU/Sp/U_notemsg.v:32 (nm_seg; statement only, its proof text is replay-stored and was not read) re-proved on
   the r2 UBSan code, and the string facts of 11-15 P_zmsgstr.v:56-79 with the slack bytes read off the r2 UBSan image.
   r2 UBSan code (symbol+offset;                               ): note_msg+0x0..+0x0c prologue (frame 32; ra, s0, s1);
   +0x10 [andi a2,a1,7] / +0x14 [bnez a2] -> the trap at +0x78 (not taken: s is 8-aligned); +0x18 s0 := V; +0x1c s1 := s->msg;
   +0x20 [beqz s1] -> +0x58..+0x74: "  msg none\n", epilogue, tail jump dsl_note; else +0x24..+0x28 strlen(msg), +0x2c..+0x54:
   "  msg", rc 0, msg, len, epilogue, tail jump dsl_report.
   THE LEMMA: note_msg_siteO_r2_of : note_siteG_r2_stmt -> report_siteGP_r2_stmt -> strlen_spec_r2_stmt -> note_msg_siteO_r2_stmt
   (premises exactly the three du/ statements). The closed theorem note_msg_siteO_r2_proof follows when       's du/
   note_siteG_r2_proof and report_siteGP_r2_proof are built. Built modules used:       D17b/DU/Tr2/Sp/{PA_fr_lib, PA_minv}
   (minvc_reframe, pconsts_transport, presP_arm, wpres_*, implM_prefix'), DU/Sp/U_zlinesD.zline_msg_none, Printf_zfmts.ZF_msg_none. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import strlen_spec_r2 note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof report_siteGP_r2_proof strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** note_msg's two strings (r2 UBSan rodata, AddrU names by content) *)
Definition A_STR_msg_r2 : Z := AddrU.a_note_msg_1.        (** "  msg" *)
Definition A_FMT_msg_none_r2 : Z := AddrU.a_note_msg_2.   (** "  msg none\n" *)

(* ------------------------------------------------------------------ *)
(** ** The walk of the r2 UBSan note_msg (note_msg+0x0..+0x78): the 11-15 DU nm_seg (U_notemsg.v:32) on r2 *)
(* ------------------------------------------------------------------ *)
Section NoteMsgWalk.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo vA pv ma : Z) (str slack : list byte).
  Hypothesis STRLEN : strlen_spec_r2_stmt.

  Lemma nm_seg_r2 : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    lo + 32 <= sp -> sp <= 2^64 -> pv mod 8 = 0 -> 0 <= pv /\ pv + 56 <= 2^64 -> (pv + 56 <= sp - 32 \/ sp <= pv + 48) ->
    stk psegs m lo sp -> mem_inv psegs m -> rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 ma)] ->
    (ma <> 0 -> bytes_at psegs m ma (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
                /\ ((- (ma + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
                /\ 0 <= ma /\ ma + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo) ->
    (ma = 0 -> forall (m' : word -> option byte) (z12 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_FMT_msg_none_r2) z12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_NOTE_r2) fc None m' (seg_rom psegs))) ->
    (ma <> 0 -> forall (m' : word -> option byte) (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       bytes_at psegs m' ma (str ++ Z_to_bv 8 0 :: slack) ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_STR_msg_r2) (Z_to_bv 64 0) (Z_to_bv 64 ma)
                  (Z_to_bv 64 (Z.of_nat (length str))) a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (Z_to_bv 64 P_DSL_REPORT_r2) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_NOTE_MSG_r2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LO SPH PV8 PVR PVSEP ST MI MC STRP K0 K1.
    unfold P_NOTE_MSG_r2, P_DSL_NOTE_r2, P_DSL_REPORT_r2, A_STR_msg_r2, A_FMT_msg_none_r2 in *.
    unfold strlen_spec_r2_stmt in STRLEN.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (land7_mod8 pv ltac:(lia) PV8) as PL7.
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* addi sp,-32 ; sd ra ; sd s0 ; sd s1 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
    (* andi a2,a1,7 ; bnez a2 -> the UBSan trap at note_msg+0x78: not taken (s is 8-aligned) *)
    zstep. rewrite PL7 in *. zstep. br_f Br. try clear Br.
    (* mv s0,a0 ; ld s1,48(a1) ; beqz s1 *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx (sp + -32) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    destruct (Z.eq_dec ma 0) as [M0|MN].
    - (* NULL: "  msg none" *)
      subst ma. br_t Br. try clear Br.
      (* auipc ; addi a1 ; mv a0,s0 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR1 ST1 sp. zstep. zstep.
      eapply K0; [reflexivity| exact MU1| exact WM1| exact MI1| exact ST1].
    - (* a string *)
      destruct (STRP MN) as (BY & NZ & PAD & MR & MHI).
      br_f Br. try clear Br.
      (* mv a0,s1 ; jal strlen *)
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (BY1 : bytes_at psegs mx ma (str ++ Z_to_bv 8 0 :: slack))
          by (eapply bytes_at_transport; [exact BY| exact MU1|]; rewrite length_app; cbn [length]; unfold outside; cbn; lia) end.
      eapply evt_cut.
      { eapply STRLEN with (a0 := Z_to_bv 64 ma) (str := str) (slack := slack);
          [rewrite unsigned_lit by lia; exact BY1| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI1]. }
      cbv beta. intros ms' PO. unfold strlen_post_r2 in PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
      rewrite unsigned_lit in BY2 by lia.
      rewrite (ret_pc_even (addr! (AddrU.f_note_msg + 0x2c))) by (cbn; lia).
      assert (FR2 : rw_cells psegs m2 (sp + -32) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
      assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      clear FR1 ST1.
      (* auipc ; addi a1 ; mv a4,a0 ; mv a0,s0 ; li a2,0 ; mv a3,s1 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_report *)
      do 9 zstep. release_frame FR2 ST2 sp. zstep. zstep.
      eapply K1; [exact MN| | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact BY2].
      eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End NoteMsgWalk.

(* ------------------------------------------------------------------ *)
(** ** The message table zmsgP_r2 (du/note_msg_siteO_r2) on the r2 UBSan image (11-15 P_zmsgstr.v:56-79 / U_zmsgstr.v:57-80) *)
(* ------------------------------------------------------------------ *)
(** strlen's slack after the string of message [msg] at [ma]: the 7 image bytes after its NUL, read off the r2 UBSan image
    (the 11-15 texts listed them by hand from their own image) *)
Definition zmsg_slack_r2 (msg ma : Z) : list byte :=
  match image_bytes psegs (ma + Z.of_nat (length (zmsg msg)) + 1) 7 with Some s => s | None => [] end.

(** zmsgP_r2's rows, one goal per message id (the 11-15 zmsg_rows, P_zmsgstr.v:40) *)
Local Ltac zmsg_rows H :=
  repeat match type of H with
         | (if (?msg =? ?c) then _ else _) = _ =>
             let E := fresh "E" in destruct (Z.eqb_spec msg c) as [E|E]; [subst msg; injection H as <-|]
         | (if (10 <=? ?msg) && (?msg <=? 27) then _ else _) = _ =>
             let R := fresh "R" in let C := fresh "C" in
             destruct ((10 <=? msg) && (msg <=? 27)) eqn:R; [injection H as <-| discriminate H];
             apply andb_prop in R as [R R']; apply Z.leb_le in R; apply Z.leb_le in R';
             assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
                         \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
                         \/ msg = 26 \/ msg = 27) by lia;
             clear R R'; repeat (destruct C as [->|C]); try subst msg
         | None = Some _ => discriminate H
         end.

(** zmsgP_r2's value is 0 exactly at MSG_NULL (P_zmsgstr.v:56) *)
Lemma zmsgP_r2_null : forall msg ma, zmsgP_r2 msg = Some ma -> (ma = 0 <-> msg = MSG_NULL).
Proof.
  intros msg ma H. unfold zmsgP_r2 in H. zmsg_rows H.
  all: split; intros X; [vm_compute in X; first [reflexivity| discriminate X]
                        | vm_compute in X; first [reflexivity| discriminate X]].
Qed.

(** a byte list by one boolean check *)
Lemma forall_byte_of_b : forall l : list Z, forallb (fun b => (0 <=? b) && (b <? 256)) l = true -> Forall (fun b => 0 <= b < 256) l.
Proof.
  intros l H. apply Forall_forall. intros x Hx. pose proof (proj1 (forallb_forall _ l) H x Hx) as E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

(** the string of every non-NULL message id zmsgP_r2 names, as strlen and dsl_report read it (P_zmsgstr.v:64) *)
Lemma zmsgP_r2_str : forall m msg ma, mem_inv psegs m -> zmsgP_r2 msg = Some ma -> ma <> 0 ->
  bytes_at psegs m ma (to_bytes (zmsg msg) ++ Z_to_bv 8 0 :: zmsg_slack_r2 msg ma)
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zmsg msg)) /\ length (zmsg_slack_r2 msg ma) = 7%nat
  /\ (length (to_bytes (zmsg msg)) <= 40)%nat /\ AddrU.img_lo < ma < AddrU.img_hi
  /\ Forall (fun b => 0 <= b < 256) (zmsg msg).
Proof.
  intros m msg ma MI H N. unfold zmsgP_r2 in H. zmsg_rows H.
  (* MSG_NULL: ma = 0 *)
  1: exfalso; apply N; reflexivity.
  (* vm_compute throughout (not cbv: cbv over [image_bytes psegs] does not finish); every sentence < 2 s (   ) *)
  all: split; [apply ro_bytes_at; [exact MI| vm_compute; discriminate| vm_compute; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]|].
  all: split; [vm_compute; intros X; decompose [or] X; try discriminate; contradiction|].
  all: split; [vm_compute; reflexivity|].
  all: split; [vm_compute; lia|].
  all: split; [vm_compute; split; reflexivity|].
  all: apply forall_byte_of_b; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The site: note_msg_siteO_r2 from the three statements (11-15 PA_notemsg.v:117 note_msg_siteO) *)
(* ------------------------------------------------------------------ *)
Section NoteMsgSiteOr2Proof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** a note post at sp = SPF relative to a memory reached by a write below SPF (PA_notemsg.v:94 noteG_post_preO) *)
  Lemma noteG_post_preO_r2 : forall F d c l m m1 frame (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) r s' ms',
    noteG_post_r2 librep hp F (ac_sp F) d c l m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' ->
    munch [(ac_lo F, ac_sp F)] m m1 -> wmono psegs m m1 -> presP F (winVP F) m m1 ->
    noteG_post_r2 librep hp F (ac_sp F) d c l m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms'.
  Proof.
    intros F d c l m m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' PO MU WM PR.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & E & FRM & ES & MC & FRC & PR' & MU' & WM').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact E|]. split; [exact FRM|]. split; [exact ES|]. split; [exact MC|]. split; [exact FRC|].
    split; [eapply presP_trans; [exact PR| exact PR']|].
    split; [| eapply wmono_trans; [exact WM| exact WM']].
    eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU']. unfold sub_fp, noteW_G_r2; cbn [outside]; intros; lia.
  Qed.

  (** an empty frame's cells (PA_notemsg.v:109 rw_cells_nilO) *)
  Lemma rw_cells_nilO_r2 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; lia].
    - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
  Qed.
End NoteMsgSiteOr2Proof.

(** THE LEMMA        fixed (its message d795c46a): the site from the note, report and strlen statements *)
Lemma note_msg_siteO_r2_of {rc : runConstT} :
  @note_siteG_r2_stmt rc -> @report_siteGP_r2_stmt rc -> strlen_spec_r2_stmt -> @note_msg_siteO_r2_stmt rc.
Proof.
  intros NSG RSG STRLEN. unfold note_msg_siteO_r2_stmt. intros librep hp LR_FRAME LR_VM TW. unfold note_msg_siteO_r2_body.
  intros until fc. intros AOK MI ZM MC PV8 PV0 PVLO OBR FRM0.
  pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P in *.
  pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
  unfold wz in *.
  (* the relation after note_msg's three prologue stores below SPF *)
  assert (PACK : forall m1, munch [(ac_sp F - 32, ac_sp F)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                 stk psegs m1 (ac_lo F) (ac_sp F) ->
                 MemInvPc librep hp F d st m1 c /\ presP F (winVP F) m m1 /\ munch [(ac_lo F, ac_sp F)] m m1).
  { intros m1 MU1 WM1 MI1 ST1.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| | |];
        cbn [disjoint_from]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; repeat split; try exact I; lia. }
    split. { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
               try first [exact BAND1| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                         | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
             all: try (eapply arena_chain_blocks_of; exact CH).
             all: try (unfold wbelow; repeat constructor; cbn; clear -ALO ELO EVO; lia).
             all: unfold zlength in *; lia. }
    split. { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
             apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
    eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia. }
  destruct (Z.eq_dec ma 0) as [EM|NM].
  - (* ===== msg == NULL: "  msg none" ===== *)
    pose proof (proj1 (zmsgP_r2_null _ _ ZM) EM) as EN.
    subst ma. unfold ZArmsGen.note_msg, nm_lineP_r2. rewrite EN, Z.eqb_refl.
    apply implM_prefix'.
    eapply (nm_seg_r2 FR fc (ac_sp F) (ac_lo F) (ac_sp F + P_V_OFF) pv 0 [] [] STRLEN);
      [lia| lia| exact PV8| lia| lia| exact ST| exact MEMI| exact MC| intros X; exfalso; apply X; reflexivity| | intros X; exfalso; apply X; reflexivity].
    intros _ m1 z12 MU1 WM1 MI1 ST1. apply evt_done.
    destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1).
    eapply implM_mono.
    { eapply (NSG librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c ZF_msg_none (s"  msg none" ++ nl) [] A_FMT_msg_none_r2 [] []);
        [ exact AOK | exact MC1 | apply rw_cells_nilO_r2; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
        | vm_compute; reflexivity
        | cbn; exact I
        | unfold nl; apply U_zlinesD.zline_msg_none
        | vm_compute; reflexivity
        | unfold nl, zlength; cbn; lia
        | unfold nl; repeat first [apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]]
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OBR
        | exact FRM0 ]. }
    intros r s' ms' PO. eapply noteG_post_preO_r2; [exact PO| exact MUL1| exact WM1| exact PR1].
  - (* ===== a string the table names (z_errmsg's or inflate's literal): strlen, the "  msg" report ===== *)
    assert (EN : (zs_msg z =? MSG_NULL) = false) by (apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgP_r2_null _ _ ZM) X))).
    unfold ZArmsGen.note_msg, nm_lineP_r2. rewrite EN.
    pose proof (zmsgP_r2_str m (zs_msg z) ma MEMI ZM NM) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB).
    apply implM_prefix'.
    eapply (nm_seg_r2 FR fc (ac_sp F) (ac_lo F) (ac_sp F + P_V_OFF) pv ma (to_bytes (zmsg (zs_msg z))) (zmsg_slack_r2 (zs_msg z) ma) STRLEN);
      [lia| lia| exact PV8| lia| lia| exact ST| exact MEMI| exact MC| | intros X; exfalso; lia| ].
    { intros _. split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
      split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
      split; [lia|]. clear - ELEN EPR AL CE ALO. cbn [Z.of_nat Pos.of_succ_nat]. lia. }
    intros _ m1 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 MU1 WM1 MI1 ST1 BY1. apply evt_done.
    destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1).
    rewrite to_bytes_length.
    eapply implM_mono.
    { eapply (RSG librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c (s"  msg") (zmsg (zs_msg z)) A_STR_msg_r2 ma 0 []);
        [ exact AOK | exact MC1 | apply rw_cells_nilO_r2; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | vm_compute; reflexivity
        | cbn; lia
        | lia
        | exact EFB
        | apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY1))
        | lia
        | clear -EPR ELEN; rewrite to_bytes_length in ELEN; unfold zlength; lia
        | exact OBR
        | exact FRM0 ]. }
    intros r s' ms' PO. eapply noteG_post_preO_r2; [exact PO| exact MUL1| exact WM1| exact PR1].
Qed.

(** THE SITE PROOF: the lemma at       's three proofs (du/note_siteG_r2_proof 183ab7fc, du/report_siteGP_r2_proof 010d8670,
    du/strlen_spec_r2_proof) *)
Theorem note_msg_siteO_r2_proof {rc : runConstT} : @note_msg_siteO_r2_stmt rc.
Proof.
  exact (note_msg_siteO_r2_of (@note_siteG_r2_proof.note_siteG_r2_proof rc) (@report_siteGP_r2_proof.report_siteGP_r2_proof rc)
           strlen_spec_r2_proof.strlen_spec_r2).
Qed.
