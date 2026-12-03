(*                          (api r2          UBSAN, pin                     , lps         ): the proof of segment U_V5_SUB5,
   statement D17b/DU/Tr2/Seg/U_V_stmts.V_check_stmt 6 (the VM sub-op table word 5 = CHECK sub 6 "expect obj", entry
   target_run+0x1cc8, exit the join target_run+0x29a4 or the fail tail target_run+0x1f3c through chk_fail).
   Port of the 11-15 proof D17b/DP/Sp/P_fr_vobj.v (V_obj_proof l.354-704, its helpers l.149-349), the same steps, over the
   r2 UBSan machine walk SegU05.U_V5_SUB5_walk (port of 11-15 P_tr_Vo.v; the operand reads are out of line in the r2 UBSan pin).
   Small helpers proved here under their 11-15 names (RULING    ): Z_nat_N, pws_nthN, hs_rel_nth_error, slot_facts
   (P_fr_td.v:90, :233-264), ZN_eqb (P_fr_vchk.v:644), bindD_pure_eval, ser_refuses, z_serD_eval (P_vop_lib.v:31, :171-178),
   rw_cells_presP, rw2_bytes_at, scr_recast2, scr2_recast, ser_close_facts (P_fr_vobj.v:149-343).
   Imported (built or published r2 modules,    ):       's D17b/DU/Tr2/Sp/PA_fr_lib (minvc_reframe, presP_trans, ...), the
   shared UBSan VM check modules D17b/DU/Tr2/Pf/U_Vchk_lib (             ,           chk_finish, minv_machine, readers),
   U_Vchk_lib2 (             ,           l0_pre, minv_advance, note_side, close_mid), U_S06_VOP_wH (             ,         ).
   Section hypotheses (        R1, R3;              section 2):
     AMP            = 11-15 P_fr_vobj.v:57 (arm_machP);
     TW             = 11-15 P_fr_vobj.v:58 (towrite_stmt);
     note_siteP_r2  = the 11-15 lemma note_siteP (P_fr_note.v:423), used at P_fr_vobj.v:63 (NOTE):                                 ;
     ser_siteP_r2   = the 11-15 lemma ser_siteP (P_fr_vobj.v:197), used at P_fr_vobj.v:550:                                 
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2 ser_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_Vchk_lib U_Vchk_lib2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec.   (* LAST (the machine walk below needs Z_lxor_range) *)

(*                          (api r2          UBSAN, pin                     , lps         ): the machine walks of the VM frame's
   CHECK arm sub 6 (expect obj), target_run+0x1cc8 (VM sub-op table word 5). Port of the 11-15 plain D17b/DP/Sp/P_tr_Vo.v (tr_V6a,
   tr_V6r, tr_R_stub, tr_V6b, tr_V6e, obj_mism, ser_h', line_recast_ser, ser_recast_line) to the r2 UBSan pin. r2 UBSan
   differences: the operand reads are OUT OF LINE (U_u8.dsl_u8_spec, U_u32.dsl_u32_spec: slot, kind, want_n, want_h lo, want_h hi;
   dsl_vop_u64 is two dsl_u32 here), the arm parks its operands in s0 s1 s2 s3 s4 and restores s3 := [SPF+224] (band B, the FNV
   basis) and s4 := 8 before it leaves, the &h[slot] UBSan traps (target_run+0x2664 overflow, +0x2670 null) are shown not taken,
   S is at SPF+264 (the line buffer), the obj line's two stack words at SPF+0 and SPF+8. Symbol plus offset only. *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the obj arm's format strings and words (r2 UBSan, by AddrU name; texts = the 11-15 Printf_fmts FMT_expect_obj family) *)
Definition P_FMT_OBJ_SHORT : Z := AddrU.a_target_run_55.   Definition P_FMT_OBJ_RANGE : Z := AddrU.a_target_run_62.
Definition P_FMT_OBJ_DEAD : Z := AddrU.a_target_run_84.    Definition P_FMT_OBJ_KIND : Z := AddrU.a_target_run_87.
Definition P_FMT_OBJ_UNSUP : Z := AddrU.a_target_run_75.   Definition P_FMT_OBJ : Z := AddrU.a_target_run_88.
Definition P_STR_EMPTY : Z := AddrU.a_target_run_12.       Definition P_STR_TRUNC : Z := AddrU.a_target_run_11.
Definition P_STR_PASS : Z := AddrU.a_target_run_73.        Definition P_STR_FAIL : Z := AddrU.a_target_run_60.
Definition sfx_str (trunc : bool) : Z := if trunc then P_STR_TRUNC else P_STR_EMPTY.
Definition pf_str (ok : bool) : Z := if ok then P_STR_PASS else P_STR_FAIL.
(** the return points of the obj arm's note sites *)
Definition P_OBJ_SHORT_RET : Z := (addr! (AddrU.f_target_run + 0x1d10)).   (** after the short line: j P_T_FAIL *)
Definition P_OBJ_RESTORE : Z := (addr! (AddrU.f_target_run + 0x2884)).     (** after range / dead: s4 := 8 ; s3 := [SPF+224] ; j P_T_FAIL *)
Definition P_OBJ_KIND_RET : Z := (addr! (AddrU.f_target_run + 0x29d0)).    (** after the kind line: j P_OBJ_RESTORE *)
Definition P_OBJ_UNSUP_RET : Z := (addr! (AddrU.f_target_run + 0x26b8)).   (** after the unsupported line: j P_OBJ_RESTORE *)
Definition P_OBJ_END : Z := (addr! (AddrU.f_target_run + 0x2a60)).         (** after the obj line: s3 := [SPF+224] ; bnez s2 -> fail ; j join *)

(** target_run's r2 UBSan register file with s3 s4 (x19 x20) free: the obj arm parks want_n / want_h's high word there *)
Definition oregsU (SPF : Z) (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
      x19 x20 x21 (Z_to_bv 64 (SPF + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
      (Z_to_bv 64 (SPF + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31.
Lemma plregs_oregsU : forall SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31,
  plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31
  = oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 x26 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Local Ltac unf := unfold plregs, oregsU, P_FNV_BASIS, P_FNV_PRIME, P_JOIN, P_DSL_VNOTE, P_DSL_SERIALIZE, P_V_OBJ, P_T_FAIL,
                         P_FMT_OBJ_SHORT, P_FMT_OBJ_RANGE, P_FMT_OBJ_DEAD, P_FMT_OBJ_KIND, P_FMT_OBJ_UNSUP, P_FMT_OBJ,
                         P_STR_EMPTY, P_STR_TRUNC, P_STR_PASS, P_STR_FAIL, P_OBJ_SHORT_RET, P_OBJ_RESTORE, P_OBJ_KIND_RET,
                         P_OBJ_UNSUP_RET, P_OBJ_END, ArmStmtP.P_SER_RA_OBJ, P_VH_OFF, P_VH_END in *.

(** ** V's pc moved by the operand reads *)
Lemma mv_pc_set_pc : forall v q, mv_pc (set_pc v q) = q. Proof. intros [] q; reflexivity. Qed.
Lemma mv_fe_set_pc : forall v q, mv_frame_end (set_pc v q) = mv_frame_end v. Proof. intros [] q; reflexivity. Qed.
Lemma mv_prog_set_pc : forall v q, mv_prog (set_pc v q) = mv_prog v. Proof. intros [] q; reflexivity. Qed.
Lemma mv_prog_len_set_pc : forall v q, mv_prog_len (set_pc v q) = mv_prog_len v. Proof. intros [] q; reflexivity. Qed.
Lemma mv_h_set_pc : forall v q, mv_h (set_pc v q) = mv_h v. Proof. intros [] q; reflexivity. Qed.
Lemma set_pc_set_pc : forall v a b, set_pc (set_pc v a) b = set_pc v b. Proof. intros [] a b; reflexivity. Qed.

Lemma setpc_wf : forall v q, vmc_wf v -> 0 <= q <= mv_frame_end v -> vmc_wf (set_pc v q).
Proof. intros v q WF Q. pose proof (wf_frame_end v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.

Lemma u8_pre_setpc : forall vA v payload q, u8_pre vA v payload -> mv_pc v <= q <= mv_frame_end v -> u8_pre vA (set_pc v q) payload.
Proof.
  intros vA v payload q (WF & AL & VP & VB & PL & LE & FE & PP & SEP) Q. pose proof (wf_pc v WF) as R. unfold zu64 in R.
  split; [apply setpc_wf; [exact WF| lia]|]. cbn. repeat split; try assumption; lia.
Qed.

(** the out-of-line reads inside the frame, in closed form *)
Definition u32_at (payload : list byte) (pc : Z) : Z :=   (* 11-15 D17b/DP/Sp/P_tr_Vc.v:212, same body *)
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * (zbyte_at payload (pc + 2) + 256 * zbyte_at payload (pc + 3)).
Lemma u32_at_range : forall payload pc, 0 <= u32_at payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_at.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.

Lemma u8_val_in : forall v payload, mv_pc v < mv_frame_end v -> u8_val v payload = zbyte_at payload (mv_pc v).
Proof. intros v payload H. unfold u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.
Lemma u8_pc_in : forall v, mv_pc v < mv_frame_end v -> u8_pc v = mv_pc v + 1.
Proof. intros v H. unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity. Qed.

Lemma u32_fun_in : forall fe payload pc, pc + 4 <= fe -> u32_fun fe payload pc = (u32_at payload pc, pc + 4).
Proof.
  intros fe payload pc H. unfold u32_fun, obyte.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbv beta iota zeta.
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbv beta iota zeta.
  replace (pc + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbv beta iota zeta.
  replace (pc + 1 + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbv beta iota zeta.
  unfold u32_at. replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. f_equal; lia.
Qed.
Lemma u32_val_in : forall v payload, mv_pc v + 4 <= mv_frame_end v -> u32_val v payload = u32_at payload (mv_pc v).
Proof. intros v payload H. unfold u32_val. rewrite u32_fun_in by exact H. reflexivity. Qed.
Lemma u32_pc_in : forall v payload, mv_pc v + 4 <= mv_frame_end v -> u32_pc v payload = mv_pc v + 4.
Proof. intros v payload H. unfold u32_pc. rewrite u32_fun_in by exact H. reflexivity. Qed.

(** ** the S struct over the line buffer: [CB 240] re-read as h / n / truncated / 220 junk, and back (11-15 P_tr_Vo.v:43-80) *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  assert (R : 0 <= zjunk bs < 2^32).
  { unfold zjunk. rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Lemma line_recast_ser : forall m A (line : list byte), rw_cells psegs m A [CB 240 line] ->
  rw_cells psegs m A (ser_cells (zjunk (firstn 8 line)) (zjunk (firstn 8 (skipn 8 line))) (zjunk (firstn 4 (skipn 16 line))) (skipn 20 line)).
Proof.
  intros m A line H.
  assert (L : length line = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold ser_cells. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn. rewrite length_skipn. lia.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line))); C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line)))); C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line)))); CB 220 (skipn 20 line)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 line)))] ++ cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 line))))] ++ cells_bytes [C4 (Z_to_bv 64 (zjunk (firstn 4 (skipn 16 line))))] ++ (skipn 20 line ++ [])).
    rewrite !junk8_C8, junk4_C4 by (rewrite ?length_firstn, ?length_skipn; lia). cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    assert (E : forall l : list byte, firstn 8 l ++ (firstn 8 (skipn 8 l) ++ (firstn 4 (skipn 16 l) ++ skipn 20 l)) = l).
    { intros l. replace (skipn 20 l) with (skipn 4 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 4 (skipn 16 l)).
      replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
      rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
    rewrite <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.

Lemma ser_recast_line : forall m A h n t rest, rw_cells psegs m A (ser_cells h n t rest) ->
  rw_cells psegs m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

(** the footprint of the operand reads: V.pc and dsl_u32's 32-byte frame below sp *)
Definition oW6 (SPF : Z) : list (Z * Z) := [(SPF + 504 + 16, SPF + 504 + 24); (SPF - 32, SPF)].
Lemma munch_rd1 : forall SPF m m1 m2, munch (oW6 SPF) m m1 -> munch [(SPF + 504 + 16, SPF + 504 + 24)] m1 m2 -> munch (oW6 SPF) m m2.
Proof. intros SPF m m1 m2 H1 H2. eapply munch_trans; [exact H1|]. eapply munch_weaken; [| exact H2]. intros x Hx. unfold oW6 in Hx. cbn in *. tauto. Qed.

(** ** V_obj part a, target_run+0x1cc8 -> the dsl_serialize call (or one of the four early FAIL lines) *)
Lemma tr_U6a : forall (Q : machine_state -> Prop) (SPF lo : Z) (k : pconst) (rep : Z) (v : vmc) (payload : list byte) (line : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  AddrU.img_hi <= lo -> lo + 32 <= SPF -> SPF + P_TR_FRAME <= 2^64 ->
  VAT psegs m (SPF + P_V_OFF) v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload -> u8_pre (SPF + P_V_OFF) v payload ->
  mv_prog v + mv_prog_len v <= lo -> stk psegs m lo SPF ->
  rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) -> rw_cells psegs m (SPF + P_S_OFF) [CB 240 line] ->
  let slot := zbyte_at payload (mv_pc v) in let kind := zbyte_at payload (mv_pc v + 1) in
  let want_n := u32_at payload (mv_pc v + 2) in let wlo := u32_at payload (mv_pc v + 6) in let whi := u32_at payload (mv_pc v + 10) in
  (* exit 1: fewer than 14 operand bytes: the short FAIL line (ra target_run+0x1d10) *)
  (mv_frame_end v - mv_pc v < 14 ->
     evt psegs Q (MS (oregsU SPF (Z_to_bv 64 P_OBJ_SHORT_RET) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_OBJ_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exits 2-4: the range / dead / kind FAIL lines, after all fourteen operand bytes were consumed *)
  (forall (m' : word -> option byte) (fmt ra : Z) (y13 y14 y15 y16 y17 y20 : word) (kd p n : Z), 14 <= mv_frame_end v - mv_pc v ->
     (16 <= slot /\ fmt = P_FMT_OBJ_RANGE /\ ra = P_OBJ_RESTORE
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd = 0 /\ fmt = P_FMT_OBJ_DEAD /\ ra = P_OBJ_RESTORE
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd <> 0 /\ kd <> kind /\ fmt = P_FMT_OBJ_KIND /\ ra = P_OBJ_KIND_RET
         /\ y13 = Z_to_bv 64 kind /\ y14 = Z_to_bv 64 kd) ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 14)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (oregsU SPF (Z_to_bv 64 ra) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 fmt)
                          (Z_to_bv 64 slot) y13 y14 y15 y16 y17 (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) y20 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 5: at dsl_serialize with S initialised: a0 = kind (= h[slot].kind), a1 = p, a2 = n, a3 = &S *)
  (forall (m' : word -> option byte) (p n : Z) (y14 y15 y16 y17 : word), 14 <= mv_frame_end v - mv_pc v -> slot < 16 ->
     nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 14)) -> u8ro psegs m' (mv_prog v) payload ->
     rw_cells psegs m' (SPF + P_S_OFF) (ser_cells P_FNV_BASIS 0 0 (skipn 20 line)) ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF - 32, SPF); (SPF + P_S_OFF, SPF + P_S_OFF + 20)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (oregsU SPF (Z_to_bv 64 ArmStmtP.P_SER_RA_OBJ) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 kind)
                          (Z_to_bv 64 p) (Z_to_bv 64 n) (Z_to_bv 64 (SPF + P_S_OFF)) y14 y15 y16 y17 (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) (Z_to_bv 64 whi)
                          x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 16)
                       x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_OBJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB V MI PB PRE PLO ST BB HL. cbv zeta. intros K1 K2 K5.
  unfold P_V_OFF, P_TR_FRAME, P_S_OFF, P_BANDB_OFF in *.
  pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HLEN.
  pose proof (wf_h v WF) as HWF. unfold zu64 in R1, R2, R5. unfold NHANDLES in HLEN.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  unf.
  pose proof V as V0. vat_open V0.
  (* ld pc ; ld fe ; sub avail ; li a0,13 ; bltu 13,avail -> +0x1f50 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 14) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; j +0x1d08 ; addi a0 ; jal vnote *) zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V0.
  pose proof (munch_refl (oW6 SPF) m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  (* +0x1f50: addi a0 ; jal dsl_u8 (slot) *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact V| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f58))) by (cbn; lia).
  rewrite (u8_val_in v payload) by lia. rewrite (u8_pc_in v) in V1 by lia.
  pose proof (u8_pre_setpc _ _ _ (mv_pc v + 1) PRE ltac:(lia)) as PRE1.
  assert (ST1 : stk psegs m1 lo SPF) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
  pose proof (munch_rd1 _ _ _ _ MU0 MU1) as MU1'. pose proof (wmono_trans _ _ _ _ WM0 WM1) as WM1'. clear MU0 WM0 MU1 WM1.
  (* mv s0,a0 ; addi a0 ; jal dsl_u8 (kind) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f64))) by (cbn; lia).
  rewrite (u8_val_in (set_pc v (mv_pc v + 1)) payload) by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite (u8_pc_in (set_pc v (mv_pc v + 1))) in V2 by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite !mv_pc_set_pc, set_pc_set_pc in *. rewrite mv_prog_set_pc in PB2.
  replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V2 by lia.
  pose proof (u8_pre_setpc _ _ _ (mv_pc v + 2) PRE ltac:(lia)) as PRE2.
  assert (ST2 : stk psegs m2 lo SPF) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
  pose proof (munch_rd1 _ _ _ _ MU1' MU2) as MU2'. pose proof (wmono_trans _ _ _ _ WM1' WM2) as WM2'. clear MU1' WM1' MU2 WM2 ST1.
  (* mv s1,a0 ; addi a0 ; jal dsl_u32 (want_n) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) (set_pc v (mv_pc v + 2)) payload lo m2); [exact V2| exact PB2| exact MI2| exact PRE2| exact ST2| lia| lia| exact PLO]|].
  cbv beta. intros ms3 (c1 & c11 & c12 & c13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f70))) by (cbn; lia).
  rewrite (u32_val_in (set_pc v (mv_pc v + 2)) payload) by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite (u32_pc_in (set_pc v (mv_pc v + 2)) payload) in V3 by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite !mv_pc_set_pc, set_pc_set_pc in *. rewrite mv_prog_set_pc in PB3.
  replace (mv_pc v + 2 + 4) with (mv_pc v + 6) in V3 by lia.
  pose proof (u8_pre_setpc _ _ _ (mv_pc v + 6) PRE ltac:(lia)) as PRE3.
  pose proof (munch_trans _ _ _ _ MU2' MU3) as MU3'. pose proof (wmono_trans _ _ _ _ WM2' WM3) as WM3'. clear MU2' WM2' MU3 WM3.
  (* mv s3,a0 ; addi a0 ; jal dsl_u32 (want_h lo) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) (set_pc v (mv_pc v + 6)) payload lo m3); [exact V3| exact PB3| exact MI3| exact PRE3| exact ST3| lia| lia| exact PLO]|].
  cbv beta. intros ms4 (d1 & d11 & d12 & d13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & ST4).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f7c))) by (cbn; lia).
  rewrite (u32_val_in (set_pc v (mv_pc v + 6)) payload) by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite (u32_pc_in (set_pc v (mv_pc v + 6)) payload) in V4 by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite !mv_pc_set_pc, set_pc_set_pc in *. rewrite mv_prog_set_pc in PB4.
  replace (mv_pc v + 6 + 4) with (mv_pc v + 10) in V4 by lia.
  pose proof (u8_pre_setpc _ _ _ (mv_pc v + 10) PRE ltac:(lia)) as PRE4.
  pose proof (munch_trans _ _ _ _ MU3' MU4) as MU4'. pose proof (wmono_trans _ _ _ _ WM3' WM4) as WM4'. clear MU3' WM3' MU4 WM4.
  (* mv s2,a0 ; addi a0 ; jal dsl_u32 (want_h hi) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) (set_pc v (mv_pc v + 10)) payload lo m4); [exact V4| exact PB4| exact MI4| exact PRE4| exact ST4| lia| lia| exact PLO]|].
  cbv beta. intros ms5 (e1 & e11 & e12 & e13 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & ST5).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1f88))) by (cbn; lia).
  rewrite (u32_val_in (set_pc v (mv_pc v + 10)) payload) by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite (u32_pc_in (set_pc v (mv_pc v + 10)) payload) in V5 by (rewrite mv_pc_set_pc, mv_fe_set_pc; lia).
  rewrite !mv_pc_set_pc, set_pc_set_pc in *. rewrite mv_prog_set_pc in PB5.
  replace (mv_pc v + 10 + 4) with (mv_pc v + 14) in V5 by lia.
  pose proof (munch_trans _ _ _ _ MU4' MU5) as MU5'. pose proof (wmono_trans _ _ _ _ WM4' WM5) as WM5'. clear MU4' WM4' MU5 WM5.
  clear V1 V2 V3 V4 PB1 PB2 PB3 PB4 MI1 MI2 MI3 MI4 ST2 ST3 ST4 PRE1 PRE2 PRE3 PRE4.
  assert (BB5 : rw_cells psegs m5 (SPF + 152) (const_cellsB k rep)) by (eapply rw_cells_transport; [exact BB| exact MU5'| exact WM5'| unfold oW6; rewrite const_cellsB_size; cbn; lia]).
  assert (HL5 : rw_cells psegs m5 (SPF + 264) [CB 240 line]) by (eapply rw_cells_transport; [exact HL| exact MU5'| exact WM5'| unfold oW6; cbn; lia]).
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0. pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  pose proof (u32_at_range payload (mv_pc v + 2)) as WNR. pose proof (u32_at_range payload (mv_pc v + 6)) as WLR. pose proof (u32_at_range payload (mv_pc v + 10)) as WHR.
  unfold oW6 in MU5'.
  (* bltu s0,s10(16) -> +0x2650 *)
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br. (* +0x1f8c auipc ; addi fmt ; j +0x2878 ; addi a0 ; mv a2,s0 ; jal vnote *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m5 _ _ _ _ _ _ _ _ 0 0 0); [lia| left; repeat split; lia| exact V5| exact PB5| exact MU5'| exact WM5'| exact MI5| exact ST5]. }
  br_t Br. clear Br.
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V5 as V6.
  apply (proj1 (VAT_hsplit psegs _ (SPF + 504) (set_pc v (mv_pc v + 14)) ltac:(rewrite mv_h_set_pc; exact HLEN))) in V6.
  destruct V6 as (VLO & VH & VHI). rewrite mv_h_set_pc in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs _ (SPF + 504 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 504 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 696 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  clear VLO VH1 VH2 VHI.
  (* +0x2650: mv s4,a0 ; slli a0,s0,3 ; slli a1,s0,5 ; sub a1 ; add a0,s6,a1 *)
  zstep. zstep. zstep. zstep. zstep.
  set (sl := zbyte_at payload (mv_pc v)) in *.
  assert (E24 : Z.shiftl sl 5 + - Z.land (Z.shiftl sl 3) 18446744073709551615 = 24 * sl).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite !Z.shiftl_mul_pow2 by lia.
    change (2^3) with 8. change (2^5) with 32. rewrite Z.mod_small by lia. lia. }
  rewrite !E24. clear E24.
  remember (SPF + 696 + 24 * sl) as hA eqn:EhA.
  (* bltu a0,a1 -> UBSan trap (pointer overflow): not taken *)
  zstep. br_f Br. clear Br.
  (* lw a4,0(a0) : the slot's kind *)
  zstep. rewrite (sx32_small kd) by lia.
  (* beqz a4 -> the dead line *)
  zstep.
  destruct (Z.eq_dec kd 0) as [KD0|KDN].
  { br_t Br. clear Br. subst kd. (* +0x2870: auipc ; addi fmt ; addi a0 ; mv a2,s0 ; jal vnote *) zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m5 _ _ _ _ _ _ _ _ 0 p n); [lia| right; left; repeat split; first [lia| exact NTH| reflexivity]| exact V5| exact PB5| exact MU5'| exact WM5'| exact MI5| exact ST5]. }
  br_f Br. clear Br.
  (* beqz a0 -> UBSan trap (null): not taken *)
  zstep. br_f Br. clear Br.
  (* bne a4,s1 -> the kind line *)
  zstep.
  destruct (Z.eq_dec kd (zbyte_at payload (mv_pc v + 1))) as [KE|KNE].
  2:{ br_t Br. clear Br. (* +0x29b8: auipc ; addi fmt ; addi a0 ; mv a2,s0 ; mv a3,s1 ; jal vnote *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m5 _ _ _ _ _ _ _ _ kd p n); [lia| right; right; repeat split; first [lia| exact NTH| reflexivity]| exact V5| exact PB5| exact MU5'| exact WM5'| exact MI5| exact ST5]. }
  br_f Br. clear Br. subst kd.
  (* ld p ; ld n ; S init: ld basis,224 ; sd 264 ; sd 0,272 ; sw 0,280 ; addi a3 ; mv a0,s1 ; jal dsl_serialize *)
  pose proof (munch_refl [(SPF + 264, SPF + 284)] m5) as MUs. pose proof (wmono_refl psegs m5) as WMs.
  assert (MU6 : munch [(SPF + 504 + 16, SPF + 504 + 24); (SPF - 32, SPF); (SPF + 264, SPF + 264 + 20)] m m5).
  { eapply munch_weaken; [| exact MU5']. intros x Hx. cbn in *. tauto. }
  clear MU5'.
  pose proof (conj PB5 (conj V5 ST5)) as SAVE. clear PB5 V5 ST5.
  apply line_recast_ser in HL5. unfold ser_cells in HL5. unfold const_cellsB in BB5.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct SAVE as (PB5 & V5 & ST5).
  eapply (K5 _ p n); [lia| lia| first [exact NTH| reflexivity]| lia| | | | | | exact MI5| ].
  - unfold VAT in V5 |- *. eapply rw_cells_transport; [exact V5| exact MUs| exact WMs| rewrite vcells_size; cbn; lia].
  - eapply (u8ro_transport psegs _ m5); [exact PB5| exact MUs| cbn; lia].
  - unfold ser_cells. exact HL5.
  - exact MU6.
  - first [exact WM5'| eapply wmono_trans; [exact WM5'| exact WMs]].
  - eapply stk_transport_disjoint; [exact ST5| exact MUs| exact WMs| cbn; lia].
Qed.

(** ** target_run+0x2884 (after the range / dead lines, and the kind / unsupported lines through their stubs): li s4,8 ;
    ld s3,224(sp) (band B: the FNV basis) ; j T_FAIL *)
Lemma tr_U6r : forall (Q : machine_state -> Prop) (SPF : Z) (k : pconst) (rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_OBJ_RESTORE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BB K. unfold P_TR_FRAME, P_BANDB_OFF, const_cellsB in *. unf.
  zstep. zstep. zstep. exact K.
Qed.

(** the `j target_run+0x2884` stubs after the kind / unsupported lines *)
Lemma tr_R_stub : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [P_OBJ_KIND_RET; P_OBJ_UNSUP_RET] ->
  evt psegs Q (MS R F (Z_to_bv 64 P_OBJ_RESTORE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

(** the `j T_FAIL` stub after the short line (target_run+0x1d10) *)
Lemma tr_F_stub6 : forall (Q : machine_state -> Prop) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evt psegs Q (MS R F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 P_OBJ_SHORT_RET) fc None m (seg_rom psegs)).
Proof. intros Q R F fc m K. unf. zstep. exact K. Qed.

(** ** target_run+0x2a60 after the obj line: ld s3,224(sp) ; bnez s2 -> T_FAIL ; j join *)
Lemma tr_U6e : forall (Q : machine_state -> Prop) (SPF mism : Z) (k : pconst) (rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) -> 0 <= mism < 2^64 ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 mism) (Z_to_bv 64 P_FNV_BASIS) x20 x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if mism =? 0 then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 mism) x19 x20 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_OBJ_END) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BB MR K. unfold P_TR_FRAME, P_BANDB_OFF, const_cellsB in *. unf.
  zstep. zstep. destruct (Z.eqb_spec mism 0) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** ** the close + compare + line of V_obj, from dsl_serialize's return (target_run+0x269c) (11-15 P_tr_Vo.v:321-426) *)
Definition obj_mism (sn want_n h' want_h : Z) : Z := Z.lor (Z.lxor sn want_n) (Z.lxor h' want_h).
Lemma obj_mism_zero : forall sn want_n h' want_h, 0 <= sn -> 0 <= want_n -> 0 <= h' -> 0 <= want_h ->
  (obj_mism sn want_n h' want_h =? 0) = ((want_n =? sn) && (want_h =? h')).
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mism.
  pose proof (proj2 (Z.lxor_nonneg sn want_n) ltac:(lia)) as L1. pose proof (proj2 (Z.lxor_nonneg h' want_h) ltac:(lia)) as L2.
  pose proof (Z.lor_nonneg (Z.lxor sn want_n) (Z.lxor h' want_h)) as L3.
  destruct (Z.eqb_spec want_n sn) as [E1|N1]; destruct (Z.eqb_spec want_h h') as [E2|N2]; cbn [andb].
  - subst. rewrite !Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [_ X]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
  - apply Z.eqb_neq. intros X. apply Z.lor_eq_0_iff in X. destruct X as [X _]. apply Z.lxor_eq in X. lia.
Qed.
Lemma obj_mism_range : forall sn want_n h' want_h, 0 <= sn < 2^64 -> 0 <= want_n < 2^64 -> 0 <= h' < 2^64 -> 0 <= want_h < 2^64 ->
  0 <= obj_mism sn want_n h' want_h < 2^64.
Proof.
  intros sn want_n h' want_h H1 H2 H3 H4. unfold obj_mism.
  apply lor_lt_pow2; apply PropExec.Z_lxor_range; lia.
Qed.

(** the machine's close of S: "h ^= (truncated != 0); h *= prime" *)
Definition ser_h' (h t : Z) : Z := (Z.lxor h t * P_FNV_PRIME) mod 2^64.

(** "want_h = lo | (u64)hi << 32" (the inlined dsl_vop_u64: two dsl_u32) *)
Lemma obj_want_h_eq : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.land (Z.shiftl hi 32) 18446744073709551615) lo = lo + 4294967296 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_small by lia. rewrite (lor_pow2 32 lo hi) by lia. lia.
Qed.

Lemma tr_U6b : forall (Q : machine_state -> Prop) (SPF r h n t slot kind want_n wlo whi : Z) (k : pconst) (rep : Z) (rest : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) (z0 z1 : Z) (scr : list byte),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SPF + P_BANDB_OFF) (const_cellsB k rep) ->
  rw_cells psegs m (SPF + P_S_OFF) (ser_cells h n t rest) -> 0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= r < 2^64 ->
  rw_cells psegs m SPF [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); CB 32 scr] ->
  0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want_n < 2^32 -> 0 <= wlo < 2^32 -> 0 <= whi < 2^32 ->
  let want_h := wlo + 4294967296 * whi in let h' := ser_h' h t in let mism := obj_mism n want_n h' want_h in
  (* exit 1: r != 0: the unsupported FAIL line (ra target_run+0x26b8 -> +0x2884) *)
  (r <> 0 ->
     evt psegs Q (MS (oregsU SPF (Z_to_bv 64 P_OBJ_UNSUP_RET) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_OBJ_UNSUP) (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14 x15 x16 x17 (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) (Z_to_bv 64 whi)
                          x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: r = 0: the obj line (ra target_run+0x2a60) with the two stack words, s2 = the mismatch word, s4 = 8 *)
  (forall m', r = 0 ->
     rw_cells psegs m' (SPF + P_S_OFF) (ser_cells h' n t rest) ->
     rw_cells psegs m' SPF [C8 (Z_to_bv 64 (sfx_str (negb (t =? 0)))); C8 (Z_to_bv 64 (pf_str (mism =? 0))); CB 32 scr] ->
     munch [(SPF + P_S_OFF, SPF + P_S_OFF + 8); (SPF, SPF + 16)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (oregsU SPF (Z_to_bv 64 P_OBJ_END) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_OBJ)
                          (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 want_n) (Z_to_bv 64 want_h) (Z_to_bv 64 n) (Z_to_bv 64 h')
                          (Z_to_bv 64 mism) (Z_to_bv 64 want_n) (Z_to_bv 64 8) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 r) x11 x12 x13 x14
                       x15 x16 x17 (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) (Z_to_bv 64 whi) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 ArmStmtP.P_SER_RA_OBJ) fc None m (seg_rom psegs)).
Proof.
  intros until scr. intros SP0 SPB MI BB HS HR NR TR RR SCR SR KR WNR WLR WHR. cbv zeta. intros K1 K2.
  unfold P_TR_FRAME, P_BANDB_OFF, P_S_OFF, P_V_OFF in *. unf.
  unfold const_cellsB in BB. unfold ser_cells in HS.
  pose proof (munch_refl [(SPF + 264, SPF + 264 + 8); (SPF, SPF + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz a0 -> +0x29d4 *)
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br. (* auipc ; addi fmt ; addi a0 ; mv a2,s0 ; mv a3,s1 ; jal vnote *) zstep. zstep. zstep. zstep. zstep. zstep. apply (K1 RN). }
  br_t Br. clear Br. subst r.
  (* +0x29d4: lw t ; ld h ; snez ; xor ; ld prime ; mul ; sd h' *)
  zstep. rewrite (sx32_small t) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z.land P_FNV_PRIME 18446744073709551615) with P_FNV_PRIME in * by (unfold P_FNV_PRIME; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * P_FNV_PRIME) : word) with (Z_to_bv 64 (ser_h' h t) : word) in * by (unfold ser_h'; apply Z_to_bv_mod64).
  assert (HR' : 0 <= ser_h' h t < 2^64) by (unfold ser_h'; apply Z.mod_pos_bound; lia).
  set (h' := ser_h' h t) in *.
  (* beqz t -> +0x2a00 ("") | +0x29f4 (" trunc") ; then +0x2a08 *)
  zstep.
  assert (JOIN : forall (m1 : word -> option byte) (sfx : Z) (y10 : word), sfx = sfx_str (negb (t =? 0)) ->
    munch [(SPF + 264, SPF + 264 + 8); (SPF, SPF + 16)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
    rw_cells psegs m1 (SPF + 264) [C8 (Z_to_bv 64 h'); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t); CB 220 rest] ->
    rw_cells psegs m1 SPF [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); CB 32 scr] ->
    rw_cells psegs m1 (SPF + 152) (const_cellsB k rep) ->
    evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) y10 (Z_to_bv 64 (Z.lxor h t)) (Z_to_bv 64 sfx) x13 x14 x15 x16
                       (Z_to_bv 64 h') (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) (Z_to_bv 64 whi) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2a08))) fc None m1 (seg_rom psegs))).
  2:{ destruct (Z.eq_dec t 0) as [T0|T1].
      - br_t Br. clear Br. zstep. zstep.
        eapply (JOIN _ P_STR_EMPTY); [subst t; reflexivity| exact MU| exact WM| exact MI| exact HS| exact SCR| exact BB].
      - br_f Br. clear Br. zstep. zstep. zstep.
        eapply (JOIN _ P_STR_TRUNC); [unfold sfx_str; replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity
                                     | exact MU| exact WM| exact MI| exact HS| exact SCR| exact BB]. }
  clear MU WM MI HS SCR BB. intros m1 sfx y10 ESFX MU WM MI HS SCR BB. unfold const_cellsB in BB. unf.
  (* +0x2a08: ld a6,272 (n) ; slli s4,32 ; or a5,s4,s2 ; xor a0,a6,s3 ; xor a1,a7,a5 ; or s2,a0,a1 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (obj_want_h_eq wlo whi) by lia.
  set (want_h := wlo + 4294967296 * whi) in *.
  assert (WHR' : 0 <= want_h < 2^64) by (subst want_h; lia).
  change (Z.lor (Z.lxor n want_n) (Z.lxor h' want_h)) with (obj_mism n want_n h' want_h).
  pose proof (obj_mism_range n want_n h' want_h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as MMR.
  set (mism := obj_mism n want_n h' want_h) in *.
  (* bnez s2 -> +0x2a30 (a3 = "FAIL") | +0x2a24 (a3 = "pass" ; j) ; then +0x2a38 *)
  assert (JOIN2 : forall (z10 z20 : word),
    evt psegs Q (MS (oregsU SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) z10 (Z_to_bv 64 (Z.lxor h' want_h)) (Z_to_bv 64 sfx)
                       (Z_to_bv 64 (pf_str (mism =? 0))) x14 (Z_to_bv 64 want_h) (Z_to_bv 64 n) (Z_to_bv 64 h')
                       (Z_to_bv 64 mism) (Z_to_bv 64 want_n) z20 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2a38))) fc None m1 (seg_rom psegs))).
  2:{ zstep. destruct (Z.eq_dec mism 0) as [M0|M1].
      - br_f Br. clear Br. zstep. zstep. zstep. rewrite M0 in JOIN2 |- *. cbn [Z.eqb pf_str] in JOIN2. unf. apply JOIN2.
      - br_t Br. clear Br. zstep. zstep. replace (mism =? 0) with false in JOIN2 by (symmetry; apply Z.eqb_neq; exact M1).
        cbn [pf_str] in JOIN2. unf. apply JOIN2. }
  intros z10 z20. unf.
  (* +0x2a38: li s4,8 ; auipc a1 ; addi a0 ; addi a1 fmt ; sd a2,0(sp) ; sd a3,8(sp) ; mv a2,s0 ; mv a3,s1 ; mv a4,s3 ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst sfx. eapply (K2 _ eq_refl); [exact HS| exact SCR| exact MU| exact WM| exact MI].
Qed.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** small pure helpers (RULING    , 11-15 names) *)
(* ===================================================================== *)
(** 11-15 P_fr_vchk.v:644 *)
Lemma ZN_eqb : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

(** 11-15 P_fr_td.v:233 *)
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

(** 11-15 P_fr_td.v:236 *)
Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n Hi NTH. rewrite nthN_nth, Z_nat_N by lia. unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
Qed.

(** 11-15 P_vop_lib.v:31, :171-178: dsl_serialize of the zlib target evaluated *)
Lemma bindD_pure_eval : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.
Definition ser_refuses (p : option DslZlib.zobj) : bool :=
  match p with Some (DslZlib.ZO_def _ ds) => dslp_win13 ds | _ => false end.
Lemma z_serD_eval : forall zser_def zser_inf kind p n (d : DS) s, ser_refuses p = false ->
  @z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n d s = Monad.mret (ser_val zser_def zser_inf d p n, d) s.
Proof.
  intros zser_def zser_inf kind p n d s NR. unfold z_serD, ser_val.
  destruct p as [[bs|bs|z ds|z st]|]; try reflexivity; cbn [ser_refuses] in NR; try (rewrite NR; cbv iota);
    (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget; rewrite bindD_pure_eval; reflexivity).
Qed.

(** the dsl_vop_u64 closed form inside the frame (two dsl_u32: U_Vchk_lib.u64_fun) *)
Lemma u64_fun_in : forall fe payload pc, pc + 8 <= fe ->
  U_Vchk_lib.u64_fun fe payload pc = (u32_at payload pc + 4294967296 * u32_at payload (pc + 4), pc + 8).
Proof.
  intros fe payload pc H. unfold U_Vchk_lib.u64_fun. rewrite (u32_fun_in fe payload pc) by lia. cbv beta iota zeta.
  rewrite (u32_fun_in fe payload (pc + 4)) by lia. f_equal. lia.
Qed.

(** frame cells at/above sp outside the window survive a [presP] (11-15 P_fr_vobj.v:150) *)
Lemma rw_cells_presP {rc : runConstT} : forall F (Wn : Z -> Prop) m m' A cs,
  presP F Wn m m' -> rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs PR [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
Qed.

(** the two stored stack words as the line's stack-argument prefix (11-15 P_fr_vobj.v:163; r2 UBSan: 32 more bytes of scratch) *)
Lemma rw2_bytes_at : forall m A (w0 w1 : word) (rest : list byte),
  rw_cells psegs m A [C8 w0; C8 w1; CB 32 rest] -> bytes_at psegs m A (u64s [w0; w1]).
Proof.
  intros m A w0 w1 rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegs m A (u64s [w0; w1]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

(** the scratch band's first two words (the obj line's stack arguments) (11-15 P_fr_vobj.v:312; r2 UBSan scratch 48 bytes) *)
Lemma scr_recast2 : forall m A (scr : list byte), rw_cells psegs m A [CB 48 scr] ->
  exists (z0 z1 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); CB 32 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 48%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 2) (firstn 16 scr) :: [CB 32 (skipn 16 scr)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 2 (firstn 16 scr)) as LZ.
  destruct (zjunks 2 (firstn 16 scr)) as [|z0 [|z1 [|z2 l]]]; cbn in LZ; try lia.
  exists z0, z1, (skipn 16 scr). exact R.
Qed.
Lemma scr2_recast : forall m A (w0 w1 : word) (rest : list byte), rw_cells psegs m A [C8 w0; C8 w1; CB 32 rest] ->
  rw_cells psegs m A [CB 48 (le8 w0 ++ le8 w1 ++ rest)].
Proof.
  intros m A w0 w1 rest H.
  assert (L : length rest = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

(** a wider window keeps fewer client cells (11-15 P_fr_lib.v presP_mono) *)
Lemma presP_mono {rc : runConstT} : forall F (W1 W2 : Z -> Prop) m m', (forall a, W2 a -> W1 a) -> presP F W2 m m' -> presP F W1 m m'.
Proof.
  intros F W1 W2 m m' Hs H a Ha HC. apply H; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, Hs, X]| right; exact HC].
Qed.

(** model-side closed forms for the obj line (11-15 P_fr_vobj.v:291) *)
Lemma ser_close_facts {rc : runConstT} : forall (L : dsl_limits) (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  sr_n (ser_close L stream) = N.of_nat (length acc)
  /\ sr_h (ser_close L stream) = ser_h' (DslBytes.fnv64 acc) (if zlength stream <=? 4194304 then 0 else 1)
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream SM. cbv zeta. unfold ser_close. rewrite SM.
  rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
  - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_h', DslBytes.fnv_step, P_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
Qed.

(** the r2 UBSan image's obj format strings and %s words, each checked once on the image (vm_compute;     speed) *)
Lemma fs_short : fmt_static_r2 P_FMT_OBJ_SHORT FMT_expect_obj_short = true. Proof. vm_compute; reflexivity. Qed.
Lemma fs_range : fmt_static_r2 P_FMT_OBJ_RANGE FMT_expect_obj_range = true. Proof. vm_compute; reflexivity. Qed.
Lemma fs_dead : fmt_static_r2 P_FMT_OBJ_DEAD FMT_expect_obj_dead = true. Proof. vm_compute; reflexivity. Qed.
Lemma fs_kind : fmt_static_r2 P_FMT_OBJ_KIND FMT_expect_obj_kind = true. Proof. vm_compute; reflexivity. Qed.
Lemma fs_unsup : fmt_static_r2 P_FMT_OBJ_UNSUP FMT_expect_obj_unsupported = true. Proof. vm_compute; reflexivity. Qed.
Lemma fs_obj : fmt_static_r2 P_FMT_OBJ FMT_expect_obj = true. Proof. vm_compute; reflexivity. Qed.
Lemma fp_short : fp_calls (length FMT_expect_obj_short) FMT_expect_obj_short [] = []. Proof. vm_compute; reflexivity. Qed.
Lemma fp_range : forall a, fp_calls (length FMT_expect_obj_range) FMT_expect_obj_range [PA_u a] = []. Proof. intros; vm_compute; reflexivity. Qed.
Lemma fp_dead : forall a, fp_calls (length FMT_expect_obj_dead) FMT_expect_obj_dead [PA_u a] = []. Proof. intros; vm_compute; reflexivity. Qed.
Lemma fp_kind : forall a b c, fp_calls (length FMT_expect_obj_kind) FMT_expect_obj_kind [PA_u a; PA_u b; PA_i c] = [].
Proof. intros; vm_compute; reflexivity. Qed.
Lemma fp_unsup : forall a b, fp_calls (length FMT_expect_obj_unsupported) FMT_expect_obj_unsupported [PA_u a; PA_u b] = [].
Proof. intros; vm_compute; reflexivity. Qed.
Lemma fp_obj : forall a b c e f g (sx o : list Z),
  fp_calls (length FMT_expect_obj) FMT_expect_obj [PA_u a; PA_u b; PA_lu c; PA_lu e; PA_lu f; PA_lu g; PA_s sx; PA_s o] = [].
Proof. intros; vm_compute; reflexivity. Qed.
Lemma as_empty : arg_static_r2 (Z_to_bv 64 P_STR_EMPTY) (PA_s []). Proof. vm_compute; reflexivity. Qed.
Lemma as_trunc : arg_static_r2 (Z_to_bv 64 P_STR_TRUNC) (PA_s (DslBytes.s " trunc")). Proof. vm_compute; reflexivity. Qed.
Lemma as_pf : forall ok, str_static_r2 (bv_unsigned (Z_to_bv 64 (pf_str ok))) (pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** U_Vchk_lib2.close_mid with the obj arm's return points unfolded for the [ret_pc_even] side conditions *)
Local Ltac close_mid6 ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *;
  rewrite (ret_pc_even ra) by (cbv [P_OBJ_SHORT_RET P_OBJ_RESTORE P_OBJ_KIND_RET P_OBJ_UNSUP_RET P_OBJ_END]; cbn; lia);
  apply implMD_ret.

Section FrVobjU.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.
  Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation LRF := (lr_frame _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation LRV := (lr_vm _ _ _ _ _ _ _ AMP).
  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LRF LRV TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation SER := (ser_siteP_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP).

  (** 11-15 P_fr_td.v:90 *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  (** what slot i of V holds, and what the library representation says about it (11-15 P_fr_td.v:242) *)
  Lemma slot_facts : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_N by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 6: obj (11-15 P_fr_vobj.v:354) *)
  (* ------------------------------------------------------------------ *)
  (** the operand case the serialize path takes: 14 operand bytes, slot in range, kind nonzero and the slot's kind (     the
      proof is split on it so that each closing check stays small) *)
  Definition sercase (d : DS) : Prop :=
    14 <= d_fe d - d_pc d /\ znth (d_prog d) (d_pc d) < 16 /\ znth (d_prog d) (d_pc d + 1) <> 0
    /\ h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) = znth (d_prog d) (d_pc d + 1).
  Lemma sercase_dec : forall d : DS, sercase d \/ ~ sercase d.
  Proof.
    intros d. unfold sercase.
    destruct (Z_le_dec 14 (d_fe d - d_pc d)); [| right; tauto].
    destruct (Z_lt_dec (znth (d_prog d) (d_pc d)) 16); [| right; tauto].
    destruct (Z.eq_dec (znth (d_prog d) (d_pc d + 1)) 0); [right; tauto|].
    destruct (Z.eq_dec (h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) (znth (d_prog d) (d_pc d + 1))); [left; tauto| right; tauto].
  Qed.

  (** sub 6 outside [sercase]: the short / range / dead / kind lines (11-15 P_fr_vobj.v:354-501) *)
  Lemma V_obj_fail : forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 -> ~ sercase d ->
      implM psegs ((ok <- vop_checkD ps_so set_so_ps TGT 6 ;; if ok then ret tt else chk_fail) d) st (vpost librep hp F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31)
            FR (wz (P_V_ENTRY 6)) fc None m (seg_rom psegs)).
  Proof.
    intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB NSC.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre hp F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof SPR as ((scr & SCR) & (sc2 & SC2) & (sc3 & SC3) & BAND & (line & LINE) & (loc & LOC) & SAV).
    pose proof BAND as (BC & BA & BB).
    unfold lregsP. rewrite plregs_oregsU. unfold wz in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => chk_mid librep hp F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LRF LRV F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 6) with P_V_OBJ.
    set (payload := to_bytes (d_prog d)) in *.
    set (slot := zbyte_at payload (mv_pc c)). set (kind := zbyte_at payload (mv_pc c + 1)).
    set (want_n := u32_at payload (mv_pc c + 2)). set (wlo := u32_at payload (mv_pc c + 6)). set (whi := u32_at payload (mv_pc c + 10)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (KIND : znth (d_prog d) (d_pc d + 1) = kind) by (subst kind payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range payload (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range payload (mv_pc c + 1)) as KR. fold kind in KR.
    pose proof (u32_at_range payload (mv_pc c + 2)) as WNR. fold want_n in WNR.
    pose proof (u32_at_range payload (mv_pc c + 6)) as WLR. fold wlo in WLR.
    pose proof (u32_at_range payload (mv_pc c + 10)) as WHR. fold whi in WHR.
    (* the range / dead / kind / unsupported lines end at target_run+0x2884, then T_FAIL *)
    assert (TAIL : forall d3 st3 m3 (y1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 t3 t4 t5 t6 : word) FR3 fc3,
              frm0 fc3 -> MINV F d3 st3 m3 -> spriv F s sv m3 -> presP F (winF F) m m3 -> d_n_fail d3 + 2 < 2^63 ->
              evt psegs (fun ms2 => chk_mid librep hp F s sv m (false, d3) st3 ms2)
                (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 x21
                         (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
                         (Z_to_bv 64 16) (Z_to_bv 64 1) t3 t4 t5 t6)
                    FR3 (Z_to_bv 64 P_OBJ_RESTORE) fc3 None m3 (seg_rom psegs))).
    { intros d3 st3 m3 y1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 t3 t4 t5 t6 FR3 fc3 FRM3 MI3 SPR3 PR3 NF3.
      pose proof SPR3 as (_ & _ & _ & BAND3 & _). destruct BAND3 as (_ & _ & BB3).
      eapply (tr_U6r _ (ac_sp F) (ac_k F) (ps_rep s) m3 FR3 fc3 y1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)); [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| exact BB3|].
      apply evt_done. unfold chk_mid. cbn [fst snd].
      do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact PR3| exact NF3]. }
    eapply (tr_U6a _ (ac_sp F) (ac_lo F) (ac_k F) (ps_rep s) c payload line m FR fc);
      [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| exact V| exact MEMI| exact PB| exact PRE| exact PLO| exact ST
      | exact BB| exact LINE| | |];
      fold slot kind want_n wlo whi.
    - (* short *)
      intros LT. rewrite E5, E3 in LT.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { unfold oregsU. eapply (NOTE F K d st m s sv FMT_expect_obj_short _ [] P_FMT_OBJ_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | exact fs_short | exact I | apply line_expect_obj_short | exact fp_short
          | note_side line_expect_obj_short .. | exact OB | exact FRM ]. }
      close_mid6 P_OBJ_SHORT_RET ED3.
      eapply tr_F_stub6. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      unfold chk_mid. cbn [fst snd].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* the range / dead / kind FAIL lines *)
      intros m' fmt ra z13 z14 z15 z16 z17 z20 kd p n GE CASES V' PB' MU' WM' MI' ST'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) kind (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 2)) want_n (sd_pc d (d_pc d + 6)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 2))) by (first [exact (vw_prog _ WF)| rewrite d_pc_sd_pc; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_fun_in by lia. cbn [fst snd].
        replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia. subst want_n payload. rewrite E3. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 6)) (wlo + 4294967296 * whi) (sd_pc d (d_pc d + 14)) st).
      { rewrite dsl_u64_eval, (u64D_fun (sd_pc d (d_pc d + 6))) by (first [exact (vw_prog _ WF)| rewrite d_pc_sd_pc; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u64_fun_in by lia. cbn [fst snd].
        replace (d_pc d + 6 + 8) with (d_pc d + 14) by lia. replace (d_pc d + 6 + 4) with (d_pc d + 10) by lia. subst wlo whi payload. rewrite E3. reflexivity. }
      destruct (minv_advance librep hp LRF LRV F K d st m m' s sv c LA LBL errv (d_pc d + 14) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; repeat split; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      set (d4 := sd_pc d (d_pc d + 14)) in *.
      assert (OB2 : d_out_bytes d4 + 239 < 2^63) by (subst d4; dvcbn; lia).
      assert (EH : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length kind) as LN2.
      destruct CASES as [(SG & -> & ->) | [(SL & NTH & KD0 & -> & ->) | (SL & NTH & KDN & KDK & -> & -> & -> & ->)]].
      + (* slot out of range *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
        eapply implMD_bind.
        { unfold oregsU. eapply (NOTE F K d4 st m' s sv FMT_expect_obj_range _ [PA_u slot] P_FMT_OBJ_RANGE []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fs_range
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_range; lia
            | apply fp_range
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_mid6 P_OBJ_RESTORE ED3.
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
      + (* dead slot *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD, KD0. cbn [Z.eqb].
        eapply implMD_bind.
        { unfold oregsU. eapply (NOTE F K d4 st m' s sv FMT_expect_obj_dead _ [PA_u slot] P_FMT_OBJ_DEAD []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fs_dead
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_dead; lia
            | apply fp_dead
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_mid6 P_OBJ_RESTORE ED3.
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
      + (* kind mismatch *)
        change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
        replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KDN).
        unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
        replace (kd =? kind) with false by (symmetry; apply Z.eqb_neq; exact KDK). cbn [negb].
        pose proof (sdecZ_length kd) as LN3.
        eapply implMD_bind.
        { unfold oregsU. eapply (NOTE F K d4 st m' s sv FMT_expect_obj_kind _ [PA_u slot; PA_u kind; PA_i kd] P_FMT_OBJ_KIND []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | exact fs_kind
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
              split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]]
            | apply line_expect_obj_kind; lia
            | apply fp_kind
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_mid6 P_OBJ_KIND_RET ED3.
        eapply (tr_R_stub _ P_OBJ_KIND_RET); [cbn; auto|].
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR2| exact PR3]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC2].
    - (* the serialize path: excluded by ~ sercase *)
      intros m5 p n w14 w15 w16 w17 GE SL NTH KNZ V5 PB5 HS5 MU5 WM5 MI5 ST5. exfalso. apply NSC.
      destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & _).
      rewrite NTH in NTH'. injection NTH' as Ek Ep En. subst kd' p' n'.
      rewrite E5, E3 in GE. unfold sercase. rewrite SLOT, KIND.
      split; [lia|]. split; [lia|]. split; [exact KNZ|]. symmetry. exact EKD.
  Qed.

  (** sub 6 inside [sercase]: the dsl_serialize call, then the unsupported line or the obj line (11-15 P_fr_vobj.v:502-704) *)
  Lemma V_obj_ser : forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 -> sercase d ->
      implM psegs ((ok <- vop_checkD ps_so set_so_ps TGT 6 ;; if ok then ret tt else chk_fail) d) st (vpost librep hp F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31)
            FR (wz (P_V_ENTRY 6)) fc None m (seg_rom psegs)).
  Proof.
    intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB SCASE.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre hp F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof SPR as ((scr & SCR) & (sc2 & SC2) & (sc3 & SC3) & BAND & (line & LINE) & (loc & LOC) & SAV).
    pose proof BAND as (BC & BA & BB).
    unfold lregsP. rewrite plregs_oregsU. unfold wz in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => chk_mid librep hp F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LRF LRV F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 6) with P_V_OBJ.
    set (payload := to_bytes (d_prog d)) in *.
    set (slot := zbyte_at payload (mv_pc c)). set (kind := zbyte_at payload (mv_pc c + 1)).
    set (want_n := u32_at payload (mv_pc c + 2)). set (wlo := u32_at payload (mv_pc c + 6)). set (whi := u32_at payload (mv_pc c + 10)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (KIND : znth (d_prog d) (d_pc d + 1) = kind) by (subst kind payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range payload (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range payload (mv_pc c + 1)) as KR. fold kind in KR.
    pose proof (u32_at_range payload (mv_pc c + 2)) as WNR. fold want_n in WNR.
    pose proof (u32_at_range payload (mv_pc c + 6)) as WLR. fold wlo in WLR.
    pose proof (u32_at_range payload (mv_pc c + 10)) as WHR. fold whi in WHR.
    (* the range / dead / kind / unsupported lines end at target_run+0x2884, then T_FAIL *)
    assert (TAIL : forall d3 st3 m3 (y1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 t3 t4 t5 t6 : word) FR3 fc3,
              frm0 fc3 -> MINV F d3 st3 m3 -> spriv F s sv m3 -> presP F (winF F) m m3 -> d_n_fail d3 + 2 < 2^63 ->
              evt psegs (fun ms2 => chk_mid librep hp F s sv m (false, d3) st3 ms2)
                (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 x21
                         (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
                         (Z_to_bv 64 16) (Z_to_bv 64 1) t3 t4 t5 t6)
                    FR3 (Z_to_bv 64 P_OBJ_RESTORE) fc3 None m3 (seg_rom psegs))).
    { intros d3 st3 m3 y1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 t3 t4 t5 t6 FR3 fc3 FRM3 MI3 SPR3 PR3 NF3.
      pose proof SPR3 as (_ & _ & _ & BAND3 & _). destruct BAND3 as (_ & _ & BB3).
      eapply (tr_U6r _ (ac_sp F) (ac_k F) (ps_rep s) m3 FR3 fc3 y1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)); [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| exact BB3|].
      apply evt_done. unfold chk_mid. cbn [fst snd].
      do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact PR3| exact NF3]. }
    eapply (tr_U6a _ (ac_sp F) (ac_lo F) (ac_k F) (ps_rep s) c payload line m FR fc);
      [unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| unfold P_TR_FRAME in *; lia| exact V| exact MEMI| exact PB| exact PRE| exact PLO| exact ST
      | exact BB| exact LINE| | |];
      fold slot kind want_n wlo whi.
    - (* short: excluded by sercase *)
      intros LT. exfalso. destruct SCASE as (G14 & _). rewrite E5, E3 in LT. lia.
    - (* the range / dead / kind lines: excluded by sercase *)
      intros m' fmt ra z13 z14 z15 z16 z17 z20 kd p n GE CASES V' PB' MU' WM' MI' ST'. exfalso.
      destruct SCASE as (G14 & GSL & GKN & GHK). rewrite SLOT, KIND in *.
      destruct CASES as [(SG & _) | [(SL & NTH & KD0 & _) | (SL & NTH & KDN & KDK & _)]]; [lia| |];
        destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & _);
        rewrite NTH in NTH'; injection NTH' as Ek Ep En; subst kd' p' n'; lia.
    - (* the serialize path *)
      intros m5 p n w14 w15 w16 w17 GE SL NTH KNZ V5 PB5 HS5 MU5 WM5 MI5 ST5. rewrite E5, E3 in GE. rewrite ?E3.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) kind (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 2)) want_n (sd_pc d (d_pc d + 6)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 2))) by (first [exact (vw_prog _ WF)| rewrite d_pc_sd_pc; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_fun_in by lia. cbn [fst snd].
        replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia. subst want_n payload. rewrite E3. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 6)) (wlo + 4294967296 * whi) (sd_pc d (d_pc d + 14)) st).
      { rewrite dsl_u64_eval, (u64D_fun (sd_pc d (d_pc d + 6))) by (first [exact (vw_prog _ WF)| rewrite d_pc_sd_pc; lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u64_fun_in by lia. cbn [fst snd].
        replace (d_pc d + 6 + 8) with (d_pc d + 14) by lia. replace (d_pc d + 6 + 4) with (d_pc d + 10) by lia. subst wlo whi payload. rewrite E3. reflexivity. }
      set (d4 := sd_pc d (d_pc d + 14)) in *.
      assert (EH : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity).
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
      (* the slot's handle; kind matches *)
      destruct (slot_facts F d c m (pws c) LA LBL slot REL WF LR ltac:(lia)) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
      rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
      replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ).
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kind). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kind (2^32)) by lia.
      rewrite Z.eqb_refl. cbn [negb].
      (* dsl_serialize: silent, D-state unchanged *)
      set (e := nthN (Z.to_N slot) (d_h d) h_empty) in *.
      cbn [dtD_serialize zlib_targetDP zlib_targetD].
      eapply (implMD_bind_eval _ _ d4 (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) d4 st);
        [apply z_serD_eval; unfold ser_refuses; destruct (h_p e) as [[bs|bs|z ds|z ist]|] eqn:EPe; try reflexivity;
         exact (lr_ser_nowin13 _ _ _ _ _ _ _ AMP m d (pws c) LA LBL (Z.to_N slot) z ds LR EPe)|].
      (* MemInvPc of (d4, c4) at m5 *)
      rewrite E3 in V5. set (c4 := set_pc c (d_pc d + 14)) in *.
      assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4).
      { subst d4 c4. pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF4 : vm_wf d4) by (subst d4; destruct WF; constructor; dvcbn; try assumption; lia).
      assert (DI4 : dinv d4) by (subst d4; destruct DI as [W L A H0 HB HID]; constructor; [exact WF4| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DC4 : dconst K d4) by (subst d4; exact DC).
      assert (MUP : disjoint_from [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20)]
                      (ac_sp F) 48 /\
                    disjoint_from [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20)]
                      (ac_sp F + 48) 216 /\
                    disjoint_from [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20)]
                      (ac_sp F + 1152) 160).
      { unfold P_V_OFF, P_S_OFF. cbn. repeat split; lia. }
      destruct MUP as (MUP1 & MUP2 & MUP3).
      assert (BAND5 : PCONSTS m5 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)).
      { unfold PCONSTS. split; [| split].
        - eapply rw_cells_transport; [exact BC| exact MU5| exact WM5|]. eapply disjoint_from_sub; [exact MUP2| unfold P_BANDC_OFF; lia| unfold P_BANDC_OFF; cbn; lia].
        - eapply rw_cells_transport; [exact BA| exact MU5| exact WM5|]. eapply disjoint_from_sub; [exact MUP2| unfold P_BAND_OFF; lia| unfold P_BAND_OFF; cbn; lia].
        - eapply rw_cells_transport; [exact BB| exact MU5| exact WM5|]. rewrite const_cellsB_size.
          eapply disjoint_from_sub; [exact MUP2| unfold P_BANDB_OFF; lia| unfold P_BANDB_OFF; cbn; lia]. }
      assert (MIC5 : MemInvPc librep hp F d4 st m5 c4).
      { eapply (minvc_reframe librep hp LRF LRV F d d4 st m m5 _ c c4 LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU5| exact WM5| exact MI5| exact ST5| exact V5| exact REL4| exact WF4].
        all: try (subst d4 c4; dvcbn; reflexivity).
        all: try solve [exists (ps_af s), (ps_rep s); exact BAND5].
        all: try solve [unfold wbelow, P_LOCALS_OFF, P_V_OFF, P_S_OFF; repeat constructor; cbn; lia].
        all: reframe_sides. }
      (* the call: S = {basis, 0, 0} at SPF + 264, ra = P_SER_RA_OBJ *)
      pose proof (SER F K d4 st m5 c4 slot kind p n (skipn 20 line) P_SER_RA_OBJ x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) w14 w15 w16 w17
                    (Z_to_bv 64 wlo) (Z_to_bv 64 want_n) (Z_to_bv 64 whi) x21 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                    (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 16) (Z_to_bv 64 1) x28 x29 x30 x31 FR fc
                    SP DC4 DI4 MIC5 HS5 ltac:(lia) ltac:(subst c4; exact NTH) KNZ (or_intror eq_refl) FRM) as SITE.
      cbv zeta in SITE. rewrite EH in SITE. fold e in SITE.
      destruct SITE as (EKe & ENe & EV).
      (* presP / private cells carried to m5 *)
      assert (PR5 : presP F (winF F) m m5).
      { eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU5| exact WM5| unfold wbelow, P_V_OFF, P_S_OFF; repeat constructor; cbn; lia]. }
      assert (SCR5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU5| exact WM5| eapply disjoint_from_sub; [exact MUP1| lia| cbn; lia]]).
      assert (SC25 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SC2| exact MU5| exact WM5| eapply disjoint_from_sub; [exact MUP2| lia| cbn; lia]]).
      assert (SC35 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact SC3| exact MU5| exact WM5| eapply disjoint_from_sub; [exact MUP2| lia| cbn; lia]]).
      assert (LOC5 : rw_cells psegs m5 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) by (eapply rw_cells_transport; [exact LOC| exact MU5| exact WM5| eapply disjoint_from_sub; [exact MUP3| unfold P_LOCALS_OFF; lia| unfold P_LOCALS_OFF; cbn; lia]]).
      assert (SAV5 : rw_cells psegs m5 (ac_sp F + P_SAVES_OFF) (sv_cells sv)) by (eapply rw_cells_transport; [exact SAV| exact MU5| exact WM5| eapply disjoint_from_sub; [exact MUP3| unfold P_SAVES_OFF; lia| unfold sv_cells, saves_cells, P_SAVES_OFF; cbn; lia]]).
      apply implM_prefix. unfold wz in EV.
      eapply evt_cut; [unfold oregsU; exact EV|]. clear EV.
      intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & PRS6 & REST6 & CASE6).
      pose proof MI6 as MI6c. destruct MI6 as (c6 & LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BANDA6 & CH6 & SC6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
      assert (PRS6F : presP F (winF F) m5 m6) by (eapply presP_mono; [| exact PRS6]; unfold winVSP, winVP, winF, P_V_OFF, P_S_OFF, P_TR_FRAME; intros a Ha; lia).
      Local Ltac nowin := unfold sv_cells, saves_cells, const_cellsC, const_cells, const_cellsB, winVSP, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF,
                                 P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; intros ? ? ?; lia.
      assert (SCR6 : rw_cells psegs m6 (ac_sp F) [CB 48 scr]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SCR5| lia| cbn; lia| nowin]).
      assert (SC26 : rw_cells psegs m6 (ac_sp F + 64) [CB 32 sc2]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SC25| lia| cbn; lia| nowin]).
      assert (SC36 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SC35| lia| cbn; lia| nowin]).
      assert (LOC6 : rw_cells psegs m6 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact LOC5| unfold P_LOCALS_OFF; lia| unfold P_LOCALS_OFF; cbn; lia| nowin]).
      assert (SAV6 : rw_cells psegs m6 (ac_sp F + P_SAVES_OFF) (sv_cells sv)) by (eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact SAV5| unfold P_SAVES_OFF; lia| unfold sv_cells, saves_cells, P_SAVES_OFF; cbn; lia| nowin]).
      assert (BAND6 : PCONSTS m6 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)).
      { destruct BAND5 as (BC5 & BA5 & BB5). unfold PCONSTS. split; [| split].
        - eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact BC5| unfold P_BANDC_OFF; lia| unfold P_BANDC_OFF, const_cellsC; cbn; lia| nowin].
        - eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact BA5| unfold P_BAND_OFF; lia| unfold P_BAND_OFF, const_cells; cbn; lia| nowin].
        - eapply (rw_cells_presP F (winVSP F)); [exact PRS6| exact BB5| unfold P_BANDB_OFF; lia| rewrite const_cellsB_size; unfold P_BANDB_OFF; cbn; lia| nowin]. }
      pose proof BAND6 as (_ & _ & BB6).
      destruct (scr_recast2 m6 (ac_sp F) scr SCR6) as (z0 & z1 & scr' & SCR6').
      (* S after the call: the stream's close (Some) or untouched (None); r accordingly *)
      assert (HS6 : exists h6 n6 t6, rw_cells psegs m6 (ac_sp F + P_S_OFF) (ser_cells h6 n6 t6 (skipn 20 line)) /\ 0 <= h6 < 2^64 /\ 0 <= n6 < 2^64 /\ (t6 = 0 \/ t6 = 1) /\ 0 <= r < 2^64
                    /\ match ser_val zser_def zser_inf d4 (h_p e) (h_n e) with
                       | Some stream => r = 0 /\ h6 = DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream) /\ n6 = zlength (firstn (Z.to_nat 4194304) stream)
                                        /\ t6 = (if zlength stream <=? 4194304 then 0 else 1)
                       | None => r = 1 end).
      { destruct (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) as [stream|].
        - destruct CASE6 as [R0 PSN]. unfold PS_cellsN, wz in PSN. cbv zeta in PSN.
          exists (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)), (zlength (firstn (Z.to_nat 4194304) stream)), (if zlength stream <=? 4194304 then 0 else 1).
          pose proof (KitFacts.fnv_fold_range (firstn (Z.to_nat 4194304) stream) DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64.
          assert (LF : zlength (firstn (Z.to_nat 4194304) stream) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
          pose proof (zlength_nonneg' (firstn (Z.to_nat 4194304) stream)) as LF0.
          split.
          { unfold ser_cells. change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220 ?rs]) with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220 rs]).
            apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PSN|]. cbn [cells_size csize Nat.add].
            replace (ac_sp F + P_S_OFF + Z.of_nat 20) with (ac_sp F + P_S_OFF + 20) by lia. exact REST6. }
          split; [unfold DslBytes.fnv64 in *; exact FR64|]. split; [lia|]. split; [destruct (zlength stream <=? 4194304); lia|]. split; [lia|].
          split; [exact R0|]. split; [reflexivity|]. split; reflexivity.
        - destruct CASE6 as [R1 PS0']. exists P_FNV_BASIS, 0, 0.
          split.
          { unfold ser_cells, wz in *. change ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 220 (skipn 20 line)]) with ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ [CB 220 (skipn 20 line)]).
            apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PS0'|]. cbn [cells_size csize Nat.add].
            replace (ac_sp F + P_S_OFF + Z.of_nat 20) with (ac_sp F + P_S_OFF + 20) by lia. exact REST6. }
          unfold P_FNV_BASIS. split; [lia|]. split; [lia|]. split; [left; reflexivity|]. split; [lia| exact R1]. }
      destruct HS6 as (h6 & n6 & t6 & HS6 & H6R & N6R & T6R & RR & CASE).
      assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (subst d4; dvcbn; lia).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length kind) as LN2.
      unfold wz.
      eapply (tr_U6b _ (ac_sp F) r h6 n6 t6 slot kind want_n wlo whi (ac_k F) (ps_rep s) (skipn 20 line) m6 FR6 fc6);
        [lia| unfold P_TR_FRAME in *; lia| exact MEMI6| exact BB6| exact HS6| exact H6R| exact N6R| exact T6R| exact RR| exact SCR6'| lia| lia| lia| lia| lia| |].
      + (* dsl_serialize refused the kind: the unsupported FAIL line *)
        intros RNZ. destruct (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) as [stream|]; [destruct CASE as [R0 _]; exfalso; lia|].
        apply evt_done.
        assert (SPR6 : spriv F s sv m6).
        { split; [exists scr; exact SCR6|]. split; [exists sc2; exact SC26|]. split; [exists sc3; exact SC36|]. split; [exact BAND6|].
          split; [eexists; apply ser_recast_line; exact HS6|]. split; [exists loc; exact LOC6| exact SAV6]. }
        eapply implMD_bind.
        { unfold oregsU. eapply (NOTE F K d4 st m6 s sv FMT_expect_obj_unsupported _ [PA_u slot; PA_u kind] P_FMT_OBJ_UNSUP []);
            [ exact SP | exact MI6c | exact SPR6 | exact DC4
            | exact fs_unsup
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| exact I]]
            | apply line_expect_obj_unsupported; lia
            | apply fp_unsup
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB4 | exact FRM6 ]. }
        close_mid6 P_OBJ_UNSUP_RET ED3.
        eapply (tr_R_stub _ P_OBJ_UNSUP_RET); [cbn; auto|].
        eapply evt_mono; [eapply TAIL; [exact FRM3| exact MI3| exact SPR3| eapply presP_trans; [exact PR5| eapply presP_trans; [exact PRS6F| exact PR3]]| rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia]|].
        intros ms2 H2. split; [exact H2| rewrite ED3; apply dconst_vnote_d; exact DC4].
      + (* the stream closed: the obj line *)
        intros m7 R0 HS7 SCR7 MU7 WM7 MI7.
        destruct (ser_val zser_def zser_inf d4 (h_p e) (h_n e)) as [stream|]; [| exfalso; lia].
        destruct CASE as (_ & EH6 & EN6 & ET6).
        apply evt_done.
        destruct (ser_close_facts (dtD_limits TGT) stream eq_refl) as (SRN & SRH & SRT). rewrite SRN, SRH, SRT. rewrite <- ET6, <- EH6.
        set (acc := firstn (Z.to_nat 4194304) stream) in *. clearbody acc.
        set (h' := ser_h' h6 t6) in *.
        set (gN := N.of_nat (length acc)) in *.
        set (want_h := wlo + 4294967296 * whi) in *.
        assert (WHR' : 0 <= want_h < 2^64) by (subst want_h; lia).
        assert (EG : Z.of_N gN = n6) by (subst gN; rewrite nat_N_Z, EN6; unfold zlength; reflexivity).
        rewrite (ZN_eqb want_n gN) by lia. rewrite EG.
        assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_h'; apply Z.mod_pos_bound; lia).
        pose proof (obj_mism_range n6 want_n h' want_h ltac:(lia) ltac:(lia) HR7 ltac:(lia)) as MMR.
        rewrite <- (obj_mism_zero n6 want_n h' want_h) by lia.
        set (mism := obj_mism n6 want_n h' want_h) in *. set (ok := mism =? 0) in *.
        (* the trailer flag decides the suffix *)
        subst t6. destruct (zlength stream <=? 4194304) eqn:ZLE; cbn [negb Z.eqb sfx_str] in SCR7, h' |- *.
        all: lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ DslBytes.s " " ++ pass_fail ?o ++ ?r] =>
               pose (sfx := sx); change (hex16 hh ++ sx ++ DslBytes.s " " ++ pass_fail o ++ r) with (hex16 hh ++ sfx ++ DslBytes.s " " ++ pass_fail o ++ r) end.
        all: lazymatch type of SCR7 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?sw); _; _] => set (sfxw := sw) in SCR7 end.
        all: assert (LSFX : zlength sfx <= 16) by (subst sfx; cbv; discriminate).
        all: assert (ASFX : arg_static_r2 (Z_to_bv 64 sfxw) (PA_s sfx)) by (subst sfx sfxw; first [exact as_empty| exact as_trunc]).
        all: assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx) by (subst sfx; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
        all: clearbody sfx sfxw.
        all: assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| unfold P_S_OFF; cbn; repeat split; lia]).
        all: assert (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) c6) by (unfold VAT in V6 |- *; eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; unfold P_V_OFF, P_S_OFF; cbn; repeat split; lia]).
        all: assert (BAND7 : PCONSTS m7 (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)) by
               (destruct BAND6 as (BC6 & BA6 & BB6'); unfold PCONSTS; split; [| split];
                [eapply rw_cells_transport; [exact BC6| exact MU7| exact WM7| unfold P_BANDC_OFF, P_S_OFF; cbn; repeat split; lia]
                |eapply rw_cells_transport; [exact BA6| exact MU7| exact WM7| unfold P_BAND_OFF, P_S_OFF; cbn; repeat split; lia]
                |eapply rw_cells_transport; [exact BB6'| exact MU7| exact WM7| rewrite const_cellsB_size; unfold P_BANDB_OFF, P_S_OFF; cbn; repeat split; lia]]).
        all: assert (SC27 : rw_cells psegs m7 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SC26| exact MU7| exact WM7| unfold P_S_OFF; cbn; repeat split; lia]).
        all: assert (SC37 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact SC36| exact MU7| exact WM7| unfold P_S_OFF; cbn; repeat split; lia]).
        all: assert (LOC7 : rw_cells psegs m7 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) by (eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| unfold P_LOCALS_OFF, P_S_OFF; cbn; repeat split; lia]).
        all: assert (SAV7 : rw_cells psegs m7 (ac_sp F + P_SAVES_OFF) (sv_cells sv)) by (eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cells, saves_cells, P_SAVES_OFF, P_S_OFF; cbn; repeat split; lia]).
        all: assert (MINV7 : MINV F d4 st m7) by
         (eapply (minv_reframe librep hp LRF LRV F d4 d4 st m6 m7 _ c6 c6 LA6 LBL6 errv6);
            try first [exact V6| exact REL6| exact WF6| exact CH6| exact SC6| exact HP6| exact LR6| exact AEF6| exact SO6| exact PAY6| exact CFG6| exact IB16| exact IB26| exact IB36
                      | exact ERR6| exact UP6| exact UR6| exact AUX6| exact AOK| exact MU7| exact WM7| exact MI7| exact ST7| exact V7| reflexivity];
          try solve [exists (ps_af s), (ps_rep s); exact BAND7];
          try solve [unfold wbelow, P_LOCALS_OFF, P_V_OFF, P_S_OFF; repeat constructor; cbn; lia]; reframe_sides).
        all: assert (SPR7 : spriv F s sv m7) by
         (split; [eexists; apply scr2_recast; exact SCR7|]; split; [exists sc2; exact SC27|]; split; [exists sc3; exact SC37|]; split; [exact BAND7|];
          split; [eexists; apply ser_recast_line; exact HS7| split; [exists loc; exact LOC7| exact SAV7]]).
        all: pose proof (rw2_bytes_at m7 (ac_sp F) _ _ _ SCR7) as STW7.
        all: pose proof (udecZ_length want_n) as LN3; pose proof (hex16_length want_h) as LN4; pose proof (udecZ_length (Z.of_N gN)) as LN5; pose proof (hex16_length h') as LN6.
        all: assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
        all: eapply implMD_bind.
        (* the obj line's note, one sentence per trailer branch (   ) *)
        1: unfold oregsU; eapply (NOTE F K d4 st m7 s sv FMT_expect_obj _ [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx; PA_s (pass_fail ok)] P_FMT_OBJ
                       [Z_to_bv 64 sfxw; Z_to_bv 64 (pf_str ok)]);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC4
            | exact fs_obj
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
              split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [lia| split; [lia| split; [exact ASFX| split; [apply as_pf| exact I]]]]]]]]
            | unfold pass_fail; apply line_expect_obj; lia
            | apply fp_obj
            | unfold zlength, udecN; rewrite !length_app, LN4, LN6, LPF; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold pass_fail, udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact STW7 | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB4 | exact FRM6
            | .. ].
        2: unfold oregsU; eapply (NOTE F K d4 st m7 s sv FMT_expect_obj _ [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx; PA_s (pass_fail ok)] P_FMT_OBJ
                       [Z_to_bv 64 sfxw; Z_to_bv 64 (pf_str ok)]);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC4
            | exact fs_obj
            | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
              split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [lia| split; [lia| split; [exact ASFX| split; [apply as_pf| exact I]]]]]]]]
            | unfold pass_fail; apply line_expect_obj; lia
            | apply fp_obj
            | unfold zlength, udecN; rewrite !length_app, LN4, LN6, LPF; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold pass_fail, udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | exact STW7 | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB4 | exact FRM6
            | .. ].
        all: close_mid6 P_OBJ_END ED3.
        all: pose proof SPR3 as (_ & _ & _ & BAND8 & _); destruct BAND8 as (_ & _ & BB8).
        all: eapply (tr_U6e _ (ac_sp F) mism (ac_k F) (ps_rep s)); [lia| unfold P_TR_FRAME in *; lia| exact BB8| exact MMR|].
        all: fold ok; apply evt_done.
        all: split; [| rewrite ED3; apply dconst_vnote_d; exact DC4].
        all: unfold chk_mid; cbn [fst snd].
        all: do 23 eexists; split; [reflexivity|]; split; [exact FRM3|]; split; [exact MI3|]; split; [exact SPR3|].
        all: split; [eapply presP_trans; [exact PR5| eapply presP_trans; [exact PRS6F| eapply presP_trans; [| exact PR3]]]|].
        2,4: rewrite ED3, vnote_d_n_fail; subst d4; dvcbn; lia.
        all: eapply (presP_of_munch F st (LA6 ++ LBL6)); [exact HP6| lia| exact MU7| exact WM7| unfold wbelow, P_S_OFF; repeat constructor; cbn; lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** THE SEGMENT: V_check_stmt 6 (11-15 P_fr_vobj.v:354 V_obj_proof) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_obj_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    destruct (sercase_dec d) as [SCASE|NSC].
    - exact (V_obj_ser F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
               SP MI SPR SINV DC DI AR FRM PC1 SUB SCASE).
    - exact (V_obj_fail F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
               SP MI SPR SINV DC DI AR FRM PC1 SUB NSC).
  Qed.
End FrVobjU.
