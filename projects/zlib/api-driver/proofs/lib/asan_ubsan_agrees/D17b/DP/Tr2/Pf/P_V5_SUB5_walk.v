(*                          (api r2          PLAIN, pin            , lps         ): the r2 machine walk of segment P_V5_SUB5
   (the VM check arm "expect obj", sub 6, entry target_run+0x1f10).                 11-15                      (tr_V6a, tr_V6b,
   tr_V6r, tr_V6e, tr_R_stub and the S recasts), the same steps. r2 changes (read off the r2 code, symbol+offset only):
   - V at SPF+520 (11-15: +536), &V.h[0] = SPF+712, the line buffer / S struct at SPF+280 (11-15: hn at +288, S at +296), the
     FNV prime at SPF+272, the r2 loop register file (Tr2/PSpFrame.plregs: s4 = SPF+712, s5 = 1, s6 = cfg, s7 = SPF+1096,
     s8 = statics, s9 = basis, s10 = cfg_len, s11 = 255);
   - the arm parks slot in s0, kind in s1, want_h in s2, b0 in s3, b1 << 8 in s4, b2 in s5, b3 << 8 in s6 (11-15: s0 slot,
     s1 want_h, s2 b0, s3 b1 << 8, s4 kind, s5 b2, s6 b3 << 8) and re-installs s4 := SPF+712, s5 := 1, s6 := [SPF+208]
     (band word 16 = pk_cfg) at target_run+0x3408 (the FAIL lines) and target_run+0x3bc8 (before the obj line);
   - the close does not store h' back into S (11-15 did); the obj line's stack words at SPF+0 / SPF+8 (scratch band of 80);
   - labels: short line target_run+0x1f1c (ra +0x1f50, a [j T_fail] stub: Tr2/Pf/P_tr_V.tr_F_stub); the operand reads
     +0x28bc..+0x3084; jal dsl_vop_u64 +0x308c (ra +0x3090); range +0x309c, dead +0x33f4 (ra +0x3408), kind +0x39a8 (ra +0x39c0,
     [j +0x3408]); jal dsl_serialize +0x30e4 (ra +0x30e8); unsupported +0x30ec (ra +0x3104, [j +0x3408]); close +0x3b60;
     the obj line +0x3bc8..+0x3bf4 (ra +0x3bf8); [bnez s3, T_fail] +0x3bf8, [j join] +0x3bfc.
   - format strings by their r2 AddrP names (content checked against AddrP's comments and computed from the auipc pairs).
   The callee dsl_vop_u64:       's built D17b/DP/Tr2/Sp/P_u16_u64.P_dsl_u64_spec (RULING    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.   (* the r2 VM labels *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* P_SER_RA_OBJ, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64.   (*       's r2 dsl_vop_u64 contract P_dsl_u64_spec, obyte, u16_fun, u64_fun, opnd_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.   (* LAST: the shared check-arm helpers (             ): pf_str, P_STR_PASS, P_STR_FAIL, u32_at, ... *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** r2 rodata strings the arm passes (AddrP names) *)
Definition P_FMT_OBJ_SHORT : Z := AddrP.a_target_run_41.   (** "expect obj short FAIL\n" *)
Definition P_FMT_OBJ_RANGE : Z := AddrP.a_target_run_74.   (** "expect obj slot=%u range FAIL\n" *)
Definition P_FMT_OBJ_DEAD : Z := AddrP.a_target_run_82.    (** "expect obj slot=%u dead FAIL\n" *)
Definition P_FMT_OBJ_KIND : Z := AddrP.a_target_run_88.    (** "expect obj slot=%u want kind=%u got kind=%d FAIL\n" *)
Definition P_FMT_OBJ_UNSUP : Z := AddrP.a_target_run_75.   (** "expect obj slot=%u kind=%u unsupported FAIL\n" *)
Definition P_FMT_OBJ : Z := AddrP.a_target_run_91.         (** "expect obj slot=%u kind=%u want=%lu/%016llx got=%lu/%016llx%s %s\n" *)
Definition P_STR_EMPTY : Z := AddrP.a_target_run_7.        (** "" *)
Definition P_STR_TRUNC : Z := AddrP.a_target_run_6.        (** " trunc" *)
Definition sfx_str (trunc : bool) : Z := if trunc then P_STR_TRUNC else P_STR_EMPTY.
(* "pass" / "FAIL": P_Vchk_lib.P_STR_PASS (a_target_run_72) / P_STR_FAIL (a_target_run_60), pf_str *)
(** r2 labels of the arm *)
Notation P_SER_RA_OBJ := ArmStmtP.P_SER_RA_OBJ (only parsing).   (** ra of [jal dsl_serialize] at target_run+0x30e4 *)
Definition P_OBJ_SHORT_RA : Z := (addr! (AddrP.f_target_run + 0x1f50)).   (** ra of the short line (a [j T_fail] stub) *)
Definition P_OBJ_U64_RA : Z := (addr! (AddrP.f_target_run + 0x3090)).     (** ra of [jal dsl_vop_u64] *)
Definition P_OBJ_RESTORE : Z := (addr! (AddrP.f_target_run + 0x3408)).    (** s6 := [SPF+208]; s5 := 1; s4 := SPF+712; then T_fail *)
Definition P_OBJ_KIND_RA : Z := (addr! (AddrP.f_target_run + 0x39c0)).    (** ra of the kind line (a [j +0x3408] stub) *)
Definition P_OBJ_UNSUP_RA : Z := (addr! (AddrP.f_target_run + 0x3104)).   (** ra of the unsupported line (a [j +0x3408] stub) *)
Definition P_OBJ_END : Z := (addr! (AddrP.f_target_run + 0x3bf8)).        (** ra of the obj line *)

(** target_run's register file with s4 s5 s6 (x20 x21 x22) free: the obj arm parks operand bytes there and re-establishes them
    before leaving (11-15 P_tr_Vo.v:30, over the r2 file) *)
Definition oregs (SPF cfgl : Z) (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 cfgl) x27 x28 x29 x30 x31.
Lemma plregs_oregs : forall SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31,
  plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31
  = oregs SPF cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
          (Z_to_bv 64 (SPF + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) x27 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Local Ltac unf := unfold plregs, oregs, P_FNV_PRIME, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_DSL_U64, P_DSL_SERIALIZE, P_V_OBJ, P_T_FAIL,
                         P_FMT_OBJ_SHORT, P_FMT_OBJ_RANGE, P_FMT_OBJ_DEAD, P_FMT_OBJ_KIND, P_FMT_OBJ_UNSUP, P_FMT_OBJ, P_STR_EMPTY, P_STR_TRUNC,
                         P_STR_PASS, P_STR_FAIL, P_OBJ_SHORT_RA, P_OBJ_U64_RA, P_OBJ_RESTORE, P_OBJ_KIND_RA, P_OBJ_UNSUP_RA, P_OBJ_END,
                         P_VH_OFF, P_VH_END in *.

(** ** small pure facts (11-15 P_tr_Vc.v:192, 212-220; P_u16_u64.v:72; P_tr_Vo.v:112-129; RULING    ) *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Definition u64_at (payload : list byte) (pc : Z) : Z := u32_at payload pc + 4294967296 * u32_at payload (pc + 4).
Lemma u64_at_range : forall payload pc, 0 <= u64_at payload pc < 2^64.
Proof. intros payload pc. unfold u64_at. pose proof (u32_at_range payload pc). pose proof (u32_at_range payload (pc + 4)). lia. Qed.
Lemma u16_fun_in : forall fe payload pc, 0 <= pc -> pc + 2 <= fe -> u16_fun fe payload pc = (zbyte_at payload pc + 256 * zbyte_at payload (pc + 1), pc + 2).
Proof.
  intros fe payload pc H0 H. unfold u16_fun, obyte.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd]. f_equal. lia.
Qed.
Lemma u64_fun_in : forall fe payload pc, 0 <= pc -> pc + 8 <= fe -> u64_fun fe payload pc = (u64_at payload pc, pc + 8).
Proof.
  intros fe payload pc H0 H. unfold u64_fun. rewrite !u16_fun_in by lia. cbn [fst snd].
  rewrite ?u16_fun_in by lia. cbn [fst snd]. rewrite ?u16_fun_in by lia. cbn [fst snd]. rewrite ?u16_fun_in by lia. cbn [fst snd].
  unfold u64_at, u32_at. f_equal; [| lia].
  replace (pc + 2 + 1) with (pc + 3) by lia. replace (pc + 2 + 2) with (pc + 4) by lia. replace (pc + 2 + 2 + 1) with (pc + 5) by lia.
  replace (pc + 4 + 1) with (pc + 5) by lia. replace (pc + 4 + 2) with (pc + 6) by lia. replace (pc + 4 + 3) with (pc + 7) by lia.
  replace (pc + 2 + 2 + 2) with (pc + 6) by lia. replace (pc + 6 + 1) with (pc + 7) by lia. lia.
Qed.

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
    rewrite ?app_assoc_reverse, <- ?app_assoc. first [apply E| symmetry; apply E].
Qed.

Lemma ser_recast_line : forall m A h n t rest, rw_cells psegs m A (ser_cells h n t rest) ->
  rw_cells psegs m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, ?app_assoc_reverse, <- ?app_assoc. reflexivity.
Qed.

(** ** V_obj part a, target_run+0x1f10 -> the dsl_serialize call (or one of the four early FAIL lines) (11-15 P_tr_Vo.v:132) *)
Lemma tr_V6a : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo : Z) (v : vmc) (payload : list byte) (line : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= lo -> lo + 64 <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> opnd_pre (SPF + 520) v payload -> mv_prog v + mv_prog_len v <= lo -> stk psegs m lo SPF ->
  rw_cells psegs m (SPF + 280) [CB 240 line] ->
  let slot := zbyte_at payload (mv_pc v) in let kind := zbyte_at payload (mv_pc v + 1) in
  let want_h := u64_at payload (mv_pc v + 6) in
  let b0 := zbyte_at payload (mv_pc v + 2) in let b1 := zbyte_at payload (mv_pc v + 3) in let b2 := zbyte_at payload (mv_pc v + 4) in let b3 := zbyte_at payload (mv_pc v + 5) in
  (* exit 1: fewer than 14 operand bytes: the short FAIL line (ra +0x1f50); a5 = 13 *)
  (mv_frame_end v - mv_pc v < 14 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_OBJ_SHORT_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_OBJ_SHORT) (Z_to_bv 64 (mv_frame_end v - mv_pc v))
                          (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 13) x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exits 2-4: the range / dead / kind FAIL lines, after all fourteen operand bytes were consumed; ra = +0x3408 (2, 3) / +0x39c0 (4) *)
  (forall (m' : word -> option byte) (fmt ra : Z) (y13 y14 : word) (kd p n : Z), 14 <= mv_frame_end v - mv_pc v ->
     (16 <= slot /\ fmt = P_FMT_OBJ_RANGE /\ ra = P_OBJ_RESTORE
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd = 0 /\ fmt = P_FMT_OBJ_DEAD /\ ra = P_OBJ_RESTORE
      \/ slot < 16 /\ nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) /\ kd <> 0 /\ kd <> kind /\ fmt = P_FMT_OBJ_KIND /\ ra = P_OBJ_KIND_RA
         /\ y13 = Z_to_bv 64 kind /\ y14 = Z_to_bv 64 kd) ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 14)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (oregs SPF cfgl (Z_to_bv 64 ra) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 fmt) (Z_to_bv 64 slot) y13 y14
                         (Z_to_bv 64 13) x16 x17 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 5: at dsl_serialize with S initialised: a0 = kind (= h[slot].kind), a1 = p, a2 = n, a3 = &S *)
  (forall (m' : word -> option byte) (p n : Z), 14 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
     VAT psegs m' (SPF + 520) (set_pc v (mv_pc v + 14)) -> u8ro psegs m' (mv_prog v) payload ->
     rw_cells psegs m' (SPF + 280) (ser_cells P_FNV_BASIS 0 0 (skipn 20 line)) ->
     munch [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF); (SPF + 280, SPF + 300)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (oregs SPF cfgl (Z_to_bv 64 P_SER_RA_OBJ) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) (Z_to_bv 64 (SPF + 280)) (Z_to_bv 64 kind)
                         (Z_to_bv 64 13) x16 x17 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 255) x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                       x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_OBJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO0 LO SPB V WF MI PB PRE PLO ST HL. cbv zeta. intros K1 K2 K5. unf.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HLEN. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HLEN.
  pose proof PRE as (_ & _ & _ & PL & LE & FE & _).
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sub avail ; li a5,13 ; bltu 13,avail *)
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 14) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; add a1 ; j +0x1f48 ; add a0 ; jal vnote *) zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
  (* slot -> s0: bgeu pc,fe (no) ; add ; add a4 = pc+1 ; sd ; lbu s0 ; mv a3 ; bltu pc+1,fe (yes) *)
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (c0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) c0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
  (* kind -> s1: add ; add pc+2 ; sd ; lbu s1 ; bgeu pc+2,fe (no) *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (c1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) c1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V |- * by lia. zstep. br_f Br. clear Br.
  (* b0 -> s3 *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (c2 & NB2 & ZB2).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) c2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR2.
  zstep. cbn beta. rewrite <- ZB2. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V |- * by lia. zstep. br_f Br. clear Br.
  (* b1 -> s4 << 8 *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (c3 & NB3 & ZB3).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) c3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR3.
  zstep. cbn beta. rewrite <- ZB3. replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia. zstep. zstep. br_f Br. clear Br.
  (* b2 -> s5 *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (c4 & NB4 & ZB4).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 4) c4 (wa (mv_prog v + (mv_pc v + 4))) PB NB4 ltac:(lia) eq_refl) as RD4.
  pose proof (zbyte_at_range payload (mv_pc v + 4)) as BR4.
  zstep. cbn beta. rewrite <- ZB4. replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in V |- * by lia. zstep. br_f Br. clear Br.
  (* b3 -> s6 << 8: add a1 = pc+6 ; sd ; add ; lbu ; sll *)
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 5) ltac:(lia) ltac:(lia)) as (c5 & NB5 & ZB5).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 5) c5 (wa (mv_prog v + (mv_pc v + 5))) PB NB5 ltac:(lia) eq_refl) as RD5.
  pose proof (zbyte_at_range payload (mv_pc v + 5)) as BR5.
  zstep. cbn beta. rewrite <- ZB5. replace (mv_pc v + 5 + 1) with (mv_pc v + 6) in V |- * by lia. zstep.
  rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite ?(Z.mul_comm (zbyte_at payload (mv_pc v + 3)) 256), ?(Z.mul_comm (zbyte_at payload (mv_pc v + 5)) 256).
  (* a0 = &V ; jal dsl_vop_u64 *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 520) (set_pc v (mv_pc v + 6))) by (unfold set_pc; vat_close; exact V) end. clear V.
  eapply evt_cut; [eapply (P_dsl_u64_spec SPF (SPF + 520) (set_pc v (mv_pc v + 6)) payload lo);
    [exact V1| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]| exact ST| lia| lia| cbn; lia]|].
  cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m' & -> & MU' & WM' & MI' & V' & PB' & ST').
  rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3090))) by (cbn; lia). cbn [mv_frame_end mv_pc set_pc].
  change (VAT psegs m' (SPF + 520) (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v + 6))))) in V'.
  rewrite (u64_fun_in (mv_frame_end v) payload (mv_pc v + 6)) in V' |- * by lia. cbn [fst snd] in V' |- *.
  replace (mv_pc v + 6 + 8) with (mv_pc v + 14) in V' by lia.
  pose proof (u64_at_range payload (mv_pc v + 6)) as WHR.
  assert (MU2 : munch [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF)] m m') by (eapply munch_trans; [exact MU| exact MU']).
  assert (WM2 : wmono psegs m m') by (eapply wmono_trans; [exact WM| exact WM']).
  assert (HL2 : rw_cells psegs m' (SPF + 280) [CB 240 line]) by (eapply rw_cells_transport; [exact HL| exact MU'| exact WM'| cbn; lia]).
  clear MU WM MI HL MU'. rename MI' into MI. rename WM' into WMx.
  (* mv s2,a0 ; li 16 ; bltu slot,16 *)
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br. (* auipc ; add fmt ; j +0x33fc ; add a0 ; mv a2 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m' _ _ y13 y14 0 0 0); [lia| left; unf; repeat split; lia| exact V'| exact PB'| exact MU2| exact WM2| exact MI| exact ST']. }
  br_t Br. clear Br.
  (* sll 3 ; sll 5 ; sub ; add a1 = SPF+712 ; add a0 = &h[slot] ; lw kd *)
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V' as V2.
  apply (proj1 (VAT_hsplit psegs _ (SPF + 520) (set_pc v (mv_pc v + 14)) HLEN)) in V2. destruct V2 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegs _ (SPF + 520 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SPF + 712 + ?e)] =>
    replace (SPF + 712 + e) with (SPF + 712 + 24 * zbyte_at payload (mv_pc v))
      by (rewrite ?land_ones64, ?Z.shiftl_mul_pow2, ?Z.mod_small by lia; change (2^5) with 32; change (2^3) with 8; rewrite ?Z.mod_small by lia; lia) end.
  replace (SPF + 520 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 712 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  remember (SPF + 712 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia.
  (* beqz kd -> dead *)
  zstep.
  destruct (Z.eq_dec kd 0) as [KD0|KDN].
  { br_t Br. clear Br. subst kd. (* +0x33f4: auipc ; add fmt ; add a0 ; mv a2 ; jal *) zstep. zstep. zstep. zstep. zstep.
    eapply (K2 m' _ _ y13 (Z_to_bv 64 0) 0 p n); [lia| right; left; unf; repeat split; first [lia| exact NTH]| exact V'| exact PB'| exact MU2| exact WM2| exact MI| exact ST']. }
  br_f Br. clear Br.
  (* bne kd,kind -> kind line *)
  zstep.
  destruct (Z.eq_dec kd (zbyte_at payload (mv_pc v + 1))) as [KE|KNE].
  2:{ br_t Br. clear Br. (* +0x39a8: auipc ; add ; add a0 ; mv a2 ; mv a3 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m' _ _ _ _ kd p n); [lia| right; right; unf; repeat split; first [lia| exact NTH| reflexivity]| exact V'| exact PB'| exact MU2| exact WM2| exact MI| exact ST']. }
  br_f Br. clear Br. subst kd.
  (* ld p ; ld n ; S init: sd basis,280 ; sd 0,288 ; sw 0,296 ; add a3 ; mv a0,s1 ; jal serialize *)
  pose proof (conj PB' I) as PBsave. pose proof (munch_refl [(SPF + 280, SPF + 300)] m') as MUs. pose proof (wmono_refl psegs m') as WMs.
  assert (MU3 : munch [(SPF + 520 + 16, SPF + 520 + 24); (SPF - 32, SPF); (SPF + 280, SPF + 300)] m m').
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn. intros x Hx. tauto. }
  clear MU2.
  zstep. zstep.
  apply line_recast_ser in HL2. unfold ser_cells in HL2.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct PBsave as [PB'' _].
  eapply (K5 _ p n); [lia| lia| first [exact NTH| reflexivity]| lia| | | | exact MU3| first [exact WM2| eapply wmono_trans; [exact WM2| exact WMs]]| exact MI| exact ST'].
  - unfold VAT in V' |- *. eapply rw_cells_transport; [exact V'| exact MUs| exact WMs| rewrite vcells_size; cbn; lia].
  - eapply (u8ro_transport psegs _ m'); [exact PB''| exact MUs| cbn; lia].
  - unfold ser_cells. exact HL2.
Qed.

(** ** target_run+0x3408: s6 := [SPF+208] (band word 16 = pk_cfg), s5 := 1, s4 := SPF+712, then T_fail (+0x3414) (11-15 P_tr_Vo.v:285) *)
Lemma tr_V6r : forall (Q : machine_state -> Prop) (SPF cfgl : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> PCONSTS m SPF k af rp ->
  evt psegs Q (MS (plregs SPF (pk_cfg k) cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (oregs SPF cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_OBJ_RESTORE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PC K. unf. unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb].
  zstep. zstep. zstep. exact K.
Qed.

(** the [j +0x3408] stubs after the kind / unsupported lines (11-15 P_tr_Vo.v:296) *)
Lemma tr_R_stub : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [P_OBJ_KIND_RA; P_OBJ_UNSUP_RA] ->
  evt psegs Q (MS R F (Z_to_bv 64 P_OBJ_RESTORE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

(** ** target_run+0x3bf8 after the obj line: "if (!ok) goto T_fail; goto join" on the mismatch word s3 (11-15 P_tr_Vo.v:306) *)
Lemma tr_V6e : forall (Q : machine_state -> Prop) (SPF cfg cfgl mism : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
  0 <= mism < 2^64 ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 mism) x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if mism =? 0 then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 mism) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_OBJ_END) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MR K. unf.
  zstep. destruct (Z.eqb_spec mism 0) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** the close + compare + line of V_obj, from dsl_serialize's return (11-15 P_tr_Vo.v:321-352) *)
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

Lemma obj_want_n_eq : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (256 * b1) b0) (Z.land (Z.shiftl (Z.lor (256 * b3) b2) 16) 18446744073709551615) = b0 + 256 * b1 + 65536 * (b2 + 256 * b3).
Proof.
  intros b0 b1 b2 b3 B0 B1 B2 B3.
  rewrite (Z.mul_comm 256 b1), (Z.mul_comm 256 b3). change 256 with (2^8).
  rewrite !(lor_pow2 8) by lia.
  rewrite land_ones64, Z.shiftl_mul_pow2, Z.mod_small by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2 16) by lia. lia.
Qed.

(** ** V_obj part b, from the dsl_serialize return (target_run+0x30e8) (11-15 P_tr_Vo.v:354) *)
Lemma tr_V6b : forall (Q : machine_state -> Prop) (SPF cfgl r h n t slot kind want_h b0 b1 b2 b3 : Z) (k : pconst) (af rp : Z) (rest : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) (z0 z1 : Z) (scr : list byte),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> mem_inv psegs m -> PCONSTS m SPF k af rp ->
  rw_cells psegs m (SPF + 280) (ser_cells h n t rest) -> 0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= r < 2^64 ->
  rw_cells psegs m SPF [C8 (Z_to_bv 64 z0); C8 (Z_to_bv 64 z1); CB 64 scr] ->
  0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want_h < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  let want_n := b0 + 256 * b1 + 65536 * (b2 + 256 * b3) in let h' := ser_h' h t in let mism := obj_mism n want_n h' want_h in
  (* exit 1: r != 0: the unsupported FAIL line (ra +0x3104 -> +0x3408) *)
  (r <> 0 ->
     evt psegs Q (MS (oregs SPF cfgl (Z_to_bv 64 P_OBJ_UNSUP_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_OBJ_UNSUP) (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14
                         x15 x16 x17 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: r = 0: the loop registers back, the obj line (ra +0x3bf8) with the two stack words, s3 = the mismatch word *)
  (forall m', r = 0 ->
     rw_cells psegs m' SPF [C8 (Z_to_bv 64 (sfx_str (negb (t =? 0)))); C8 (Z_to_bv 64 (pf_str (mism =? 0))); CB 64 scr] ->
     munch [(SPF, SPF + 16)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF (pk_cfg k) cfgl (Z_to_bv 64 P_OBJ_END) x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_OBJ) (Z_to_bv 64 slot) (Z_to_bv 64 kind)
                         (Z_to_bv 64 want_n) (Z_to_bv 64 want_h) (Z_to_bv 64 n) (Z_to_bv 64 h') (Z_to_bv 64 want_h) (Z_to_bv 64 mism) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (oregs SPF cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 r) x11 x12 x13 x14
                       x15 x16 x17 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_SER_RA_OBJ) fc None m (seg_rom psegs)).
Proof.
  intros until scr. intros SP0 SPB MI PC HS HR NR TR RR SCR SR KR WR B0 B1 B2 B3. cbv zeta. intros K1 K2. unf. unfold P_SER_RA_OBJ.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME in PC. destruct PC as [PCa PCb]. unfold ser_cells in HS.
  pose proof (munch_refl [(SPF, SPF + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz r *)
  zstep.
  destruct (Z.eq_dec r 0) as [R0|RN].
  2:{ br_f Br. clear Br. (* auipc ; add fmt ; add a0 ; mv a2 ; mv a3 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep. apply (K1 RN). }
  br_t Br. clear Br. subst r.
  (* +0x3b60: lw t ; beqz t *)
  zstep. rewrite (sx32_small t) by lia. zstep.
  assert (JOIN : forall (sfx : Z) (y11 y13 : word), sfx = sfx_str (negb (t =? 0)) ->
    evt psegs Q (MS (oregs SPF cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 t) y11 (Z_to_bv 64 sfx) y13 x14
                       x15 x16 x17 (Z_to_bv 64 want_h) (Z_to_bv 64 b0) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3b7c))) fc None m (seg_rom psegs))).
  2:{ destruct (Z.eq_dec t 0) as [T0|T1].
      - br_t Br. clear Br. zstep. zstep. eapply (JOIN P_STR_EMPTY); subst t; reflexivity.
      - br_f Br. clear Br. zstep. zstep. zstep. eapply (JOIN P_STR_TRUNC). unfold sfx_str. replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  intros sfx y11 y13 ESFX. unf.
  (* or a1 ; or a3 ; snez ; ld h ; ld n ; sll ; or want_n ; xor ; ld prime ; mul h' ; xor ; xor ; or mism ; bnez mism *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? t)) with t in * by (destruct TR as [-> | ->]; reflexivity).
  replace (Z.land (Z.lxor h t * 1099511628211) 18446744073709551615) with (ser_h' h t) by (unfold ser_h', P_FNV_PRIME; rewrite land_ones64; reflexivity).
  replace (Z_to_bv 64 (Z.lxor h t * 1099511628211) : word) with (Z_to_bv 64 (ser_h' h t) : word) by (unfold ser_h', P_FNV_PRIME; apply Z_to_bv_mod64).
  assert (HR' : 0 <= ser_h' h t < 2^64) by (unfold ser_h'; apply Z.mod_pos_bound; lia).
  set (h' := ser_h' h t) in *.
  rewrite (obj_want_n_eq b0 b1 b2 b3) by lia.
  set (want_n := b0 + 256 * b1 + 65536 * (b2 + 256 * b3)) in *.
  assert (WNR : 0 <= want_n < 2^32) by (subst want_n; lia).
  change (Z.lor (Z.lxor n want_n) (Z.lxor h' want_h)) with (obj_mism n want_n h' want_h).
  pose proof (obj_mism_range n want_n h' want_h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as MMR.
  set (mism := obj_mism n want_n h' want_h) in *.
  (* bnez mism -> FAIL str | pass str into a3 ; then +0x3bc8 *)
  assert (JOIN2 : forall (z10 z11 : word),
    evt psegs Q (MS (oregs SPF cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 slot) (Z_to_bv 64 kind) z10 z11 (Z_to_bv 64 sfx) (Z_to_bv 64 (pf_str (mism =? 0))) (Z_to_bv 64 want_n)
                       (Z_to_bv 64 h) (Z_to_bv 64 n) (Z_to_bv 64 h') (Z_to_bv 64 want_h) (Z_to_bv 64 mism) (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 b2) (Z_to_bv 64 (256 * b3)) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3bc8))) fc None m (seg_rom psegs))).
  2:{ zstep. destruct (Z.eq_dec mism 0) as [M0|M1].
      - br_f Br. clear Br. zstep. zstep. zstep. rewrite M0 in JOIN2 |- *. cbn [Z.eqb pf_str] in JOIN2. unf. apply JOIN2.
      - br_t Br. clear Br. zstep. zstep. replace (mism =? 0) with false in JOIN2 by (symmetry; apply Z.eqb_neq; exact M1). cbn [pf_str] in JOIN2. unf. apply JOIN2. }
  intros z10 z11. unf.
  (* ld s6,208 ; li s5,1 ; add s4 ; auipc a1 ; add a0 ; add a1 fmt ; sd a2,0 ; sd a3,8 ; mv a2 ; mv a3 ; mv a5 ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst sfx. eapply (K2 _ eq_refl); [exact SCR| exact MU| exact WM| exact MI].
Qed.
