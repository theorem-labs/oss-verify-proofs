(*                         for        (claim                   ,            ,    ,    ): D17b/DU/Tr2/Sp/P_tr_M.v = the UBSan
   twin of          's                         (md5             ), by                                    imports to the UBSan
   image modules (AddrU, DUImg), D17b/DU/Tr2/PSpFrame and the DU Tr2/Sp twins P_u16_u64 (8ea71970) / P_mut_lib (this piece).
   CHANGED STATEMENTS (r2 UBSan image): P_STR_ZBUF := AddrU.a_target_run_65 and P_STR_RAW := AddrU.a_target_run_85, the
   strings "zbuf" / "raw" RE-POINTED BY CONTENT (AddrU's comments; r2 plain: AddrP.a_target_run_83 / _84). Every other
   statement and name as DP. Same-name notes (as in DP): this file's flag_vmc (the arm-27 inlined dsl_flag at nbits = 0) is
   NOT the dsl_flag site's flag_vmc (sites/du/dsl_flag_spec_r2, Exported by DU P_aflag); xs_eq / remu_lit are local lemmas
   whose UBSan 11-15 namesakes (DU/Sp/H_fill, DU/Sp/H_stage) are separate lemmas, not definitions. *)
(*                            , piece                 (          , under       ;     path                        ): the r2 twin
   of the 11-15 D17b/DP/Sp/P_tr_M.v (          , Orig r0b), DEFINITIONS AND PURE LEMMAS ONLY, same names, proof lines unchanged.
   KEPT: flag_vmc, flag_b, mode_b, mode_vmc, div3_magic, mode_magic, flag_vmc_fields, set_bits_wf, set_pc_wf, rd5, mask_of,
   rd5_range, shl8_256, obyte_out, obyte_in, rdbyte (Ltac), newn_of, remu_lit, zero_block_split', mbyte, xs_eq, fillw,
   fillw_length, fillw_range, le1_lit, clamp_len, flip_at, m5_out, str_of_kf, a6_magic_ne, a6_magic_eq, and the two string
   constants str_of_kf names: P_STR_ZBUF, P_STR_RAW, RE-POINTED BY CONTENT to r2's AddrP names (r2 a_target_run_83 = "zbuf",
   a_target_run_84 = "raw"; 11-15 had a_target_run_86 / a_target_run_87, the same two strings).
   CUT (      's direction: every walk and every target_run+offset definition; the r2 arm-27 walk is          's and imports
   this file): P_M_SKIP, P_M_CONT,                 , P_MALLOC, P_M_RET_MALLOC, P_M_RET_MEMSET, P_MEMCPY, P_M_RET_MEMCPY,
   P_M_RET_NOTE, P_M_RET_REPORT, P_M_RET_HPUT, P_FMT_MUTATE, P_STR_OUT, the local Ltac unf (11-15 l.22-33), the walks tr_SKIP,
   tr_M1, tr_M2a, tr_M2b, tr_M34, tr_fill_loop, tr_M5, tr_M6, tr_M7, tr_M8, and memcpy_postZ / memcpy_specZ (11-15 l.437-459:
   a memcpy callee contract over DP/F_memcpy,       's layer).
   Imports moved to the r2 twins: P_u16_u64 -> D17b/DP/Tr2/Sp/P_u16_u64 (        obyte, obyte_range), P_mut_lib ->
   D17b/DP/Tr2/Sp/P_mut_lib (this piece: land_ones64'), PSpFrame -> Tr2/PSpFrame; F_memcpy, P_tails, P_libwrap, ByteFacts
   dropped (used only by the cut parts). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64 P_mut_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the two strings str_of_kf names (by content on r2: "zbuf", "raw") *)
Definition P_STR_ZBUF : Z := AddrU.a_target_run_65.
Definition P_STR_RAW : Z := AddrU.a_target_run_85.

(* ====================================================================== *)
(** ** pure pieces of the first segment *)
(* ====================================================================== *)
(** V after the inlined dsl_flag: one byte consumed (or none), bits = b>>1, nbits = 7 *)
Definition flag_vmc (v : vmc) (payload : list byte) : vmc :=
  let '(b, pc1) := obyte (mv_frame_end v) payload (mv_pc v) in set_bits (set_pc v pc1) (b / 2) 7.
Definition flag_b (v : vmc) (payload : list byte) : Z := fst (obyte (mv_frame_end v) payload (mv_pc v)).
(** then the inlined dsl_choice(3) *)
Definition mode_b (v : vmc) (payload : list byte) : Z := fst (obyte (mv_frame_end v) payload (mv_pc (flag_vmc v payload))).
Definition mode_vmc (v : vmc) (payload : list byte) : vmc :=
  set_pc (flag_vmc v payload) (snd (obyte (mv_frame_end v) payload (mv_pc (flag_vmc v payload)))).

Lemma div3_magic : forall x, 0 <= x < 256 -> x * 171 / 512 = x / 3.
Proof. intros x Hx. lia. Qed.

(** clang's "b % 3" for a byte: q = (b*171)>>9 (= b/3), then b - q - 2q in 32-bit registers, masked to a byte *)
Lemma mode_magic : forall b, 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.land (bv_swrap 32 (b - Z.shiftr (b * 171) 9)) 18446744073709551615
                                - Z.land (Z.shiftl (Z.shiftr (b * 171) 9) 1) 18446744073709551615)) 18446744073709551615) 255 = b mod 3.
Proof.
  intros b Hb. rewrite !Z.shiftr_div_pow2, !Z.shiftl_mul_pow2 by lia. change (2 ^ 9) with 512. change (2 ^ 1) with 2.
  rewrite (div3_magic b Hb).
  rewrite (swrap32_id (b - b / 3)) by lia. rewrite !land_ones64'.
  rewrite (Z.mod_small (b - b / 3)) by lia. rewrite (Z.mod_small (b / 3 * 2)) by lia.
  rewrite (swrap32_id (b - b / 3 - b / 3 * 2)) by lia. rewrite (Z.mod_small (b - b / 3 - b / 3 * 2)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite (Z.mod_small _ (2 ^ 8)) by lia. lia.
Qed.

Lemma flag_vmc_fields : forall v payload,
  mv_frame_end (flag_vmc v payload) = mv_frame_end v /\ mv_prog (flag_vmc v payload) = mv_prog v /\ mv_prog_len (flag_vmc v payload) = mv_prog_len v
  /\ mv_h (flag_vmc v payload) = mv_h v /\ mv_pc (flag_vmc v payload) = snd (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold flag_vmc. destruct (obyte _ _ _) as [b pc1]. cbn. repeat split; reflexivity. Qed.

Lemma set_bits_wf : forall v b nb, vmc_wf v -> 0 <= b < 2^32 -> 0 <= nb < 2^32 -> vmc_wf (set_bits v b nb).
Proof. intros v b nb WF HB HN. destruct WF; split; cbn; try assumption. Qed.
Lemma set_pc_wf : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_pc v x).
Proof. intros v x WF HX. destruct WF; split; cbn; try assumption. Qed.

(* ====================================================================== *)
(** ** the five operand bytes of the mutate arm and the byte-read idiom *)
(* ====================================================================== *)
Definition rd5 (fe : Z) (payload : list byte) (pc : Z) : Z * Z * Z * Z * Z * Z :=
  let '(b0, p4) := obyte fe payload pc in let '(b1, p5) := obyte fe payload p4 in let '(b2, p6) := obyte fe payload p5 in
  let '(b3, p7) := obyte fe payload p6 in let '(b4, p8) := obyte fe payload p7 in (b0, b1, b2, b3, b4, p8).
Definition mask_of (b4 : Z) : Z := if b4 =? 255 then 1 else b4 + 1.

Lemma rd5_range : forall fe payload pc, pc <= fe ->
  let '(b0, b1, b2, b3, b4, p8) := rd5 fe payload pc in
  0 <= b0 < 256 /\ 0 <= b1 < 256 /\ 0 <= b2 < 256 /\ 0 <= b3 < 256 /\ 0 <= b4 < 256 /\ pc <= p8 <= fe.
Proof.
  intros fe payload pc H. unfold rd5.
  pose proof (obyte_range fe payload pc H) as [R0 P0]. destruct (obyte fe payload pc) as [b0 p4]. cbn [fst snd] in R0, P0.
  pose proof (obyte_range fe payload p4 ltac:(lia)) as [R1 P1]. destruct (obyte fe payload p4) as [b1 p5]. cbn [fst snd] in R1, P1.
  pose proof (obyte_range fe payload p5 ltac:(lia)) as [R2 P2]. destruct (obyte fe payload p5) as [b2 p6]. cbn [fst snd] in R2, P2.
  pose proof (obyte_range fe payload p6 ltac:(lia)) as [R3 P3]. destruct (obyte fe payload p6) as [b3 p7]. cbn [fst snd] in R3, P3.
  pose proof (obyte_range fe payload p7 ltac:(lia)) as [R4 P4]. destruct (obyte fe payload p7) as [b4 p8]. cbn [fst snd] in R4, P4.
  lia.
Qed.

Lemma shl8_256 : forall b, Z.shiftl b 8 = 256 * b.
Proof. intros b. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.

Lemma obyte_out : forall fe payload pc, fe <= pc -> obyte fe payload pc = (0, pc).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [lia| reflexivity]. Qed.
Lemma obyte_in : forall fe payload pc, pc < fe -> obyte fe payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); [reflexivity| lia]. Qed.

(** a byte read at [pc] (four insns ld prog ; add|addi ; addi|add ; sd pc — in either order — then lbu): run the four steps first *)
Ltac rdbyte payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegs _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

(* ====================================================================== *)
(** ** the size of the copy and the remainder *)
(* ====================================================================== *)
Definition newn_of (mode off sn : Z) : Z := if mode =? 1 then (if off =? 0 then 1 else off) else sn.

Lemma remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

(** the fresh zeroed block as header cells + payload chunk (= DP/Sp/P_tr_R.zero_block_split, su's text) *)
Lemma zero_block_split' : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (n + 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (n + 16)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(* ====================================================================== *)
(** ** the fill (mode 2): q[off+j] = (byte)(dsl_rand() >> 24), j < n *)
(* ====================================================================== *)
Definition mbyte (x' : Z) : Z := Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24.

Lemma xs_eq : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof.
  intros x. unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64, DslBytes.m64. change DslBytes.ones64 with 18446744073709551615.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x). set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.land (Z.shiftl x1 25) _) x1). set (x2 := Z.lxor x1 _).
  rewrite (Z.lxor_comm (Z.shiftr x2 27) x2). reflexivity.
Qed.

Fixpoint fillw (k : nat) (i : Z) (x : Z) (bs : list byte) : list byte * Z :=
  match k with
  | O => (bs, x)
  | S k' => let x' := DslState.xorshift_next x in fillw k' (i + 1) x' (upd bs (Z.to_nat i) (Z_to_bv 8 (mbyte x')))
  end.
Lemma fillw_length : forall k i x bs, length (fst (fillw k i x bs)) = length bs.
Proof. induction k as [|k IH]; intros i x bs; cbn [fillw fst]; [reflexivity|]. rewrite IH, upd_length. reflexivity. Qed.
Lemma fillw_range : forall k i x bs, 0 <= x < 2^64 -> 0 <= snd (fillw k i x bs) < 2^64.
Proof. induction k as [|k IH]; intros i x bs Hx; cbn [fillw snd]; [exact Hx|]. apply IH. apply xorshift_next_range. exact Hx. Qed.

Lemma le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

(* ====================================================================== *)
(** ** the mutation's outputs *)
(* ====================================================================== *)
Definition clamp_len (len sn off : Z) : Z := if len - 1 <? sn - off then len else sn - off.
Definition flip_at (bs : list byte) (off mask : Z) : list byte :=
  upd bs (Z.to_nat off) (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) bs (Z_to_bv 8 0))) mask)).
(** (payload', rng', the len register s11) after the mutation *)
Definition m5_out (mode off mask len sn : Z) (x : Z) (bs : list byte) : list byte * Z * Z :=
  if mode =? 2 then
    let l' := clamp_len len sn off in
    if l' =? 0 then (bs, x, 0) else let '(bs', x') := fillw (Z.to_nat l') off x bs in (bs', x', l')
  else if mode =? 0 then (flip_at bs off mask, x, len)
  else (bs, x, len).
Definition str_of_kf (kf : Z) : Z := if kf =? 0 then P_STR_RAW else P_STR_ZBUF.

Lemma a6_magic_ne : forall mode l, 0 <= mode < 256 -> mode <> 2 -> 0 <= l < 2^64 ->
  Z.land (Z.land (Z.b2z (0 <? Z.land (mode + -2) 18446744073709551615) + -1) 18446744073709551615) l = 0.
Proof.
  intros mode l HM NE HL. rewrite (land_ones64' (mode + -2)).
  assert (E : (mode + -2) mod 2 ^ 64 <> 0).
  { intros E. apply Z.mod_divide in E; [| lia]. destruct E as [q Hq]. assert (q = 0 \/ q = -1 \/ q <= -2 \/ 1 <= q) by lia. lia. }
  pose proof (Z.mod_pos_bound (mode + -2) (2 ^ 64) ltac:(lia)).
  destruct (Z.ltb_spec 0 ((mode + -2) mod 2 ^ 64)); [| lia]. cbn. reflexivity.
Qed.
Lemma a6_magic_eq : forall l, 0 <= l < 2^64 ->
  Z.land (Z.land (Z.b2z (0 <? Z.land (2 + -2) 18446744073709551615) + -1) 18446744073709551615) l = l.
Proof.
  intros l HL. replace (Z.land (Z.b2z (0 <? Z.land (2 + -2) 18446744073709551615) + -1) 18446744073709551615) with (Z.ones 64) by reflexivity.
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
