(*                     (api r2          PLAIN, pin                     , lps         ): THE OWN MACHINE WALK OF ARM 0 (info) on r2,
   the port of 11-15 D17b/DP/Sp/P_infoO_head.v (w2's plain-tactic source) with the r2 offsets, frame (V = SPF + 520) and registers.
   r2's arm 0 (dsl.c fa6ddf48 l.779-787) has no choice byte, no zError, no get_crc_table, no digest loop and one report, so the
   11-15 pieces op0_s0 / op0_s2 / op0_s4 / op0_loop / op0_s7 have no r2 twin. The r2 pieces (symbol + offset only):
     a0_s0  target_run+0x450  jal zlibVersion ; mv s0,a0 ; jal zlibCompileFlags                      -> target_run+0x45c
     a0_s3  target_run+0x45c  the inline dsl_u32: three bytes kept (b0, b1 << 8, (b2 & 15) << 16), the fourth skipped,
                              each read guarded by pc < frame_end (five paths)                        -> target_run+0x1998
     a0_s5  target_run+0x1998 jal compressBound ; the note's arguments ; jal dsl_note                 -> dsl_note
     a0_h   = a0_s0 ; a0_s3 ; a0_s5
     a0_s6  target_run+0x19b4 beqz s0 (not taken) ; jal strlen ; the report's arguments ; jal dsl_report -> dsl_report
     a0_s8  target_run+0x19dc j target_run+0x1f70 ; the rc 0 digest piece (shared with ops 14, 25, 33) ; j target_run+0x3af8
                              (the rc 0 entry of the accounting tail, row P_H1_ACCT)
   SECTION HYPOTHESES (RULING R3 sites,               ): zlibVersion_seg_r2, zlibCompileFlags_seg_r2, compressBound_seg_r2
   (11-15 P_zmisc.v l.78 / l.87 / l.113), strlen_spec_r2 (11-15 Pf/F_strlen.v l.181). The u8 operand vocabulary is       's
   r2 edition D17b/DP/Tr2/Sp/P_aflag (u8_val / u8_pc / u8_pre). Builds against                         (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the cut points (symbol + offset)                                   *)
(* ===================================================================== *)
Definition P_A0_ENTRY : Z := (addr! (AddrP.f_target_run + 0x450)).       (** = P_ARM_ENTRY 0 *)
Definition P_A0_RD : Z := (addr! (AddrP.f_target_run + 0x45c)).          (** ra of the jal zlibCompileFlags: the inline dsl_u32 *)
Definition P_A0_CB : Z := (addr! (AddrP.f_target_run + 0x1998)).         (** jal compressBound *)
Definition P_A0_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x19b4)).   (** ra of the jal dsl_note *)
Definition P_A0_RET_REP : Z := (addr! (AddrP.f_target_run + 0x19dc)).    (** ra of the jal dsl_report *)
Definition P_A0_ACCT0 : Z := (addr! (AddrP.f_target_run + 0x3af8)).      (** the rc 0 entry of the accounting tail (P_H1_ACCT) *)
Definition P_A0_NOTE : Z := AddrP.f_dsl_note.
Definition P_A0_REPORT : Z := AddrP.f_dsl_report.
Definition P_A0_FMT : Z := AddrP.a_target_run_29.          (** "info flags=%08lx cbound=%lu\n" *)
Definition P_A0_STR_VERSION : Z := AddrP.a_target_run_30.  (** "  version" *)

Lemma P_A0_ENTRY_arm : P_A0_ENTRY = P_ARM_ENTRY 0.
Proof. vm_compute. reflexivity. Qed.

(* the operand byte: u8_val / u8_pc / u8_pre / u8_val_range of       's r2 edition D17b/DP/Tr2/Sp/P_aflag (   ,    ) *)

(** V's record after ONE model byte step (11-15 P_infoO_head.nx) *)
Definition nx (v : vmc) : vmc := set_pc v (u8_pc v).

Lemma set_pc_set_pc0 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

(** the 20-bit length the image hands to compressBound: b0 | b1 << 8 | (b2 & 15) << 16, v = V before the read *)
Definition info_n (v : vmc) (P : list byte) : Z :=
  Z.lor (Z.lor (u8_val (nx v) P * 256) (u8_val v P)) (u8_val (nx (nx v)) P mod 16 * 65536).

Lemma log2_lt_of : forall n x, 0 < n -> 0 <= x < 2^n -> Z.log2 x < n.
Proof.
  intros n x Hn Hx. destruct (Z.eq_dec x 0) as [->|NE]; [cbn; lia|].
  apply Z.log2_lt_pow2; lia.
Qed.

Lemma lor_bound : forall n x y, 0 < n -> 0 <= x < 2^n -> 0 <= y < 2^n -> 0 <= Z.lor x y < 2^n.
Proof.
  intros n x y Hn Hx Hy. pose proof (Z.lor_nonneg x y) as NN. split; [apply NN; lia|].
  destruct (Z.eq_dec (Z.lor x y) 0) as [E|NE]; [rewrite E; apply Z.pow_pos_nonneg; lia|].
  apply Z.log2_lt_pow2; [lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt; apply log2_lt_of; lia.
Qed.

Lemma info_n_range : forall v P, 0 <= info_n v P < 2^20.
Proof.
  intros v P. unfold info_n.
  pose proof (u8_val_range v P) as R0. pose proof (u8_val_range (nx v) P) as R1. pose proof (u8_val_range (nx (nx v)) P) as R2.
  set (b0 := u8_val v P) in *. set (b1 := u8_val (nx v) P) in *. set (b2 := u8_val (nx (nx v)) P) in *.
  pose proof (Z.mod_pos_bound b2 16 ltac:(lia)) as M2.
  apply lor_bound; [lia| | lia].
  pose proof (lor_bound 16 (b1 * 256) b0 ltac:(lia) ltac:(lia) ltac:(lia)) as L. lia.
Qed.

(** the image's two byte pieces, decided on all 256 byte values (11-15 op0_s3's byte_cases) *)
Lemma sl8_land : forall b, 0 <= b < 256 -> Z.land (Z.shiftl b 8) 18446744073709551615 = b * 256.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun x => Z.eqb (Z.land (Z.shiftl x 8) 18446744073709551615) (x * 256)) ltac:(vm_compute; reflexivity) b Hb) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma sl8_mul : forall b, 0 <= b < 256 -> Z.shiftl b 8 = b * 256.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma sl60_sr44 : forall b, 0 <= b < 256 -> Z.shiftr (Z.land (Z.shiftl b 60) 18446744073709551615) 44 = b mod 16 * 65536.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun x => Z.eqb (Z.shiftr (Z.land (Z.shiftl x 60) 18446744073709551615) 44) (x mod 16 * 65536))
                ltac:(vm_compute; reflexivity) b Hb) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

(** V's first five cells (prog, prog_len, pc, op_off, frame_end: what the inline read loads and stores) and the rest; the rest
    does not mention pc, so a walk that only moves pc carries it by munch instead of through every store (    size gate) *)
Definition v5 (v : vmc) : list cell :=
  [C8 (Z_to_bv 64 (mv_prog v)); C8 (Z_to_bv 64 (mv_prog_len v)); C8 (Z_to_bv 64 (mv_pc v)); C8 (Z_to_bv 64 (mv_op_off v));
   C8 (Z_to_bv 64 (mv_frame_end v))].
Definition vrest (v : vmc) : list cell := skipn 5 (vcells v).

Lemma VAT_split5 : forall m vA v, VAT psegs m vA v <-> rw_cells psegs m vA (v5 v) /\ rw_cells psegs m (vA + 40) (vrest v).
Proof.
  intros m vA v. unfold VAT. replace (vcells v) with (v5 v ++ vrest v) by reflexivity.
  rewrite rw_cells_app. assert (E : Z.of_nat (cells_size (v5 v)) = 40) by reflexivity. rewrite E. reflexivity.
Qed.
Lemma vrest_set_pc : forall v x, vrest (set_pc v x) = vrest v.
Proof. reflexivity. Qed.
Lemma vrest_size : forall v, Z.of_nat (cells_size (vrest v)) = VSIZE - 40.
Proof.
  intros v. pose proof (vcells_size v) as S.
  replace (vcells v) with (v5 v ++ vrest v) in S by reflexivity. rewrite cells_size_app in S.
  assert (E : cells_size (v5 v) = 40%nat) by reflexivity. rewrite E in S. lia.
Qed.

(** re-join V at a path's end: the five cells as the walk left them, the rest by munch *)
Ltac a0_vclose VRk MU WM :=
  apply VAT_split5; split;
  [ unfold v5; cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end set_pc]; eassumption
  | rewrite ?vrest_set_pc; exact (VRk _ MU WM) ].

Ltac ret_evenO :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?a)] => rewrite (ret_pc_even a) by (cbn; lia) end.

(** a continuation's nx / u8_val terms put in the path's own terms, ON A SMALL GOAL (11-15 P_infoO_head.nx_K did this
    inside the continuation, whose type every rewrite then copied: 3 s of kernel time per path) *)
Ltac a0_dec :=
  unfold info_n, nx, u8_val, u8_pc; rewrite ?set_pc_set_pc0;
  repeat first
    [ progress cbn [mv_pc mv_frame_end set_pc]
    | match goal with
      | |- context [?a <? ?b] =>
          first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
      end
    | progress cbv iota ];
  repeat match goal with
         | |- context [mv_pc ?vv + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                                               replace (mv_pc vv + b + c) with (mv_pc vv + e) by lia
         end.

(** the register forms of the path, in the continuation's terms *)
Ltac byte_range b := pose proof (bv_unsigned_in_range 8 b) as RR; unfold bv_modulus in RR; cbn in RR; lia.
Ltac a0_norm :=
  repeat match goal with
         | |- context [Z.land (Z.shiftl (bv_unsigned ?b) 8) 18446744073709551615] =>
             rewrite (sl8_land (bv_unsigned b)) by byte_range b
         | |- context [Z.shiftr (Z.land (Z.shiftl (bv_unsigned ?b) 60) 18446744073709551615) 44] =>
             rewrite (sl60_sr44 (bv_unsigned b)) by byte_range b
         | |- context [Z.shiftl (bv_unsigned ?b) 8] =>
             rewrite (sl8_mul (bv_unsigned b)) by byte_range b
         end;
  rewrite ?Z.lor_0_l, ?Z.lor_0_r.

(** one register equation of the continuation: the machine's value = the continuation's *)
Ltac a0_veq :=
  try unfold z64; a0_dec;
  repeat match goal with H : zbyte_at ?P ?i = _ |- context [zbyte_at ?P ?i] => rewrite H end;
  try change (0 * 256) with 0; try change (0 mod 16 * 65536) with 0;
  a0_norm; first [reflexivity| f_equal; lia].
(** V at a path's end, for the continuation's nx^4 record *)
Ltac a0_vat VRk MU WM := a0_dec; a0_vclose VRk MU WM.

Section Arm0Walk.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.

  (* ===================================================================== *)
  (** ** target_run+0x450: zlibVersion ; zlibCompileFlags                   *)
  (* ===================================================================== *)
  Lemma a0_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q (MS (mkR (Z_to_bv 64 P_A0_RD) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A_ZVERSION) x9 (Z_to_bv 64 ZApiMisc.zlibCompileFlags_m) x11 x12 x13
                         x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_RD) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold P_A0_ENTRY, P_A0_RD in *.
    (* jal zlibVersion *)
    zstep. eapply zlibVersion_seg_r2. ret_evenO.
    (* mv s0,a0 ; jal zlibCompileFlags *)
    zstep. zstep. eapply zlibCompileFlags_seg_r2. ret_evenO.
    exact K.
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x45c: the inline dsl_u32 (three bytes kept, the fourth skipped) *)
  (* ===================================================================== *)
  Lemma a0_s3 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
    VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
    (** the continuation takes the five register values with their equations (so the walk never rewrites inside it: the
            size gate) *)
    (forall (m' : word -> option byte) (w10 w12 w13 w14 : word),
       w10 = Z_to_bv 64 (info_n v P) -> w12 = Z_to_bv 64 (mv_pc (nx (nx (nx (nx v))))) ->
       w13 = Z_to_bv 64 (u8_val (nx v) P * 256) -> w14 = Z_to_bv 64 (u8_val (nx (nx v)) P mod 16 * 65536) ->
       VAT psegs m' (SP + 520) (nx (nx (nx (nx v)))) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 w10 (Z_to_bv 64 (mv_frame_end v)) w12 w13 w14 x15 x16 x17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_A0_CB) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_RD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE PLO K.
    unfold P_A0_RD, P_A0_CB in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* V split: the five cells the read touches stay in the context; the rest rides by munch (closed, so no store touches it) *)
    apply VAT_split5 in V. destruct V as [V5 VR]. unfold v5 in V5.
    assert (VRk : forall m', munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' -> rw_cells psegs m' (SP + 520 + 40) (vrest v)).
    { intros m' MU' WM'. eapply rw_cells_transport; [exact VR| exact MU'| exact WM'|].
      rewrite vrest_size. unfold VSIZE. first [cbn; lia| constructor; cbn; [lia| constructor]| unfold disjoint_from; cbn; lia]. }
    clear VR.
    (* ld a2,536(sp) ; ld a1,552(sp) ; mv s1,a0 ; bltu a2,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
    2: { (* ===== no byte ===== *)
      br_f B0. clear B0.
      (* j +0x193c ; li a0,0 ; bltu (not taken) ; j +0x48c ; li a3,0 ; bgeu (taken) ; li a4,0 ; bgeu (taken) ; j +0x1990 ; or ; or *)
      zstep. zstep. zstep. br_f B1. clear B1. zstep. zstep. zstep. br_t B2. clear B2. zstep. zstep. br_t B3. clear B3. zstep.
      zstep. zstep.
      eapply K; [a0_veq| a0_veq| a0_veq| a0_veq| a0_vat VRk MU WM| exact PB| eassumption| exact MU| exact WM]. }
    (* ===== b0 ===== *)
    br_t B0. clear B0.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    (* ld a0,520(sp) ; add a0,a0,a2 ; add a2,a2,1 ; sd a2,536(sp) *)
    zstep. zstep. zstep. zstep.
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    (* lbu a0 *)
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    (* bgeu a2,a1 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT1|GE1].
    2: { (* ===== b0 alone ===== *)
      br_t B1. clear B1.
      (* li a3,0 ; bgeu (taken) ; li a4,0 ; bgeu (taken) ; j +0x1990 ; or ; or *)
      zstep. zstep. br_t B2. clear B2. zstep. zstep. br_t B3. clear B3. zstep. zstep. zstep.
      eapply K; [a0_veq| a0_veq| a0_veq| a0_veq| a0_vat VRk MU WM| exact PB| eassumption| exact MU| exact WM]. }
    (* ===== b1 ===== *)
    br_f B1. clear B1.
    (* j +0x1948 *)
    zstep.
    destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    (* ld a3,520(sp) ; add a3,a3,a2 ; add a2,a2,1 ; sd a2,536(sp) *)
    zstep. zstep. zstep. zstep.
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
    (* lbu a3 *)
    zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
    (* sll a3,a3,8 ; bltu a2,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT2|GE2].
    2: { (* ===== b0, b1 ===== *)
      br_f B2. clear B2.
      (* j +0x498 ; li a4,0 ; bgeu (taken) ; j +0x1990 ; or ; or *)
      zstep. zstep. zstep. br_t B3. clear B3. zstep. zstep. zstep.
      eapply K; [a0_veq| a0_veq| a0_veq| a0_veq| a0_vat VRk MU WM| exact PB| eassumption| exact MU| exact WM]. }
    (* ===== b2 ===== *)
    br_t B2. clear B2.
    destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
    (* ld a4,520(sp) ; add a4,a4,a2 ; add a2,a2,1 ; sd a2,536(sp) *)
    zstep. zstep. zstep. zstep.
    pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RD2.
    (* lbu a4 *)
    zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
    (* sll a4,a4,60 ; srl a4,a4,44 ; bgeu a2,a1 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v + 3) (mv_frame_end v)) as [LT3|GE3].
    2: { (* ===== b0, b1, b2; no fourth byte ===== *)
      br_t B3. clear B3.
      (* or ; or *)
      zstep. zstep.
      eapply K; [a0_veq| a0_veq| a0_veq| a0_veq| a0_vat VRk MU WM| exact PB| eassumption| exact MU| exact WM]. }
    (* ===== the fourth byte skipped ===== *)
    br_f B3. clear B3.
    (* add a2,a2,1 ; sd a2,536(sp) ; or ; or *)
    zstep. zstep. zstep. zstep.
    eapply K; [a0_veq| a0_veq| a0_veq| a0_veq| a0_vat VRk MU WM| exact PB| eassumption| exact MU| exact WM].
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x1998: compressBound(the 20-bit length) ; the note's arguments ; jal dsl_note *)
  (* ===================================================================== *)
  Lemma a0_s5 : forall (Q : machine_state -> Prop) (SP n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^20 ->
    evt psegs Q (MS (mkR (Z_to_bv 64 P_A0_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A0_FMT)
                         x9 (Z_to_bv 64 (Deflate.compressBound_m n)) x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_NOTE) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_CB) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR K. unfold P_A0_CB, P_A0_RET_NOTE, P_A0_NOTE, P_A0_FMT in *.
    (* jal compressBound *)
    zstep. eapply (compressBound_seg_r2 _ n); [exact NR|]. intros y11 y12 y13. ret_evenO.
    (* mv a3,a0 ; auipc a0 ; add a1,a0,lo ; add a0,sp,520 ; mv a2,s1 ; jal dsl_note *)
    do 6 zstep.
    exact K.
  Qed.

  (* ===================================================================== *)
  (** ** THE HEAD IN ONE PIECE: target_run+0x450 to the note's call         *)
  (* ===================================================================== *)
  Lemma a0_h : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
    VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
    (forall (m' : word -> option byte),
       VAT psegs m' (SP + 520) (nx (nx (nx (nx v)))) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_A0_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                            (Z_to_bv 64 A_ZVERSION) (Z_to_bv 64 ZApiMisc.zlibCompileFlags_m)
                            (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_A0_FMT) (Z_to_bv 64 ZApiMisc.zlibCompileFlags_m)
                            (Z_to_bv 64 (Deflate.compressBound_m (info_n v P))) (Z_to_bv 64 (u8_val (nx (nx v)) P mod 16 * 65536))
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_A0_NOTE) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE PLO K.
    pose proof (info_n_range v P) as NR.
    eapply a0_s0.
    eapply (a0_s3 Q SP v P m F fc); [exact SP0| exact SPB| exact V| exact PB| exact MI| exact PRE| exact PLO|].
    intros m1 w10 w12 w13 w14 E10 E12 E13 E14 V1 PB1 MI1 MU1 WM1. subst w10 w12 w13 w14.
    eapply (a0_s5 Q SP (info_n v P) m1 F fc); [exact NR|].
    exact (K m1 V1 PB1 MI1 MU1 WM1).
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x19b4: strlen(the version string) ; the report's arguments ; jal dsl_report *)
  (* ===================================================================== *)
  Lemma a0_s6 : forall (Q : machine_state -> Prop) (SP A : Z) (str slack : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < A < 2^64 ->
    bytes_at psegs m A (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
    (- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' -> bytes_at psegs m' A (str ++ Z_to_bv 8 0 :: slack) ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_A0_RET_REP) (Z_to_bv 64 SP) x3 x4 z5 z6 z7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (SP + 520))
                            (Z_to_bv 64 P_A0_STR_VERSION) (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 (Z.of_nat (length str))) z15 z16 z17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
             F (Z_to_bv 64 P_A0_REPORT) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AR BY NZ PAD MI K.
    unfold P_A0_RET_NOTE, P_A0_RET_REP, P_A0_REPORT, P_A0_STR_VERSION in *.
    (* beqz s0 (not taken) ; mv a0,s0 ; jal strlen *)
    zstep. first [br_f G; try clear G| if_false]. zstep. zstep.
    eapply evt_cut.
    { eapply strlen_spec_r2 with (a0 := Z_to_bv 64 A) (str := str) (slack := slack);
        [rewrite unsigned_lit by lia; exact BY| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI]. }
    cbv beta. intros ms' PO. unfold strlen_post_r2 in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
    rewrite unsigned_lit in BY2 by lia.
    ret_evenO.
    (* mv a4,a0 ; auipc a0 ; add a1,a0,lo ; add a0,sp,520 ; li a2,0 ; mv a3,s0 ; jal dsl_report *)
    do 7 zstep.
    eapply K; eassumption.
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x19dc: j +0x1f70, to the shared rc 0 digest piece (      's tail_rc0_s3_r2, the r2 twin of 11-15
      P_tails_x.tail_201c); the 11-15 op0_s8 (P_infoO_head.v), one jump *)
  (* ===================================================================== *)
  Definition P_A0_RC0_S3 : Z := (addr! (AddrP.f_target_run + 0x1f70)).    (** = acct_tailK_r2.P_TAIL_RC0_S3 *)

  Lemma a0_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_RC0_S3) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_A0_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold P_A0_RET_REP, P_A0_RC0_S3 in *.
    (* j +0x1f70 *)
    zstep. exact K.
  Qed.
End Arm0Walk.
