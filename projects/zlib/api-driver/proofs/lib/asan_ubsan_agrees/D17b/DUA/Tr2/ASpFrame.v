(*                       (api r2         , ASan pin          =                            , lps         ):
   D17b/DUA/Tr2/ASpFrame.v = target_run's FRAME on the r2 ASan pin, retargeted from the 11-15 D17b/DUA/Sp/ASpFrame.v
   (        copy md5                                 ; the 11-15 names kept,            (c)). Read off the r2 pin by
   symbol plus offset (                             , a symbolic sweep of target_run+0x0 .. +0x548; AddrA = w2's r2 table).
   What is the SAME as 11-15: the real frame 704 with the 13 saves at [SPE - 104, SPE) and s1 = (SPE - 704) & -32; the
   fake frame of class 5 asked with 1568 bytes (`li a0,1568` at target_run+0x78), its header (magic, descriptor
   AddrA.a_target_run_3, target_run's pc: target_run+0xd8 .. +0xe0), its layout (locals at + 32, V at + 480, the line
   buffer at + 1264) and its shadow pattern (target_run+0xf0 .. +0x2d8); the frame-base slots 560(s1) and 56(s1);
   the five live-cap constants; S at s1 + 568.
   What DIFFERS (r2 code): the rodata names (A_FNV_BASIS_A, the tables, the seed word keep their 11-15 a_ numbers by
   chance: checked by value); the scratch statics' four bases are the auipc results at target_run+0x514 / +0x51c /
   +0x524 / +0x52c with POSITIVE offsets 4 / 28 / 52 / 76 (slots 488 / 472 / 464 / 448); dsl_alloc_armed through the
   auipc at target_run+0x37c (+ 252), fa_ready through the base at target_run+0x394 kept at 184(s1) (+ 260). The
   live-cap constants sit in other slots (288, 296, 440, 264; the bound at 512): ArmStmtA's aflo_cells.
   The 11-15 UBSan-image imports (                   ) are their r2 twin                      (zcells, zjunks, zjunk,
   junk8_C8, vzero_bytes: image-free lemmas). Statements and image-independent recasts only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* r2 twin of 11-15                     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** Image constants *)
Definition A_TARGET_RUN : Z := AddrA.f_target_run.
Definition A_TR_REAL : Z := 704.               (** the real frame below the entry sp, before the 32-alignment *)
Definition A_TR_SAVES : Z := 104.              (** the 13 saves at [SPE - 104, SPE) (target_run+0x8 .. +0x38) *)
Definition A_TR_FKC : Z := 5.                  (** the fake frame's class: __asan_stack_malloc_5 (target_run+0x7c) *)
Definition A_TR_FKN : Z := 1568.               (** its request (`li a0,1568` at target_run+0x78) *)
Definition A_TR_MAGIC : Z := 1102416563.       (** the frame header's magic (lui / addw at target_run+0xb4 / +0xcc) *)
Definition A_TR_DESC : Z := AddrA.a_target_run_3.  (** the frame descriptor string (auipc + add at target_run+0xb8 / +0xd0):
                                                       "15 32 8 6 dlen.i .." *)
Definition A_TR_LOC : Z := 32.                 (** F + 32: the arms' 13 locals, up to F + 480 *)
Definition A_TR_V : Z := 480.                  (** F + 480: V (648 bytes; ArmStmtA.A_V_OFF; `add s10,s9,480` at target_run+0x390) *)
Definition A_TR_LINE : Z := 1264.              (** F + 1264: the 240-byte line buffer (slot 400) *)
Definition A_TR_SLOT_FR : Z := 560.            (** s1 + 560: the fake frame's base, for the epilogue (`sd s9,560(s1)` at target_run+0xb0) *)
Definition A_TR_SLOT_SM : Z := 56.             (** s1 + 56: __asan_stack_malloc_5's result (`sd s5,56(s1)` at target_run+0x348) *)
Definition A_FNV_PRIME : Z := 1099511628211.   (** = 2^40 + 435, slot 528 *)
(** the FNV-64 offset basis, V.digest's start; slot 536 (`ld a1,..` at target_run+0x44c from A_FNV_BASIS_A) *)
Definition A_FNV_BASIS : Z := 1469598103934665603.
Definition A_RNG_XOR_A : Z := AddrA.a_target_run_4.   (** the seed constant's rodata word (`ld a0,-1244(a1)` at target_run+0x2e0) *)
Definition A_FNV_BASIS_A : Z := AddrA.a_target_run_5. (** the basis' rodata word (= AddrA.a_dsl_report_2, the same word) *)
Definition A_OP_TABLE : Z := AddrA.a_target_run_6.    (** 35 words (the `jr a0` at target_run+0x8e8; index = raw mod 28): words
                                                           0 .. 27 = ArmStmtA.A_ARM_ENTRY k *)
Definition A_VOP_TABLE : Z := AddrA.a_target_run_7.   (** 7 words (the `jr a0` at target_run+0xac8): the VOP sub-arms *)
(** the inlined dsl_zalloc's live-cap constants, unsigned (lui / addw at target_run+0x410 .. +0x484): `live + ZCAP_sz <u
    ZCAP_CMP` says live + sz + 16 > 4 MiB. r2 slots: 288 (4010), 296 (2010), 440 (8010), 264 (80); the bound at 512 *)
Definition A_ZCAP_4010 : Z := 18446744073709551616 - 4177905.   Definition A_ZCAP_2010 : Z := 18446744073709551616 - 4186097.
Definition A_ZCAP_8010 : Z := 18446744073709551616 - 4161521.   Definition A_ZCAP_80 : Z := 18446744073709551616 - 4194177.
Definition A_ZCAP_CMP : Z := 18446744073709551616 - 4194305.
(** the four base pointers the prologue keeps for the scratch statics' stores (auipc at target_run+0x514, +0x51c,
    +0x524, +0x52c; slots 488, 472, 464, 448). r2: the stores use POSITIVE offsets (`sd s2,4(a1)` at target_run+0x668,
    `sd s2,28(a1)` at +0x6f8, `sd s2,52(a1)` at +0x790, `sd s2,76(a2)` at +0x824) *)
Definition A_SCI_BASE : Z := AddrA.p_target_run__514.  Definition A_SCO_BASE : Z := AddrA.p_target_run__51c.
Definition A_SCD_BASE : Z := AddrA.p_target_run__524.  Definition A_SCW_BASE : Z := AddrA.p_target_run__52c.
Lemma sc_bases : A_SCI_BASE + 4 = AddrA.d_sc_in /\ A_SCO_BASE + 28 = AddrA.d_sc_out
                 /\ A_SCD_BASE + 52 = AddrA.d_sc_dict /\ A_SCW_BASE + 76 = AddrA.d_sc_win.
Proof. vm_compute. repeat split. Qed.
(** the two flag statics the prologue reaches the same way: dsl_alloc_armed through the auipc at target_run+0x37c
    (`lbu a3,252(a0)` at +0x380), fa_ready through the base kept at 184(s1), the auipc at target_run+0x394
    (`sb a0,260(a3)` at +0x3b0) *)
Definition A_ARMED_BASE : Z := AddrA.p_target_run__37c.  Definition A_FAR_BASE : Z := AddrA.p_target_run__394.
Lemma flag_bases : A_ARMED_BASE + 252 = AddrA.d_dsl_alloc_armed /\ A_FAR_BASE + 260 = AddrA.d_fa_ready.
Proof. vm_compute. repeat split. Qed.

(** ** The real frame's base: s1 = (SPE - 704) & -32 *)
Definition tr_s1 (SPE : Z) : Z := Z.land (SPE - A_TR_REAL) (-32).

Lemma tr_s1_cases : forall SPE, 704 <= SPE -> SPE mod 16 = 0 ->
  (tr_s1 SPE = SPE - 704 \/ tr_s1 SPE = SPE - 720) /\ tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold tr_s1, A_TR_REAL.
  assert (E : Z.land (SPE - 704) (-32) = (SPE - 704) - (SPE - 704) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 704) mod 32 = 0 \/ (SPE - 704) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.

(** the top of the real frame as the arm contract names it (way (A): ArmStmtA's ac_sp F = ac_s1 F + 704): the entry
    sp, or 16 below it *)
Lemma tr_s1_top : forall SPE, 704 <= SPE -> SPE mod 16 = 0 ->
  tr_s1 SPE + A_TR_REAL = SPE \/ tr_s1 SPE + A_TR_REAL = SPE - 16.
Proof. intros SPE H1 H2. destruct (tr_s1_cases SPE H1 H2) as [[E|E] _]; unfold A_TR_REAL; rewrite E; [left|right]; lia. Qed.

(** dsl_serialize's S at s1 + 568: h, n, truncated (int) (`add a3,s1,568` at target_run+0x9f8). The word at 568 is
    also the arms' out slot *)
Definition serA_cells (h n t : Z) : list cell := [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)].

(** ** The fake frame *)
(** its header, as the prologue writes it (target_run+0xd8 .. +0xe0): magic, descriptor, target_run's pc *)
Definition fkhdr_cells : list cell :=
  [C8 (Z_to_bv 64 A_TR_MAGIC); C8 (Z_to_bv 64 A_TR_DESC); C8 (Z_to_bv 64 A_TARGET_RUN)].
(** its shadow outside the arms' window once the prologue is done (target_run+0xf0 .. +0x2d8): the left redzone f1 x4
    at + 0; from + 141 the middle redzone f2 x17, the line buffer f8 x30 (out of scope until used), the right redzone
    f3 x8. Between them: the locals' 56 bytes (ArmStmtA.A_FKLOC_SHPAT, at + 4) and V's 81 zero bytes (at + 60:
    __asan_set_shadow_f8 at target_run+0x1ec, then __asan_set_shadow_00 at +0x2d8) *)
Definition fksh_hd_bytes : list Z := repeat 0xf1 4.
Definition fksh_tl_bytes : list Z := repeat 0xf2 17 ++ repeat 0xf8 30 ++ repeat 0xf3 8.
Definition A_FKSH_TL : Z := 141.
Lemma fksh_tl_bytes_length : length fksh_tl_bytes = 55%nat. Proof. reflexivity. Qed.
Definition fksh_hd_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) fksh_hd_bytes.
Definition fksh_tl_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) fksh_tl_bytes.

(** ** Recasts on the ASan image (PSpFrame's, at DAImg.psegs) *)
Lemma rw_cells_cb_wordsA : forall m A pre k junk post,
  rw_cells psegs m A (pre ++ CB (8 * k) junk :: post) ->
  rw_cells psegs m A (pre ++ zcells (zjunks k junk) ++ post).
Proof.
  intros m A pre k junk post H.
  assert (L : length junk = (8 * k)%nat).
  { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [W _]]. exact W. }
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; [apply zcells_wf| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite zcells_bytes_junks by exact L. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. rewrite zcells_size, zjunks_length. lia.
Qed.

(** the repeat head's memset(&V.pc, 0, 632) (target_run+0x554) as the structured zero record (PSpFrame.vzero_recast at
    DAImg.psegs) *)
Lemma vzero_recastA : forall m A j0,
  rw_cells psegs m A [CB 16 j0; CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  VAT psegs m A (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytes by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8 (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8 (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.
