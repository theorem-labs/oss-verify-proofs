(* ZL2W/UB_rt_entry_plan.v: LLVMFuzzerTestOneInput.plan's statements for zlib-compress_roundtrip_full_fuzzer-repro-asanubsan, written by a STATEMENT unit from the frozen plain file U_rt_entry_plan.v (md5                                 ).
   Segment statements.
           (        G3,           ): PORTED to the v6 harness (the release build; LLVMFuzzerTestOneInput changed: the
   file-mode pass).  Every program point is written as symbol + offset of the v6 asan-ubsan build (ZL2W/RtSymsB,
   generated from the unstripped ELF; [symaddr] elaborates to the number).  What the v6 code forces, segment by
   segment, and nothing else: the ASan frame is 1568 bytes (196 shadow bytes; __asan_stack_malloc_5 / _free_5), the
   plan sits at FB + 1072 (was + 896), the save area's spill slots hold the v6 frame addresses (slot 56 the
   fake-stack frame or 0), and the registers: FB in s11, the shadow offset SHB in s7, size / data in s8 / s9; in the
   step loops s4 = the step's flush cell, s5 = steps left, s6 = 205, s8 / s9 = the table and its complement. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA RtKitA2 U_rt_u16 U_rt_u16c U_rt_piece U_run_init U_inflate_call U_cells_conv U_deflate_step U_rt_entry_plan UU_rt_cur UA_rt_u16 UB_rt_cur UB_rt_alloc UB_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtSymsB.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** sd of x0 stores the literal 0: its bytes are Z_to_le_bytes 8 0, which mem_after_store cannot read as a cell
    (cell_of_bytes wants le8 v).  This lemma turns them into le8 (wz 0) before mem_after_store. *)
Lemma lfb_z8 : Z_to_le_bytes 8 0 = le8 (Z_to_bv 64 0).
Proof. exact (store_bytes_8' (Z_to_bv 64 0)). Qed.

(** Program points of the v6 build: the returns after each call of LLVMFuzzerTestOneInput.plan, and the callees. *)
Definition lfb_ret_f : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x74).   (* after jal __asan_stack_malloc_5 *)
Definition lfb_ret_sd : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x534).  (* after jal rt_settings_decode *)
Definition lfb_ret_u1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x53c).  (* after rt_u8 for the mode byte *)
Definition lfb_ret_u2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x558).  (* after rt_u8 for the nd byte *)
Definition lfb_ret_d1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x598).  (* after the deflate steps' first rt_piece *)
Definition lfb_ret_d2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x5a8).  (* after the deflate steps' second rt_piece *)
Definition lfb_ret_u3 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x5b4).  (* after rt_u8 for a deflate step's flush byte *)
Definition lfb_ret_u4 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x618).  (* after rt_u8 for the ni byte *)
Definition lfb_ret_i1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x64c).  (* after the inflate steps' first rt_piece *)
Definition lfb_ret_i2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x65c).  (* after the inflate steps' second rt_piece *)
Definition lfb_ret_u5 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x668).  (* after rt_u8 for an inflate step's flush byte *)
Definition lfb_ret_tk : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x6d4).  (* after rt_take; also the mode dispatch *)
Definition lfb_ret_cb : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x74c).  (* after jal compressBound *)
Definition lfb_ret_ri : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x8c4).  (* after the whole-file mode's jal run_init *)
Definition lfb_ret_mc1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x700). (* after the first jal memchr *)
Definition lfb_ret_ff : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc1c).  (* after jal __asan_stack_free_5 *)
Definition lfb_ret_rf : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc2c).  (* after jal __asan_set_shadow_00 *)
Definition lfb_fake_alloc : Z := symaddr (RtSymsB.s___asan_stack_malloc_5 + 0x0).
Definition lfb_fake_free : Z := symaddr (RtSymsB.s___asan_stack_free_5 + 0x0).   (* release of the fake-stack frame *)
Definition lfb_real_free : Z := symaddr (RtSymsB.s___asan_set_shadow_00 + 0x0).  (* release of the real-stack frame: clears its 196 shadow bytes *)
Definition lfb_cbound : Z := symaddr (RtSymsB.s_compressBound + 0x0).
Definition lfb_memchr : Z := symaddr (RtSymsB.s___wrap_memchr + 0x0).
Definition lfb_run_init : Z := symaddr (RtSymsB.s_run_init + 0x0).
Definition lfb_empty : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput_empty + 0x0).  (* the static the harness reads when data is NULL *)
Definition lfb_dtab : Z := symaddr (RtSymsB.s_rt_deflate_flush_f + 0x0).   (* dflush_of's table *)
Definition lfb_itab : Z := symaddr (RtSymsB.s_rt_inflate_flush_f + 0x0).   (* iflush_of's table *)
Definition lfb_got_flag : Z := symaddr (RtSymsB.sec_got + 0xb8).          (* GOT cell: address of ASan's use-after-return flag *)
Definition lfb_desc : Z := symaddr (RtSymsB.sec_rodata + 0xf6d2).          (* the frame's description string *)

(** The 196 shadow bytes of the 1568-byte frame: after the poisoning (entry), at the release (the streaming exit),
    and as the whole-file branch with more than 2^28 bytes leaves them. *)
Definition lfb_sh1 : list byte := map (Z_to_bv 8) [241; 241; 241; 241; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 242; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 242; 242; 242; 242; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 243; 243; 243; 243; 243; 243; 243; 243].
Definition lfb_sh_df0 : list byte := map (Z_to_bv 8) [241; 241; 241; 241; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 242; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 242; 242; 242; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 243; 243; 243; 243; 243; 243; 243; 243].
Definition lfb_sh_dwb : list byte := map (Z_to_bv 8) [241; 241; 241; 241; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 242; 242; 242; 242; 242; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 248; 242; 242; 242; 242; 242; 242; 242; 242; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 243; 243; 243; 243; 243; 243; 243; 243].

Definition lfb_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the cursor the harness starts from: data, or the empty static when data is NULL (then size counts as 0) *)
Definition lfb_p0 (D : Z) : Z := if D =? 0 then lfb_empty else D.
Definition lfb_n0 (D SZ : Z) : Z := if D =? 0 then 0 else SZ.

(** the frame: the fake-stack frame FK when ASan's allocation returned one, else carved on the stack (1568 bytes,
    32-aligned, below S1); the stack pointer is the frame on the real arm, S1 on the fake arm *)
Definition lfb_fb (FK S1 : Z) : Z := if FK =? 0 then Z.land (S1 - 1568) (-32) else FK.
Definition lfb_sp (FK S1 : Z) : Z := if FK =? 0 then Z.land (S1 - 1568) (-32) else S1.

(** the spill slots at s1 + 24 .. s1 + 152 after the prologue: 24 / 32 / 40 / 48 / 80 / 88 / 120 hold frame addresses,
    56 the fake-stack frame (or 0), 136 / 144 the cursor (ptr, len) *)
Definition lfb_loc (FB FK p n : Z) (j64 j96 j128 : list byte) : list cell :=
  [C8 (wz (FB + 688)); C8 (wz (FB + 528)); C8 (wz (FB + 480)); C8 (wz (FB + 416)); C8 (wz FK); CB 16 j64;
   C8 (wz (FB + 32)); C8 (wz (FB + 1072)); CB 24 j96; C8 (wz FB); CB 8 j128; C8 (wz p); C8 (wz n)].

(** the mode byte and the nd byte as the harness reads them *)
Definition lfb_fm (b : Z) : Z := Z.land b 1.
Definition lfb_fl (b : Z) : Z := Z.land (Z.shiftr b 1) 1.
Definition lfb_n8 (b : Z) : Z := Z.land b 7 + 1.
(** dflush_of's table read: [0; 1; 2; 3; 5] at b mod 5 *)
Definition lfb_dfl (b : Z) : Z := nth (Z.to_nat (b mod 5)) [0; 1; 2; 3; 5] 0.
(** iflush_of's table read: [0; 2; 5; 6; 4] at b mod 5 *)
Definition lfb_ifl (b : Z) : Z := nth (Z.to_nat (b mod 5)) [0; 2; 5; 6; 4] 0.

(** The state every walk after the prologue starts from: the carved frame (SP0 = the caller's sp, S1 = the aligned
    sp after the save area, FB = the 1568-byte frame, FK = the fake-stack frame or 0, SP = the stack pointer), the
    stack below SP owned, the shadow offset's cells, the cursor's and the take-out slot's shadow granules zero,
    the frame's 196 shadow bytes clear of everything else.  Sanitizer premises: ASan's use-after-return flag is set
    (the fake-stack arm FK <> 0 or the real fallback FK = 0 are both allowed). *)
Definition lfb_ctx (m : mem) (lo SP0 S1 FB FK SP : Z) : Prop :=
  0 < SP0 /\ SP0 <= 2 ^ 64 /\ SP0 mod 16 = 0 /\ S1 = Z.land (SP0 - 256) (-32) /\ 0 <= FK < 2 ^ 64 /\
  (FK = 0 -> FB = Z.land (S1 - 1568) (-32) /\ SP = FB) /\
  (FK <> 0 -> FB = FK /\ SP = S1 /\ FB mod 32 = 0 /\ (FB + 1568 <= lo \/ SP0 <= FB)) /\
  stk psegs m lo SP /\ lo <= SP - 64 /\ rtb_shadow_dyn + 8 <= lo /\
  shad FB + 196 <= lo /\ shad (S1 + 128) + 3 <= lo /\
  (shad FB + 196 <= shad (S1 + 128) \/ shad (S1 + 128) + 3 <= shad FB) /\
  UB_rt_cur.rtb_shadow_cells m /\ zshR psegs m (S1 + 128) 3 /\ mem_inv psegs m.

(** Segment 1: entry to jal __asan_stack_malloc_5 (ASan's fake-stack allocation, a0 = 1568; the use-after-return flag
    is read from the runtime's cell and is a premise: set).  The save area is carved (addi sp,-256: zero at 0, the
    callee-saved registers at 152 .. 248), sp is aligned down to 32 (s1 = sp), size / data go to s8 / s9, the shadow
    offset is read through the GOT (s7). *)
Definition lfb_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ S1 FA : Z),
    stk psegs m lo (bv_unsigned sp) -> bv_unsigned sp mod 16 = 0 -> 272 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 64 ->
    lo <= bv_unsigned sp - 272 -> S1 = Z.land (bv_unsigned sp - 256) (-32) ->
    0 <= D < 2 ^ 64 -> 0 <= SZ < 2 ^ 64 -> rtb_shadow_dyn + 8 <= lo ->
    UB_rt_cur.rtb_shadow_cells m ->
    ro_cells psegs m lfb_got_flag [C8 (wz FA)] -> ro_cells psegs m FA [C4 (wz 1)] -> 0 <= FA -> FA + 4 <= 2 ^ 64 ->
    (FA + 4 <= lo \/ bv_unsigned sp <= FA) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_f) (wz S1) gp tp t0 t1 t2 (wz (bv_unsigned sp)) (wz S1) (wz 1568)
                               (wz rtb_shadow_dyn) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D) s10
                               s11 t3 t4 t5 t6)
                          F (wz lfb_fake_alloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 256)
                      ([C8 (wz 0); CB 144 jk] ++ lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 /\ stk psegs m' lo S1
                 /\ munch [(bv_unsigned sp - 256, bv_unsigned sp)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rtb_entry_entry) fc None m (seg_rom psegs)).

Lemma lfb_land32 : forall x, Z.land x (-32) = 32 * (x / 32).
Proof.
  intros x. change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32. lia.
Qed.

Lemma lfb_land64 : forall x, 0 <= x -> x < 2 ^ 64 -> Z.land x 18446744073709551584 = Z.land x (-32).
Proof.
  intros x H0 H1. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases n 64) as [Hl|Hg].
  - assert (E : Z.testbit 18446744073709551584 n = Z.testbit (-32) n).
    { change 18446744073709551584 with (-32 mod 2 ^ 64). rewrite Z.mod_pow2_bits_low by lia. reflexivity. }
    rewrite E. reflexivity.
  - assert (Hx : Z.testbit x n = false).
    { destruct (Z.eq_dec x 0) as [->|Hne].
      - apply Z.bits_0.
      - apply Z.bits_above_log2; [lia|].
        assert (Hlog : Z.log2 x < 64) by (apply (Z.log2_lt_pow2 x 64); lia). lia. }
    rewrite Hx. reflexivity.
Qed.

Lemma lfb_stk_low : forall m lo hi h, stk psegs m lo hi -> h <= hi -> stk psegs m lo h.
Proof.
  intros m lo hi h Hs Hh. destruct (Z.le_gt_cases lo h) as [L|L].
  - exact (proj1 (stk_split psegs m lo h hi Hs ltac:(lia))).
  - destruct Hs as (H0 & H1 & _). split; [exact H0|]. split; [lia|]. intros a Ha. exfalso. lia.
Qed.

(** plain arithmetic facts of lfb_ctx: the frame lies below S1 or above the save area *)
Lemma lfb_ctx_dj : forall m lo SP0 S1 FB FK SP, lfb_ctx m lo SP0 S1 FB FK SP ->
  0 <= lo /\ lo + 64 <= SP /\ S1 + 256 <= SP0 /\ SP0 <= 2 ^ 64 /\ 0 <= FB /\ FB mod 32 = 0 /\
  (FB + 1568 <= S1 \/ S1 + 256 <= FB) /\ (FK = 0 -> SP = FB) /\ (FK <> 0 -> SP = S1 /\ FB = FK) /\
  lo <= S1 /\ 0 <= S1.
Proof.
  intros m lo SP0 S1 FB FK SP C. unfold lfb_ctx in C.
  destruct C as (H0 & H1 & H2 & HS1 & HFK & HF0 & HF1 & HST & HLO & _).
  destruct HST as (HL0 & HL1 & _). rewrite lfb_land32 in HS1.
  destruct (Z.eq_dec FK 0) as [E|E].
  - destruct (HF0 E) as [HFB HSP]. rewrite lfb_land32 in HFB. subst SP.
    Z.div_mod_to_equations. lia.
  - destruct (HF1 E) as (HFB & HSP & HM & HD). subst SP. Z.div_mod_to_equations.
    lia.
Qed.

Lemma lfb_not : forall x, wz (Z.lxor (x mod 18446744073709551616) 18446744073709551615) = wz (-1 - x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change 18446744073709551615 with (Z.ones 64).
  assert (E : Z.lxor (x mod 18446744073709551616) (Z.ones 64) = Z.land (Z.lnot (x mod 18446744073709551616)) (Z.ones 64)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64) as [Hl|Hg].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit (x mod 18446744073709551616) n); reflexivity.
    - rewrite Z.ones_spec_high by lia. change 18446744073709551616 with (2 ^ 64).
      rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite E, Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. rewrite Z.mod_mod by lia.
  rewrite Z.lnot_eq_pred_opp.
  match goal with |- ?L mod 18446744073709551616 = _ =>
    replace L with ((-1 - x) + (x / 18446744073709551616) * 18446744073709551616)
      by (pose proof (Z.div_mod x 18446744073709551616 ltac:(lia)); lia) end.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

(* the stepper computes not(table) as the unsigned literal 2^64 - 1 - table: name it -1 - table *)
Lemma lfb_dtab_not : wz (symaddr (18446744073709551615 - RtSymsB.s_rt_deflate_flush_f)) = wz (-1 - lfb_dtab).
Proof. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold lfb_dtab. vm_compute. reflexivity. Qed.
Lemma lfb_itab_not : wz (symaddr (18446744073709551615 - RtSymsB.s_rt_inflate_flush_f)) = wz (-1 - lfb_itab).
Proof. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold lfb_itab. vm_compute. reflexivity. Qed.

Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Theorem lfb_s1_proof : lfb_s1_stmt.
Proof.
  unfold lfb_s1_stmt, lfb_ret_f, lfb_fake_alloc, lfb_saved. intros until FA.
  intros ST SP16 SP272 SP2 LO SP1 DD DS SH CS GOT FLAG FA0 FA1 DJ MI.
  subst S1.
  assert (GOTD : lfb_got_flag + 8 <= lo) by (unfold lfb_got_flag; unfold rtb_shadow_dyn in SH; lia).
  assert (GOTS : rtb_got_shadow + 8 <= lo) by (unfold rtb_got_shadow; unfold rtb_shadow_dyn in SH; lia).
  unfold rtb_got_shadow in GOTS.
  unfold UB_rt_cur.rtb_shadow_cells in CS. destruct CS as [CSG CSD]. unfold rtb_got_shadow in CSG.
  pose proof (munch_refl [(bv_unsigned sp - 256, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  carve_frame 256%nat ST.
  do 1 zstep.
  split_for_access FR psegs m (bv_unsigned sp + -256) [CB 256 junk] 0%nat 8%nat.
  step. rewrite lfb_z8. mem_after_store.
  do 19 zstep.
  unfold lfb_got_flag in GOT.
  repeat zstep.
  replace (bv_eqb (sx32 (wz 1)) (wz 0)) with false by (vm_compute; reflexivity).
  do 2 zstep.
  try replace (sx32 (wz 1)) with (wz 1) by (vm_compute; reflexivity).
  apply evt_done. eexists (firstn 144 (skipn 8 junk)). eexists. split; [rewrite lfb_land64 by lia; reflexivity|].
  repeat rewrite List.firstn_firstn in FR. cbn [Nat.min] in FR.
  split.
  1:{ first [exact FR | eassumption | fail "S1"]. }
  split.
  1:{ refine (lfb_stk_low m1 lo (bv_unsigned sp + -256) _ ST _); rewrite lfb_land32; lia. }
  split.
  1:{ first [eassumption | fail "S3"]. }
  split.
  1:{ first [eassumption | fail "S4"]. }
  first [eassumption | fail "S5"].
Qed.

(** Segment 2b (fake-stack arm): jal __asan_stack_malloc_5 returned a frame FK <> 0 (a0 = FK: 32-aligned, 1568 writable
    bytes), so s11 = FK and no       loop.  The frame's redzones are poisoned through the shadow (its 196 shadow bytes
    become [lfb_sh1]), the magic / description / function words are stored at its base, the spill slots at s1 + 24 ..
    152 are filled (slot 56 takes FK) and the cursor is set to (data, size) with data = NULL read as the empty static;
    on to rt_settings_decode(&cur, &plan), the plan at FK + 1072. *)
Definition lfb_s2b_stmt : Prop :=
  forall (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FK D SZ : Z) (js jl jf : list byte),
    0 < FK < 2 ^ 64 ->
    FK mod 32 = 0 ->
    FK + 1568 <= lo \/ SP0 <= FK ->
    lo <= S1 - 64 ->
    shad FK + 196 <= FK \/ FK + 1568 <= shad FK ->
    rw_cells psegs m FK [CB 1568 jf] ->
    SP0 mod 16 = 0 ->
    S1 = Z.land (SP0 - 256) (-32) ->
    272 <= SP0 ->
    SP0 <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    stk psegs m lo S1 ->
    rtb_shadow_dyn + 8 <= lo ->
    shad FK + 196 <= lo ->
    rw_cells psegs m (shad FK) [CB 196 js] ->
    rw_cells psegs m (S1 + 24) [CB 128 jl] ->
    UB_rt_cur.rtb_shadow_cells m -> mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk j64 j96 j128 : list byte) (a2' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_sd) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FK + 1072))
                               a2' (wz rtb_entry_entry) a4' (wz FK) a6 a7 (wz (FK + 512)) (wz (shad FK)) s4 s5 s6 (wz SHB)
                               (wz SZ) (wz (lfb_p0 D)) (wz (FK + 448)) (wz FK) t3 t4 t5 t6)
                          F (wz rtb_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' FK [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
                 /\ rw_cells psegs m' (shad FK) [CB 196 lfb_sh1]
                 /\ rw_cells psegs m' (S1 + 24) (lfb_loc FK FK (lfb_p0 D) (lfb_n0 D SZ) j64 j96 j128)
                 /\ stk psegs m' lo S1
                 /\ munch [(FK, FK + 1568); (S1 + 24, S1 + 152); (shad FK, shad FK + 196)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR (wz lfb_ret_f) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz FK) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D) s10 s11 t3 t4 t5 t6)
          F (wz lfb_ret_f) fc None m (seg_rom psegs)).

Lemma lfb_le1 : forall x, le1 (Z_to_bv 64 x) = [Z_to_bv 8 x].
Proof.
  intros x. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite ?Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 8) with 256.
  Z.div_mod_to_equations. lia.
Qed.
Ltac lfb_fix_sb :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz ?v))) _) =>
      let E := fresh "E1" in
      assert (E : le1 (wz v) = [Z_to_bv 8 v]) by exact (lfb_le1 v);
      rewrite E; clear E; let bx := fresh "bx" in let Ebx := fresh "Ebx" in remember (Z_to_bv 8 v) as bx eqn:Ebx; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 (bv_unsigned (bv_extract 0 8 (wz ?v))))) _) =>
      let E := fresh "E1" in
      assert (E : Z_to_le_bytes 1 (bv_unsigned (bv_extract 0 8 (wz v))) = [Z_to_bv 8 v]) by (vm_compute; reflexivity);
      rewrite E; clear E; let bx := fresh "bx" in let Ebx := fresh "Ebx" in remember (Z_to_bv 8 v) as bx eqn:Ebx; mem_after_store
  end.
Lemma lfb_shr3 : forall x, 0 <= x -> Z.shiftr x 3 = x / 8.
Proof. intros x H. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Ltac lfb_zsb := UB_rt_cur.zsl; try rewrite (lfb_shr3 _ ltac:(lia)); try lfb_fix_sb.
Ltac lfb_to_sd :=
  let v := eval vm_compute in rtb_settings_decode_entry in
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 v) _ _ _ _) => fail | _ => lfb_zsb end).
Ltac lfb_need := first [ eassumption
  | (lazymatch goal with
     | |- rw_cells _ _ ?a ?c => idtac "NEED" c
     | |- ?G => idtac "NEEDG" end); fail ].

Lemma lfb_cb_c1 : forall m A n js, length js = n ->
  (rw_cells psegs m A [CB n js] <-> rw_cells psegs m A (map C1 js)).
Proof.
  intros m A n js Hl. subst n.
  assert (B : cells_bytes (map C1 js) = js) by (induction js as [|b js IH]; [reflexivity|]; cbn [map cells_bytes cbytes]; rewrite IH; reflexivity).
  assert (Z' : cells_size (map C1 js) = length js) by (clear B; induction js as [|b js IH]; [reflexivity|]; cbn [map cells_size csize length]; rewrite IH; reflexivity).
  assert (W : cells_wf (map C1 js)) by (clear B Z'; induction js as [|b js IH]; [exact I|]; cbn [map cells_wf cell_wf]; split; [exact I|exact IH]).
  unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize]. rewrite B, Z'. rewrite ?Nat.add_0_r, ?app_nil_r. assert (RF : length js = length js) by reflexivity. tauto.
Qed.

Ltac lfb_shad_fin :=
  lazymatch goal with |- rw_cells _ ?mm ?A [CB 196 lfb_sh1] =>
    apply (proj2 (lfb_cb_c1 mm A 196 lfb_sh1 eq_refl));
    match goal with H : rw_cells _ mm _ ?h |- _ =>
      lazymatch h with C1 _ :: _ => replace (map C1 lfb_sh1) with h; [exact H|] end end end;
  repeat match goal with E : ?x = Z_to_bv 8 _ |- _ => is_var x; subst x end;
  unfold lfb_sh1; cbn [map];
  repeat (apply f_equal2; [apply f_equal; apply bv_eq; vm_compute; reflexivity|]);
  reflexivity.

Ltac lfb_dz D KB :=
  first [assert (DZ : D = 0) by (rewrite ?unsigned_lit in KB by lia; lia) | assert (DZ : D <> 0) by (rewrite ?unsigned_lit in KB by lia; lia)].

Theorem lfb_s2b_proof : lfb_s2b_stmt.
Proof.
  unfold lfb_s2b_stmt, lfb_ret_f, lfb_ret_sd, rtb_settings_decode_entry, lfb_p0, lfb_n0, lfb_loc, lfb_desc, rtb_entry_entry.
  intros until jf.
  intros FK0 FK32 FKD LOS1 SHD FR SP16 ES1 SP272 SP2 RD RSZ ST LOG SHL SHC SPL CS MI.
  assert (S1A : S1 + 256 <= SP0 /\ 0 <= S1) by (rewrite lfb_land32 in ES1; destruct ST as (? & ? & _); Z.div_mod_to_equations; lia).
  assert (DJF : FK + 1568 <= S1 \/ S1 + 256 <= FK) by lia.
  pose proof (munch_refl [(FK, FK + 1568); (S1 + 24, S1 + 152); (shad FK, shad FK + 196)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LJ : length js = 196%nat).
  { destruct SHC as [[W _] _]. cbn in W. lia. }
  apply (proj1 (lfb_cb_c1 _ _ _ _ LJ)) in SHC.
  do 196 (destruct js as [|?b js]; [discriminate LJ|]).
  destruct js as [|?x ?y]; [|exfalso; cbn in LJ; lia].
  cbn [map] in SHC.
  do 4 zstep. if_cases KA; zify_cond KA; [|rewrite ?unsigned_lit in KA by lia; exfalso; lia].
  unfold shad in *.
  assert (ESH : Z.shiftr FK 3 = FK / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  try rewrite ESH in *. unfold SHB in *.
  assert (ZS1 : zsep FK 1568 (FK/8+2147450880) 196) by (unfold zsep; lia).
  assert (ZS2 : zsep (S1+24) 128 (FK/8+2147450880) 196) by (unfold zsep; lia).
  repeat UB_rt_cur.zsl.
  try rewrite ESH.
  repeat lfb_zsb.
  if_cases KB; zify_cond KB.
  all: lfb_to_sd.
  all: lfb_dz D KB.
  all: first [rewrite (proj2 (Z.eqb_eq D 0) DZ) | rewrite (proj2 (Z.eqb_neq D 0) DZ)].
  all: first [ assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = SZ)
                  by (assert (D <> 0) by exact DZ; replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with (Z.ones 64)
                        by (rewrite (proj2 (Z.ltb_ge D 1)) by lia; reflexivity);
                      rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia)
              | assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = 0)
                  by (replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with 0
                        by (rewrite (proj2 (Z.ltb_lt D 1)) by lia; reflexivity); apply Z.land_0_l) ].
  all: rewrite EN in *; try unfold lfb_empty.
  all: apply evt_done; do 7 eexists.
  all: split; [first [reflexivity | match goal with |- ?G => fail 1 "REFL" end]|].
  all: split; [lfb_need|].
  all: split; [first [lfb_shad_fin | lfb_need]|].
  all: split; [lfb_need|].
  all: split; [lfb_need|].
  all: split; [first [ eassumption | (replace (FK / 8 + 2147451076) with (FK / 8 + 2147450880 + 196) by lia; eassumption)
                       | (match goal with H : munch ?l ?m00 ?mm |- munch ?l2 ?m00 ?mm => replace l2 with l; [exact H|]; cbn; repeat f_equal; lia end)
                       | lfb_need ]|].
  all: split; [lfb_need|lfb_need].
Qed.

(** Segment 2a (real-stack arm): jal __asan_stack_malloc_5 returned 0: the 4096-byte       loop (one zero store at
    s1 - 4096) carves the frame FB = (s1 - 1568) & -32 on the stack and sp = FB; the rest as in segment 2b. *)
Definition lfb_s2a_stmt : Prop :=
  forall (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB D SZ : Z) (js jl : list byte),
    S1 <= 2 ^ 63 ->
    FB = Z.land (S1 - 1568) (-32) ->
    lo <= S1 - 4096 ->
    SP0 mod 16 = 0 ->
    S1 = Z.land (SP0 - 256) (-32) ->
    272 <= SP0 ->
    SP0 <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    stk psegs m lo S1 ->
    rtb_shadow_dyn + 8 <= lo ->
    shad FB + 196 <= lo ->
    rw_cells psegs m (shad FB) [CB 196 js] ->
    rw_cells psegs m (S1 + 24) [CB 128 jl] ->
    UB_rt_cur.rtb_shadow_cells m -> mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk j64 j96 j128 : list byte) (a2' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_sd) (wz FB) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FB + 1072))
                               a2' (wz rtb_entry_entry) a4' (wz 0) a6 a7 (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB)
                               (wz SZ) (wz (lfb_p0 D)) (wz (FB + 448)) (wz FB) t3 t4 t5 t6)
                          F (wz rtb_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' FB [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
                 /\ rw_cells psegs m' (shad FB) [CB 196 lfb_sh1]
                 /\ rw_cells psegs m' (S1 + 24) (lfb_loc FB 0 (lfb_p0 D) (lfb_n0 D SZ) j64 j96 j128)
                 /\ stk psegs m' lo FB
                 /\ munch [(S1 - 4096, S1); (S1 + 24, S1 + 152); (shad FB, shad FB + 196)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR (wz lfb_ret_f) (wz S1) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz SZ) (wz D) s10 s11 t3 t4 t5 t6)
          F (wz lfb_ret_f) fc None m (seg_rom psegs)).

(** Segment 2z: rt_settings_decode returned; the mode byte is read: on to rt_u8(&cur) (a0 = the cursor, at s1 + 136). *)
Definition lfb_s2z_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfb_ret_u1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m (seg_rom psegs))
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_sd) fc None m (seg_rom psegs)).

Theorem lfb_s2z_proof : lfb_s2z_stmt.
Proof.
  unfold lfb_s2z_stmt, lfb_ret_sd, lfb_ret_u1, rtb_u8_entry. intros until SP. intros CX.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 3: rt_u8 returned the mode byte b0: file_mode = b0 & 1 and finish_last = (b0 >> 1) & 1 are stored (plan
    + 28 / + 32); the nd byte is read: on to rt_u8(&cur). *)
Definition lfb_s3_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (b0 : byte) (x0 x1 : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    rw_cells psegs m (FB + 1100) [C4 x0; C4 x1] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_u2) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (lfb_fm (bv_unsigned b0))) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FB + 1100) [C4 (wz (lfb_fm (bv_unsigned b0))); C4 (wz (lfb_fl (bv_unsigned b0)))]
                 /\ munch [(FB + 1100, FB + 1108)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b0)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u1) fc None m (seg_rom psegs)).

Lemma lfb_bit1 : forall x, 0 <= x < 256 ->
  Z.shiftr (Z.shiftl x 62 mod 18446744073709551616) 63 = Z.land (Z.shiftr x 1) 1.
Proof.
  intros x Hx.
  assert (HB : forallb (fun n => Z.eqb (Z.shiftr (Z.shiftl (Z.of_nat n) 62 mod 18446744073709551616) 63)
                                       (Z.land (Z.shiftr (Z.of_nat n) 1) 1)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in HB.
  specialize (HB (Z.to_nat x)). rewrite Z2Nat.id in HB by lia.
  apply Z.eqb_eq, HB, in_seq. lia.
Qed.

Theorem lfb_s3_proof : lfb_s3_stmt.
Proof.
  unfold lfb_s3_stmt, lfb_ret_u1, lfb_ret_u2, rtb_u8_entry, lfb_fm, lfb_fl. intros until x1. intros CX CL.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  pose proof (munch_refl [(FB + 1100, FB + 1108)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  pose proof (bv_unsigned_in_range 8 b0) as HB0; unfold bv_modulus in HB0; change (2 ^ Z.of_N 8) with 256 in HB0.
  rewrite lfb_bit1 in * by lia.
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 4l: rt_u8 returned the nd byte b: nd = (b & 7) + 1 is stored (plan + 36), the deflate steps' loop starts
    (k = 0: s5 = 8 left, s4 = &d[0].flush, the table in s8, its complement in s9, 205 in s6) and the spill slots 64 / 72
    take ~d and d; on to rt_piece(&cur, 65536). *)
Definition lfb_s4l_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (b : byte) (x64 x72 xnd : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    rw_cells psegs m (S1 + 64) [C8 x64; C8 x72] ->
    rw_cells psegs m (FB + 1108) [C4 xnd] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_d1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) (wz (-1 - (FB + 1120))) a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (FB + 1136)) (wz 8) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 64) [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))]
                 /\ rw_cells psegs m' (FB + 1108) [C4 (wz (lfb_n8 (bv_unsigned b)))]
                 /\ munch [(S1 + 64, S1 + 80); (FB + 1108, FB + 1112)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u2) fc None m (seg_rom psegs)).

Theorem lfb_s4l_proof : lfb_s4l_stmt.
Proof.
  unfold lfb_s4l_stmt, lfb_ret_u2, lfb_ret_d1, rtb_piece_entry, lfb_dtab, lfb_n8. intros until xnd. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros C64 CND.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  pose proof (munch_refl [(S1 + 64, S1 + 80); (FB + 1108, FB + 1112)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 16 zstep.
  rewrite ?lfb_not in *. rewrite ?lfb_dtab_not.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 4lz: the deflate steps' first rt_piece returned [V]: d[k].in = V (Q = s4 = &d[k].flush); on to the second rt_piece. *)
Definition lfb_s4lz_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (K Q V : Z) (xin : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= K <= 7 ->
    Q = FB + 1136 + 24 * K ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_d2) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_d1) fc None m (seg_rom psegs)).

Theorem lfb_s4lz_proof : lfb_s4lz_stmt.
Proof.
  unfold lfb_s4lz_stmt, lfb_ret_d1, lfb_ret_d2, rtb_piece_entry, lfb_dtab. intros until xin. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 4iz: the deflate steps' second rt_piece returned [V2]: d[k].out = V2; the flush byte is read: on to rt_u8(&cur). *)
Definition lfb_s4iz_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (K Q V2 : Z) (xout : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= K <= 7 ->
    Q = FB + 1136 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q + -8) [C8 xout] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_u3) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2)]
                 /\ munch [(Q + -8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V2) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_d2) fc None m (seg_rom psegs)).

Theorem lfb_s4iz_proof : lfb_s4iz_stmt.
Proof.
  unfold lfb_s4iz_stmt, lfb_ret_d2, lfb_ret_u3, rtb_u8_entry, lfb_dtab. intros until xout. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 4i1: rt_u8 returned the flush byte b with steps remaining (k < 7): d[k].flush = dflush_of b (the table read at
    dtab + 4 (b mod 5), checked by ASan: [acc], full or partial granule); the loop goes round to rt_piece(&cur, 65536). *)
Definition lfb_s4i1_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (K Q : Z) (b : byte) (xfl : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= K < 7 ->
    Q = FB + 1136 + 24 * K ->
    rw_cells psegs m Q [C4 xfl] ->
    acc psegs m (lfb_dtab + 4 * (bv_unsigned b mod 5)) 4 ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_d1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2' a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (Q + 24)) (wz (8 - (K + 1))) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lfb_dfl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u3) fc None m (seg_rom psegs)).

(** the image computes b mod 5 in 32-bit arithmetic, masks it to a byte and scales it by 4: name it 4 * (b mod 5) *)
Local Ltac lfb_idx b :=
  match goal with |- context [wz (Z.shiftl (Z.land ?e 255) 2)] =>
    let E := fresh "E" in
    assert (E : Z.shiftl (Z.land e 255) 2 = 4 * (bv_unsigned b mod 5));
    [ let HBR := fresh "HBR" in
      pose proof (bv_unsigned_in_range 8 b) as HBR; unfold bv_modulus in HBR;
      change (2 ^ Z.of_N 8) with 256 in HBR;
      generalize (bv_unsigned b) HBR; let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
      replace x with (Z.of_nat (Z.to_nat x)) by lia;
      let Hn := fresh "Hn" in assert (Hn : (Z.to_nat x < 256)%nat) by lia;
      generalize (Z.to_nat x) Hn; let n := fresh "n" in let Hn' := fresh "Hn" in intros n Hn';
      do 256 (destruct n as [|n]; [vm_compute; reflexivity|]); lia
    | rewrite E; clear E ]
  end.

Local Ltac lfb_case5 b :=
  let C := fresh "C" in
  assert (C : bv_unsigned b mod 5 = 0 \/ bv_unsigned b mod 5 = 1 \/ bv_unsigned b mod 5 = 2 \/
              bv_unsigned b mod 5 = 3 \/ bv_unsigned b mod 5 = 4)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 5); lia);
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C.

Local Ltac lfb_nth :=
  repeat match goal with |- context [nth (Z.to_nat ?c) ?l ?d] =>
    let v := eval vm_compute in (nth (Z.to_nat c) l d) in change (nth (Z.to_nat c) l d) with v end.

(** the table cell's shadow facts: the read at T + 4 (b mod 5) is 4-aligned, its shadow byte is the one of its last byte *)
Lemma lfb_tab_cell : forall (m : mem) T (b : byte), T mod 8 = 0 -> 0 <= T -> T + 24 < 2 ^ 64 ->
  acc psegs m (T + 4 * (bv_unsigned b mod 5)) 4 ->
  exists sb, ro_cells psegs m (Z.shiftr (T + 4 * (bv_unsigned b mod 5)) 3 + SHB) [C1 sb] /\
             sh_ok sb (T + 4 * (bv_unsigned b mod 5) + 3) /\
             0 <= T + 4 * (bv_unsigned b mod 5) /\ T + 4 * (bv_unsigned b mod 5) + 4 < 2 ^ 64 /\
             (T + 4 * (bv_unsigned b mod 5)) mod 4 = 0.
Proof.
  intros m T b H8 H0 H24 AC. pose proof (Z.mod_pos_bound (bv_unsigned b) 5 ltac:(lia)) as HB.
  destruct (acc_cell psegs m _ 4 3 AC ltac:(lia) ltac:(lia)) as (sb & SB & OK).
  exists sb.
  assert (ESH : Z.shiftr (T + 4 * (bv_unsigned b mod 5) + 3) 3 = Z.shiftr (T + 4 * (bv_unsigned b mod 5)) 3).
  { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. generalize (bv_unsigned b mod 5) HB. intros y Hy.
    Z.div_mod_to_equations. lia. }
  rewrite ESH in SB. split; [exact SB|]. split; [exact OK|]. split; [lia|]. split; [lia|].
  generalize (bv_unsigned b mod 5) HB. intros y Hy. Z.div_mod_to_equations. lia.
Qed.

Module LfbChk.
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

(** ASan's check of a 4-byte table read at p (LLVMFuzzerTestOneInput + 0x5d8 .. + 0x5e8, and the same code at + 0x68c
    .. + 0x69c): the shadow offset in s7; a1 / a2 clobbered *)
Definition lfb_tchk_stmt (pc0 pc1 : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
    0 <= p -> p + 4 < 2 ^ 64 -> p mod 4 = 0 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b (p + 3) ->
    evt psegs (fun ms' => exists a1' a2' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1' a2' a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz pc1) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc0) fc None m (seg_rom psegs)).

Definition tchk_d0 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x5d8).
Definition tchk_d1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x5e8).
Definition tchk_i0 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x68c).
Definition tchk_i1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x69c).

Lemma lfb_tchk_d : lfb_tchk_stmt tchk_d0 tchk_d1.
Proof.
  unfold tchk_d0, tchk_d1, lfb_tchk_stmt. intros until b. intros Hp Hp4 P4 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3 : (p + 3) mod 8 = p mod 8 + 3) by (Z.div_mod_to_equations; lia).
  UA_rt_u16.chk_lits OK SB.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia].
  all: zstep; zstep; zstep.
  all: if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite UA_rt_u16.signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.
Lemma lfb_tchk_i : lfb_tchk_stmt tchk_i0 tchk_i1.
Proof.
  unfold tchk_i0, tchk_i1, lfb_tchk_stmt. intros until b. intros Hp Hp4 P4 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3 : (p + 3) mod 8 = p mod 8 + 3) by (Z.div_mod_to_equations; lia).
  UA_rt_u16.chk_lits OK SB.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia].
  all: zstep; zstep; zstep.
  all: if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite UA_rt_u16.signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.
End LfbChk.

Ltac lfb_tab_cut chk :=
  eapply evt_cut; [ eapply chk; [eassumption | eassumption | eassumption | eassumption | eassumption] | ];
  intros ms' (a1' & a2' & ->).

Theorem lfb_s4i1_proof : lfb_s4i1_stmt.
Proof.
  unfold lfb_s4i1_stmt, lfb_ret_u3, lfb_ret_d1, rtb_piece_entry. intros until xfl. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros RK EQ CFL AC.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  destruct (lfb_tab_cell m lfb_dtab b ltac:(unfold lfb_dtab; reflexivity) ltac:(unfold lfb_dtab; lia) ltac:(unfold lfb_dtab; lia) AC) as (sb & SB & OK & T0 & T4 & T8).
  unfold lfb_dtab in *.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  lfb_idx b.
  UB_rt_cur.bad_br.
  zstep.
  pose proof LfbChk.lfb_tchk_d as TC. unfold LfbChk.tchk_d0, LfbChk.tchk_d1 in TC.
  lfb_tab_cut TC.
  unfold lfb_dfl. lfb_case5 b; lfb_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep; replace (8 - K + -1) with (8 - (K + 1)) by lia.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 4i2: rt_u8 returned the flush byte b of the last deflate step (k = 7): d[7].flush = dflush_of b; the loop ends and the ni
    byte is read: on to rt_u8(&cur). *)
Definition lfb_s4i2_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (Q : Z) (b : byte) (xfl : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    Q = FB + 1136 + 24 * 7 ->
    rw_cells psegs m Q [C4 xfl] ->
    acc psegs m (lfb_dtab + 4 * (bv_unsigned b mod 5)) 4 ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_u4) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) a1' a2' a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (Q + 24)) (wz 0) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lfb_dfl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz 1) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u3) fc None m (seg_rom psegs)).

Theorem lfb_s4i2_proof : lfb_s4i2_stmt.
Proof.
  unfold lfb_s4i2_stmt, lfb_ret_u3, lfb_ret_u4, rtb_u8_entry. intros until xfl. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  match goal with H : acc psegs m _ 4 |- _ => rename H into AC end.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  destruct (lfb_tab_cell m lfb_dtab b ltac:(unfold lfb_dtab; reflexivity) ltac:(unfold lfb_dtab; lia) ltac:(unfold lfb_dtab; lia) AC) as (sb & SB & OK & T0 & T4 & T8).
  unfold lfb_dtab in *.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  lfb_idx b.
  UB_rt_cur.bad_br.
  zstep.
  pose proof LfbChk.lfb_tchk_d as TC. unfold LfbChk.tchk_d0, LfbChk.tchk_d1 in TC.
  lfb_tab_cut TC.
  unfold lfb_dfl. lfb_case5 b; lfb_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: zstep; if_cases KB; zify_cond KB; [exfalso; lia|].
  all: do 3 zstep.
  all: apply evt_done; do 3 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 5: rt_u8 returned the ni byte b: ni = (b & 7) + 1 is stored (the plan at s1 + 88, ni at plan + 40), the
    inflate steps' loop starts (s4 = &i[0].flush, s5 = 8, the table in s8); on to rt_piece(&cur, 65536). *)
Definition lfb_s5_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (b : byte) (xni : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    rw_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))] ->
    rw_cells psegs m (FB + 1112) [C4 xni] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_i1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) (wz (FB + 1072)) a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (FB + 1328)) (wz 8) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FB + 1112) [C4 (wz (lfb_n8 (bv_unsigned b)))]
                 /\ munch [(FB + 1112, FB + 1116)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u4) fc None m (seg_rom psegs)).

Theorem lfb_s5_proof : lfb_s5_stmt.
Proof.
  unfold lfb_s5_stmt, lfb_ret_u4, lfb_ret_i1, rtb_piece_entry, lfb_itab, lfb_n8. intros until xni. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros C88 CNI.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  pose proof (munch_refl [(FB + 1112, FB + 1116)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 13 zstep.
  rewrite ?lfb_not in *. rewrite ?lfb_itab_not.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 6l: the inflate steps' first rt_piece returned [V]: i[j].in = V (Q = s4 = &i[j].flush); on to the second rt_piece. *)
Definition lfb_s6l_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (J Q V : Z) (xin : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= J <= 7 ->
    Q = FB + 1328 + 24 * J ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_i2) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_i1) fc None m (seg_rom psegs)).

Theorem lfb_s6l_proof : lfb_s6l_stmt.
Proof.
  unfold lfb_s6l_stmt, lfb_ret_i1, lfb_ret_i2, rtb_piece_entry, lfb_itab. intros until xin. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 6lz: the inflate steps' second rt_piece returned [V2]: i[j].out = V2; the flush byte is read: on to rt_u8(&cur). *)
Definition lfb_s6lz_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (J Q V2 : Z) (xout : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= J <= 7 ->
    Q = FB + 1328 + 24 * J ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q + -8) [C8 xout] ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_u5) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2)]
                 /\ munch [(Q + -8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz V2) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_i2) fc None m (seg_rom psegs)).

Theorem lfb_s6lz_proof : lfb_s6lz_stmt.
Proof.
  unfold lfb_s6lz_stmt, lfb_ret_i2, lfb_ret_u5, rtb_u8_entry, lfb_itab. intros until xout. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 6x: rt_u8 returned the flush byte b with steps remaining (j < 7): i[j].flush = iflush_of b (table read checked by ASan,
    [acc]); the loop goes round to rt_piece(&cur, 65536). *)
Definition lfb_s6x_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (J Q : Z) (b : byte) (xfl : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    0 <= J < 7 ->
    Q = FB + 1328 + 24 * J ->
    rw_cells psegs m Q [C4 xfl] ->
    acc psegs m (lfb_itab + 4 * (bv_unsigned b mod 5)) 4 ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_i1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2' a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (Q + 24)) (wz (8 - (J + 1))) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lfb_ifl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz (8 - J)) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u5) fc None m (seg_rom psegs)).

Theorem lfb_s6x_proof : lfb_s6x_stmt.
Proof.
  unfold lfb_s6x_stmt, lfb_ret_u5, lfb_ret_i1, rtb_piece_entry. intros until xfl. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  match goal with H : acc psegs m _ 4 |- _ => rename H into AC end.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  destruct (lfb_tab_cell m lfb_itab b ltac:(unfold lfb_itab; reflexivity) ltac:(unfold lfb_itab; lia) ltac:(unfold lfb_itab; lia) AC) as (sb & SB & OK & T0 & T4 & T8).
  unfold lfb_itab in *.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  lfb_idx b.
  UB_rt_cur.bad_br.
  zstep.
  pose proof LfbChk.lfb_tchk_i as TC. unfold LfbChk.tchk_i0, LfbChk.tchk_i1 in TC.
  lfb_tab_cut TC.
  unfold lfb_ifl. lfb_case5 b; lfb_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep; replace (8 - J + -1) with (8 - (J + 1)) by lia.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 6xz: rt_u8 returned the flush byte b of the last inflate step (j = 7): i[7].flush = iflush_of b; the plan is decoded:
    on to rt_take(&cur, -1, &out) (out at s1 + 128). *)
Definition lfb_s6xz_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (Q : Z) (b : byte) (xfl : word),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    Q = FB + 1328 + 24 * 7 ->
    rw_cells psegs m Q [C4 xfl] ->
    acc psegs m (lfb_itab + 4 * (bv_unsigned b mod 5)) 4 ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_tk) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (-1)) (wz (S1 + 128)) a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz (Q + 24)) (wz 0) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
                          F (wz rtb_take_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lfb_ifl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) (wz Q) (wz 1) (wz 205) (wz SHB) (wz lfb_itab) (wz (-1 - lfb_itab)) s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_u5) fc None m (seg_rom psegs)).

Theorem lfb_s6xz_proof : lfb_s6xz_stmt.
Proof.
  unfold lfb_s6xz_stmt, lfb_ret_u5, lfb_ret_tk, rtb_take_entry. intros until xfl. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros.
  match goal with H : acc psegs m _ 4 |- _ => rename H into AC end.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  destruct (lfb_tab_cell m lfb_itab b ltac:(unfold lfb_itab; reflexivity) ltac:(unfold lfb_itab; lia) ltac:(unfold lfb_itab; lia) AC) as (sb & SB & OK & T0 & T4 & T8).
  unfold lfb_itab in *.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  lfb_idx b.
  UB_rt_cur.bad_br.
  zstep.
  pose proof LfbChk.lfb_tchk_i as TC. unfold LfbChk.tchk_i0, LfbChk.tchk_i1 in TC.
  lfb_tab_cut TC.
  unfold lfb_ifl. lfb_case5 b; lfb_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: zstep; if_cases KB; zify_cond KB; [exfalso; lia|].
  all: do 5 zstep.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment Dw: rt_take returned N (the cursor's length; the out slot holds the start P): whole-file mode (file_mode = 0)
    with at most 2^28 bytes: s2 takes the run (FB + 32), s8 / s9 the length / start; on to compressBound(len). *)
Definition lfb_dw_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (P N : Z),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    ro_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))] ->
    ro_cells psegs m (S1 + 128) [C8 (wz P)] ->
    0 <= P < 2 ^ 64 ->
    ro_cells psegs m (FB + 1100) [C4 (wz 0)] ->
    0 <= N <= 2 ^ 28 ->
    ro_cells psegs m (S1 + 80) [C8 (wz (FB + 32))] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfb_ret_cb) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz N) (wz 0) a2 a3 a4 a5 a6 a7 (wz (FB + 32)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FB) t3 t4 t5 t6)
                          F (wz lfb_cbound) fc None m (seg_rom psegs))
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_tk) fc None m (seg_rom psegs)).

Theorem lfb_dw_proof : lfb_dw_stmt.
Proof.
  unfold lfb_dw_stmt, lfb_ret_tk, lfb_ret_cb, lfb_cbound. intros until N. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros C88 C128 RP CFM RN C80.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  do 4 zstep. rewrite ?U_run_init.ri_sx32_small in * by lia.
  zstep. if_cases KA; zify_cond KA; [|rewrite ?unsigned_lit in KA by lia; exfalso; lia].
  do 2 zstep.
  zstep. if_cases KB; zify_cond KB; [rewrite ?unsigned_lit in KB by lia; exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Dwb: whole-file mode with more than 2^28 bytes: no one-shot check; the run's 40 shadow granules (FB + 32,
    320 bytes) are cleared ([lfb_sh_dwb]); on to run_init(r, &plan) (r at FB + 32). *)
Definition lfb_dwb_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (P N : Z) (js : list byte),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    ro_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))] ->
    ro_cells psegs m (S1 + 128) [C8 (wz P)] ->
    0 <= P < 2 ^ 64 ->
    ro_cells psegs m (FB + 1100) [C4 (wz 0)] ->
    2 ^ 28 < N < 2 ^ 64 ->
    ro_cells psegs m (S1 + 80) [C8 (wz (FB + 32))] ->
    rw_cells psegs m (shad FB) [CB 196 js] ->
    js = lfb_sh1 ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lfb_ret_ri) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (FB + 32)) (wz (FB + 1072)) a2 a3 a4 a5 a6 a7 (wz (FB + 32)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FB) t3 t4 t5 t6)
                          F (wz lfb_run_init) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad FB) [CB 196 lfb_sh_dwb]
                 /\ munch [(shad FB, shad FB + 196)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_tk) fc None m (seg_rom psegs)).

Ltac lfb_shad_dwb :=
  lazymatch goal with |- rw_cells _ ?mm ?A [CB 196 lfb_sh_dwb] =>
    apply (proj2 (lfb_cb_c1 mm A 196 lfb_sh_dwb eq_refl));
    match goal with H : rw_cells _ mm _ ?h |- _ =>
      lazymatch h with C1 _ :: _ => replace (map C1 lfb_sh_dwb) with h; [exact H|] end end end;
  repeat match goal with E : ?x = Z_to_bv 8 _ |- _ => is_var x; subst x end;
  unfold lfb_sh_dwb; cbn [map];
  repeat (apply f_equal2; [apply f_equal; apply bv_eq; vm_compute; reflexivity|]);
  reflexivity.

Theorem lfb_dwb_proof : lfb_dwb_stmt.
Proof.
  unfold lfb_dwb_stmt, lfb_ret_tk, lfb_ret_ri, lfb_run_init. intros until js.
  intros CX C88 C128 RP C1100 RN C80 SHC JS.
  subst js.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  pose proof (munch_refl [(shad FB, shad FB + 196)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  apply (proj1 (lfb_cb_c1 m (shad FB) 196 lfb_sh1 eq_refl)) in SHC.
  unfold lfb_sh1 in SHC. cbn [map] in SHC.
  assert (SA : shad FB + 196 <= lo) by (unfold lfb_ctx in CX; tauto).
  destruct DJ as (DJa & DJb & DJc & DJd & DJe & DJf & DJg & DJh & DJi & DJj & DJk).
  unfold shad in *.
  assert (ESH : Z.shiftr FB 3 = FB / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  try rewrite ESH in *. unfold SHB in *.
  do 4 zstep. rewrite ?U_run_init.ri_sx32_small in * by lia.
  zstep. if_cases KA; zify_cond KA; [|rewrite ?unsigned_lit in KA by lia; exfalso; lia].
  do 2 zstep.
  zstep. if_cases KB; zify_cond KB; [|rewrite ?unsigned_lit in KB by lia; exfalso; lia].
  zstep.
  try unfold shad in *.
  try rewrite ESH in *.
  try unfold SHB in *.
  do 40 lfb_zsb.
  do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [lfb_shad_dwb|].
  split; [first [ eassumption
     | (match goal with H : munch ?l _ _ |- _ => assert (EQ196 : FB / 8 + 2147450880 + 196 = FB / 8 + 2147451076) by lia; rewrite EQ196 in H; exact H end)
     | (match goal with H : munch ?l _ _ |- munch ?l2 _ _ => replace l2 with l; [exact H| first [ reflexivity | (cbn; repeat f_equal; lia) | (unfold shad, SHB; rewrite ?ESH; cbn; repeat f_equal; lia) | (unfold shad, SHB; rewrite ?ESH; reflexivity) ] ] end) ]|].
  split; eassumption.
Qed.

(** Segment Df0: streaming-file mode (file_mode != 0) with no path bytes left: LLVMFuzzerTestOneInput returns 0.  The
    plan's shadow is poisoned again ([lfb_sh_df0]), the frame's first word takes ASan's exit magic, and the frame is
    released: on to __asan_stack_free_5 (fake-stack arm, FK <> 0, read back from spill slot 56: a0 = FK, a1 = 1568) or
    __asan_set_shadow_00 (real arm: a0 = the shadow, a1 = 196). *)
Definition lfb_df0_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (P FM : Z) (x0 : word) (js : list byte),
    (shad FB + 196 <= FB \/ FB + 8 <= shad FB) ->
    lfb_ctx m lo SP0 S1 FB FK SP ->
    ro_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))] -> ro_cells psegs m (S1 + 128) [C8 (wz P)] -> 0 <= P < 2 ^ 64 ->
    ro_cells psegs m (FB + 1100) [C4 (wz FM)] -> 1 <= FM < 2 ^ 31 ->
    ro_cells psegs m (S1 + 56) [C8 (wz FK)] ->
    rw_cells psegs m FB [C8 x0] -> rw_cells psegs m (shad FB) [CB 196 js] ->
    js = lfb_sh1 ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = (if FK =? 0 then
                          MS (mkR (wz lfb_ret_rf) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (shad FB)) (wz 196) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) (wz 0) (wz P) (wz FK) (wz FB) t3 t4 t5 t6)
                            F (wz lfb_real_free) fc None m' (seg_rom psegs)
                        else
                          MS (mkR (wz lfb_ret_ff) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz FK) (wz 1568) a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) (wz 0) (wz P) (wz FK) (wz FB) t3 t4 t5 t6)
                            F (wz lfb_fake_free) fc None m' (seg_rom psegs))
                 /\ rw_cells psegs m' FB [C8 (wz 0x45e0360e)]
                 /\ rw_cells psegs m' (shad FB) [CB 196 lfb_sh_df0]
                 /\ munch [(FB, FB + 8); (shad FB, shad FB + 196)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_tk) fc None m (seg_rom psegs)).

Ltac lfb_shad_df0 :=
  lazymatch goal with |- rw_cells _ ?mm ?A [CB 196 lfb_sh_df0] =>
    apply (proj2 (lfb_cb_c1 mm A 196 lfb_sh_df0 eq_refl));
    match goal with H : rw_cells _ mm _ ?h |- _ =>
      lazymatch h with C1 _ :: _ => replace (map C1 lfb_sh_df0) with h; [exact H|] end end end;
  repeat match goal with E : ?x = Z_to_bv 8 _ |- _ => is_var x; subst x end;
  unfold lfb_sh_df0; cbn [map];
  repeat (apply f_equal2; [apply f_equal; apply bv_eq; vm_compute; reflexivity|]);
  reflexivity.

Ltac lfb_zsb_strict := UB_rt_cur.zsl; try rewrite (lfb_shr3 _ ltac:(lia));
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ _) _) => lfb_fix_sb
  | _ => idtac end.

Lemma lfb_df0_core : lfb_df0_stmt.
Proof.
  unfold lfb_df0_stmt, lfb_ret_tk, lfb_real_free, lfb_fake_free, lfb_ret_rf, lfb_ret_ff. intros until js.
  intros NOV CX C88 C128 RP C1100 RFM C56 FBC SHC JS.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  assert (FKR : 0 <= FK < 2 ^ 64) by (unfold lfb_ctx in CX; tauto).
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  pose proof (munch_refl [(FB, FB + 8); (shad FB, shad FB + 196)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LJ : length js = 196%nat) by (subst js; reflexivity).
  apply (proj1 (lfb_cb_c1 _ _ _ _ LJ)) in SHC.
  do 196 (destruct js as [|?b js]; [discriminate LJ|]).
  destruct js as [|?x ?y]; [|exfalso; cbn in LJ; lia].
  cbn [map] in SHC.
  assert (SA : shad FB + 196 <= lo) by (unfold lfb_ctx in CX; tauto).
  destruct DJ as (DJa & DJb & DJc & DJd & DJe & DJf & DJg & DJh & DJi & DJj & DJk).
  unfold shad in *.
  assert (ESH : Z.shiftr FB 3 = FB / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  try rewrite ESH in *. unfold SHB in *.
  assert (ZSF : zsep FB 8 (FB / 8 + 2147450880) 196) by (unfold zsep; lia).
  do 4 zstep. rewrite ?U_run_init.ri_sx32_small in * by lia.
  zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
  zstep.
  zstep. if_cases KB; zify_cond KB; [|rewrite ?unsigned_lit in KB by lia; exfalso; lia].
  zstep.
  try unfold shad in *.
  try rewrite ESH in *.
  try unfold SHB in *.
  do 54 lfb_zsb_strict.
  do 3 lfb_zsb.
  zstep. if_cases KC; zify_cond KC.
  all: first [do 3 lfb_zsb | do 3 zstep].
  all: unfold lfb_sh1 in JS; cbn [map] in JS; injection JS; intros.
  all: apply evt_done; eexists.
  all: split; [first [ (replace (FK =? 0) with true by (symmetry; apply Z.eqb_eq; first [lia | (rewrite ?unsigned_lit in KC by lia; lia)]); reflexivity)
                     | (replace (FK =? 0) with false by (symmetry; apply Z.eqb_neq; first [lia | (rewrite ?unsigned_lit in KC by lia; lia)]); reflexivity)
                     | (destruct (Z.eqb_spec FK 0) as [EK|EK]; [subst FK|]; rewrite ?unsigned_lit in KC by lia;
                        first [ (exfalso; lia) | reflexivity ])
                     | (match goal with |- ?G => idtac "POST1"; fail end) ] | ].
  all: split; [first [eassumption | lfb_need]|].
  all: split; [first [lfb_shad_df0 | eassumption | lfb_need]|].
  all: split; [first [ eassumption
     | (match goal with H : munch ?l _ _ |- _ => assert (EQ196 : FB / 8 + 2147450880 + 196 = FB / 8 + 2147451076) by lia; rewrite EQ196 in H; exact H end)
     | (match goal with H : munch ?l _ _ |- munch ?l2 _ _ => replace l2 with l; [exact H|]; cbn; repeat f_equal; lia end) ]|].
  all: split; eassumption.
Qed.

(** Segment Df: streaming-file mode with path bytes left (N >= 1): s10 takes FK back from spill slot 56; on to
    memchr(path, '/', len). *)
Definition lfb_df_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP : Z) (P N FM : Z),
    lfb_ctx m lo SP0 S1 FB FK SP ->
    ro_cells psegs m (S1 + 88) [C8 (wz (FB + 1072))] ->
    ro_cells psegs m (S1 + 128) [C8 (wz P)] ->
    0 <= P < 2 ^ 64 ->
    ro_cells psegs m (FB + 1100) [C4 (wz FM)] ->
    1 <= FM < 2 ^ 31 ->
    1 <= N < 2 ^ 64 ->
    ro_cells psegs m (S1 + 56) [C8 (wz FK)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfb_ret_mc1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FB) t3 t4 t5 t6)
                          F (wz lfb_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 s10 (wz FB) t3 t4 t5 t6)
          F (wz lfb_ret_tk) fc None m (seg_rom psegs)).

Theorem lfb_df_proof : lfb_df_stmt.
Proof.
  unfold lfb_df_stmt, lfb_ret_tk, lfb_ret_mc1, lfb_memchr. intros until FM. intros CX.
  assert (MI : mem_inv psegs m) by (unfold lfb_ctx in CX; tauto).
  intros C88 C128 RP CFM RFM RN C56.
  pose proof (lfb_ctx_dj _ _ _ _ _ _ _ CX) as DJ.
  do 4 zstep. rewrite ?U_run_init.ri_sx32_small in * by lia.
  zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
  zstep.
  zstep. if_cases KB; zify_cond KB; [rewrite ?unsigned_lit in KB by lia; exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lfb_s2ac_stmt : Prop := lfb_s2a_stmt.

(* lfb_s2a_stmt carries the premise S1 <= 2^63: blt s11,sp at LLVMFuzzerTestOneInput + 0x9c is a SIGNED compare, and
   when S1 - 1568 >= 2^63 > S1 - 4096 the       loop would not stop after one round. *)
Lemma lfb_signed : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz.
  unfold bv_signed. rewrite unsigned_lit by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  try change (2 ^ Z.of_N 64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lfb_stk_rel : forall m lo A cs hi, stk psegs m lo A -> rw_cells psegs m A cs -> lo <= A ->
  A + Z.of_nat (cells_size cs) = hi -> stk psegs m lo hi.
Proof. intros m lo A cs hi S C L E. subst hi. eapply stk_release; eassumption. Qed.

Ltac lfb_fbnorm FB :=
  repeat match goal with
  | |- context [Z.land ?X 18446744073709551584] =>
      replace (Z.land X 18446744073709551584) with FB
        by (rewrite lfb_land64 by (Z.div_mod_to_equations; lia); rewrite lfb_land32; Z.div_mod_to_equations; lia)
  | |- context [Z.land ?X (-32)] =>
      replace (Z.land X (-32)) with FB by (rewrite lfb_land32; Z.div_mod_to_equations; lia)
  end.

Lemma lfb_s2a_core : lfb_s2ac_stmt.
Proof.
  unfold lfb_s2ac_stmt, lfb_s2a_stmt, lfb_ret_f, lfb_ret_sd, rtb_settings_decode_entry, lfb_p0, lfb_n0, lfb_loc, lfb_desc, rtb_entry_entry.
  intros until jl.
  intros S63 EFB LOS1 SP16 ES1 SP272 SP2 RD RSZ ST LOG SHL SHC SPL CS MI.
  assert (S1A : S1 + 256 <= SP0 /\ 0 <= S1 /\ S1 mod 32 = 0) by (rewrite lfb_land32 in ES1; destruct ST as (? & ? & _); Z.div_mod_to_equations; lia).
  assert (EF : FB = S1 - 1568) by (rewrite lfb_land32 in EFB; Z.div_mod_to_equations; lia).
  clear EFB.
  destruct (stk_carve psegs m lo S1 1568%nat ST ltac:(change (Z.of_nat 1568) with 1568; lia)) as [ST1 [jf FR]].
  replace (S1 - Z.of_nat 1568) with FB in ST1, FR by (change (Z.of_nat 1568) with 1568; lia).
  destruct (stk_carve psegs m lo FB 2528%nat ST1 ltac:(change (Z.of_nat 2528) with 2528; lia)) as [ST2 [jp FP]].
  replace (FB - Z.of_nat 2528) with (S1 - 4096) in ST2, FP by (change (Z.of_nat 2528) with 2528; lia).
  clear ST ST1.
  pose proof (munch_refl [(S1 - 4096, S1); (S1 + 24, S1 + 152); (shad FB, shad FB + 196)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LJ : length js = 196%nat).
  { destruct SHC as [[W _] _]. cbn in W. lia. }
  apply (proj1 (lfb_cb_c1 _ _ _ _ LJ)) in SHC.
  do 196 (destruct js as [|?b js]; [discriminate LJ|]).
  destruct js as [|?x ?y]; [|exfalso; cbn in LJ; lia].
  cbn [map] in SHC.
  unfold shad in *.
  assert (ESH : Z.shiftr FB 3 = FB / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  try rewrite ESH in *. unfold SHB in *.
  assert (ZS1 : zsep FB 1568 (FB/8+2147450880) 196) by (unfold zsep; lia).
  assert (ZS2 : zsep (S1+24) 128 (FB/8+2147450880) 196) by (unfold zsep; lia).
  assert (ZS3 : zsep (S1-4096) 2528 (FB/8+2147450880) 196) by (unfold zsep; lia).
  do 3 zstep. zstep.
  first [ (if_cases KA; zify_cond KA) | idtac ].
  all: try (rewrite ?unsigned_lit in KA by lia; exfalso; lia).
  do 4 zstep.
  lfb_fbnorm FB.
  first [ (split_for_access FP psegs m (S1 - 4096) [CB 2528 jp] 0%nat 8%nat; step; rewrite lfb_z8; mem_after_store)
        | (replace (S1 - 4096) with (S1 + -4096) in * by lia;
           split_for_access FP psegs m (S1 + -4096) [CB 2528 jp] 0%nat 8%nat; step; rewrite lfb_z8; mem_after_store) ].
  zstep.
  first [ (if_cases KP; zify_cond KP) | idtac ].
  all: try (rewrite ?lfb_signed in KP by lia; rewrite ?unsigned_lit in KP by lia; exfalso; lia).
  zstep.
  lfb_fbnorm FB.
  repeat UB_rt_cur.zsl.
  try rewrite ESH.
  repeat lfb_zsb.
  if_cases KB; zify_cond KB.
  all: lfb_to_sd.
  all: lfb_dz D KB.
  all: first [rewrite (proj2 (Z.eqb_eq D 0) DZ) | rewrite (proj2 (Z.eqb_neq D 0) DZ)].
  all: first [ assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = SZ)
                  by (assert (D <> 0) by exact DZ; replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with (Z.ones 64)
                        by (rewrite (proj2 (Z.ltb_ge D 1)) by lia; reflexivity);
                      rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia)
              | assert (EN : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = 0)
                  by (replace ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) with 0
                        by (rewrite (proj2 (Z.ltb_lt D 1)) by lia; reflexivity); apply Z.land_0_l) ].
  all: rewrite EN in *; try unfold lfb_empty.
  all: apply evt_done; do 7 eexists.
  all: split; [first [reflexivity | (lfb_fbnorm FB; reflexivity) | match goal with |- ?G => fail 1 "REFL" end]|].
  all: split; [lfb_need|].
  all: split; [first [lfb_shad_fin | lfb_need]|].
  all: split; [lfb_need|].
  all: split; [first [ (eapply lfb_stk_rel; [eassumption | exact FP | lia | cbn [cells_size csize]; lia])
                     | (eapply lfb_stk_rel; [eassumption | eassumption | lia | cbn [cells_size csize]; lia])
                     | lfb_need ]|].
  all: split; [first [ eassumption | (replace (FB / 8 + 2147451076) with (FB / 8 + 2147450880 + 196) by lia; eassumption)
                       | (match goal with H : munch ?l ?m00 ?mm |- munch ?l2 ?m00 ?mm => replace l2 with l; [exact H|]; cbn; repeat f_equal; lia end)
                       | lfb_need ]|].
  all: split; [lfb_need|lfb_need].
Qed.

Theorem lfb_s2a_proof : lfb_s2a_stmt.
Proof. exact lfb_s2a_core. Qed.

Theorem lfb_df0_proof : lfb_df0_stmt.
Proof. exact lfb_df0_core. Qed.
