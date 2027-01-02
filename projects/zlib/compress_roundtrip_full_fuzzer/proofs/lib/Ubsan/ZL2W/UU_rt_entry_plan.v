(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UU_rt_entry_plan.v: LLVMFuzzerTestOneInput.plan's statements for zlib-compress_roundtrip_full_fuzzer-repro-ubsan, written by a STATEMENT unit from the frozen plain file U_rt_entry_plan.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
   Every segment Theorem is proved (Qed); the owner reviews and freezes the file.
           (          ,              group A): PORTED to the v6 harness (the release build; image
   Tgt_compress_roundtrip_full_fuzzer_ubsan).  The v6 plan code and dispatch have the same instructions as before;
   only the stack offsets moved (the frame grew from 896 to 1008 bytes for the file mode's struct stat).  Every
   program point is written as symbol + offset of the v6 UBSan build (ZL2W/RtSymsU, generated from the unstripped
   ELF; [symaddr] elaborates to the number). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan Core.ZL2W.UU_rt_cur Ubsan.ZL2W.UU_rt_alloc
  Core.ZL2W.UU_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtSymsU.


Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

Definition lfu_ret_sd : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x60).    (* after jal rt_settings_decode *)
Definition lfu_ret_u1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x68).    (* after the mode byte's jal rt_u8 *)
Definition lfu_ret_u2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x84).    (* after the nd byte's jal rt_u8 *)
Definition lfu_ret_d1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0xbc).    (* after the deflate steps' first jal rt_piece *)
Definition lfu_ret_d2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0xcc).    (* after the deflate steps' second jal rt_piece *)
Definition lfu_ret_df : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0xd8).    (* after the deflate steps' flush-byte jal rt_u8 *)
Definition lfu_ret_ni : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x118).   (* after the ni byte's jal rt_u8 *)
Definition lfu_ret_i1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x148).   (* after the inflate steps' first jal rt_piece *)
Definition lfu_ret_i2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x158).   (* after the inflate steps' second jal rt_piece *)
Definition lfu_ret_if : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x164).   (* after the inflate steps' flush-byte jal rt_u8 *)
Definition lfu_ret_take : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x1ac). (* after jal rt_take: the mode dispatch *)
Definition lfu_ret_cb : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x240).   (* after the whole-file mode's jal compressBound *)
Definition lfu_ret_ri2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x2e4).  (* after the whole-file mode's jal run_init *)
Definition lfu_ret_mc1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x1d0).  (* after the first jal memchr *)
Definition lfu_cbound : Z := symaddr (RtSymsU.s_compressBound + 0x0).
Definition lfu_memchr : Z := symaddr (RtSymsU.s_memchr + 0x0).

(** the saved registers, as the prologue stores them: s10 at sp+912 up to ra at sp+1000 *)
Definition lfu_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Frame (1008 bytes): rt_take's out cell at sp+0, the rt_plan at sp+8 (settings 0, file_mode 28 = sp+36, finish_last sp+40, nd sp+44,
    ni sp+48, d[8] at sp+56, i[8] at sp+248; a step is in 0, out 8, flush 16, 24 bytes), the cursor (ptr 440, len 448),
    uncompress2's destLen 456 (the file mode's struct stat at 456 .. 584), its sourceLen 584, the rt_run at 592 (320 bytes),
    then s10 .. s0, ra at 912 .. 1000.
    The plan code is cut at every call: rt_settings_decode, rt_u8 (five sites), rt_piece (four), rt_take; its UBSan trap paths
    (unimp at LLVMFuzzerTestOneInput+0x634, abort) are not reachable here (the rt_u8 / rt_piece / rt_take specs carry their own premises). *)

(** the image's ~x (xor with all ones) is -x - 1 as a 64-bit word *)
Lemma lfu_wnot : forall x, 0 <= x < 2 ^ 64 ->
  Z_to_bv 64 (Z.lxor x 18446744073709551615) = Z_to_bv 64 (-x - 1).
Proof.
  intros x Hx. apply Z_to_bv_eqm. rewrite lnot_mod64 by lia. rewrite Z.mod_mod by lia.
  assert (E : Z.lnot x = -x - 1) by (first [ (unfold Z.lnot; lia) | (unfold Z.lnot; rewrite <- Z.sub_1_r; lia) ]).
  rewrite E. try reflexivity.
Qed.

(** the saved static's negated address: -      - 1 as a word *)
Lemma lfu_wlit : Z_to_bv 64 (Z.opp (symaddr Symbols.Ubsan.s_rt_deflate_flush_f) - 1) = Z_to_bv 64 18446744073709484471.
Proof. apply Z_to_bv_eqm. reflexivity. Qed.

(** the inflate table's negated address: -      - 1 as a word *)
Lemma lfu_wlit2 : Z_to_bv 64 (Z.opp (symaddr Symbols.Ubsan.s_rt_inflate_flush_f) - 1) = Z_to_bv 64 18446744073709484451.
Proof. apply Z_to_bv_eqm. reflexivity. Qed.

(** table-index tactics (                plain file) *)
Ltac lfu_idx0 b :=
  match goal with |- context [wz ?e] =>
    lazymatch e with context [bv_unsigned b] =>
    let E := fresh "E" in
    assert (E : e = 4 * (bv_unsigned b mod 5));
    [ let HBR := fresh "HBR" in
      pose proof (bv_unsigned_in_range 8 b) as HBR; unfold bv_modulus in HBR;
      change (2 ^ Z.of_N 8) with 256 in HBR;
      generalize (bv_unsigned b) HBR; let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
      replace x with (Z.of_nat (Z.to_nat x)) by lia;
      let Hn := fresh "Hn" in assert (Hn : (Z.to_nat x < 256)%nat) by lia;
      generalize (Z.to_nat x) Hn; let n := fresh "n" in let Hn' := fresh "Hn" in intros n Hn';
      do 256 (destruct n as [|n]; [reflexivity|]); lia
    | rewrite E; clear E ]
    end
  end.

(** the five table entries, by b mod 5 *)

Ltac lfu_case5 b :=
  let C := fresh "C" in
  assert (C : bv_unsigned b mod 5 = 0 \/ bv_unsigned b mod 5 = 1 \/ bv_unsigned b mod 5 = 2 \/
              bv_unsigned b mod 5 = 3 \/ bv_unsigned b mod 5 = 4)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 5); lia);
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C.

Ltac lfu_nth :=
  repeat match goal with |- context [nth (Z.to_nat ?c) ?l ?d] =>
    let v := eval vm_compute in (nth (Z.to_nat c) l d) in change (nth (Z.to_nat c) l d) with v end.


(** Segment 1: entry to rt_settings_decode(&cur, &plan) (LLVMFuzzerTestOneInput+0x0 .. its jal at +0x5c).  The frame (1008 bytes) is carved, ra and s0 .. s10 saved; the
    cursor (at sp+440) is set to data, or the empty static when data is NULL (then size counts as 0); a0 = &cur, a1 = &plan (sp+8). *)
Definition lfu_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 1008 ->
    0 <= D < 2 ^ 64 -> 0 <= SZ < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk1 jk2 : list byte) (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfu_ret_sd) (wz (bv_unsigned sp - 1008)) gp tp t0 t1 t2 s0 s1 (wz ((bv_unsigned sp - 1008) + 440)) (wz ((bv_unsigned sp - 1008) + 8)) a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 1008)
                      ([CB 440 jk1; C8 (wz (lf_p0 D)); C8 (wz (lf_n0 D SZ)); CB 456 jk2]
                         ++ lfu_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)
                 /\ stk psegs m' lo (bv_unsigned sp - 1008)
                 /\ munch [((bv_unsigned sp - 1008), bv_unsigned sp)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_entry_entry) fc None m (seg_rom psegs)).

Theorem lfu_s1_proof : lfu_s1_stmt.
Proof.
  unfold lfu_s1_stmt, rtu_entry_entry, lfu_ret_sd, rtu_settings_decode_entry, lfu_saved. intros until SZ.
  intros ST LO RD RSZ MI.
  pose proof (munch_refl [(bv_unsigned sp - 1008, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 1008%nat ST.
  do 13 zstep.
  zstep. zstep. if_cases KA; zify_cond KA; [| zstep; zstep].
  all: do 7 U_run_init.zsl.
  all: rewrite (lf_mask D SZ) in * by lia.
  - replace (lf_p0 D) with D by (unfold lf_p0; destruct (Z.eqb_spec D 0); [lia | reflexivity]).
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [cbn [app]; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
  - subst D. change (lf_p0 0) with (symaddr Symbols.Ubsan.s_LLVMFuzzerTestOneInput_empty).
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [cbn [app]; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 2b: rt_settings_decode returned; on to the first rt_u8(&cur) (the mode byte).  Only a0 = &cur and ra change. *)
Definition lfu_s2b_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    
    evt psegs (fun ms' => ms' = MS (mkR (wz lfu_ret_u1) sp gp tp t0 t1 t2 s0 s1 (wz ((bv_unsigned sp) + 440)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_sd) fc None m (seg_rom psegs)).

Theorem lfu_s2b_proof : lfu_s2b_stmt.
Proof.
  unfold lfu_s2b_stmt, lfu_ret_sd, lfu_ret_u1, rtu_u8_entry. intros until m.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 2a: the first rt_u8 returned the mode byte [b]: file_mode = b & 1 (sp+36), finish_last = (b >> 1) & 1 (sp+40); on to the second rt_u8(&cur) (the nd byte). *)
Definition lfu_s2a_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m ((bv_unsigned sp) + 36) [C4 x0; C4 x1] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_u2) sp gp tp t0 t1 t2 s0 s1 (wz ((bv_unsigned sp) + 440)) (wz (lf_fm (bv_unsigned b))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' ((bv_unsigned sp) + 36) [C4 (wz (lf_fm (bv_unsigned b))); C4 (wz (lf_fl (bv_unsigned b)))]
                 /\ munch [((bv_unsigned sp) + 36, (bv_unsigned sp) + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_u1) fc None m (seg_rom psegs)).

Theorem lfu_s2a_proof : lfu_s2a_stmt.
Proof.
  unfold lfu_s2a_stmt, lfu_ret_u1, lfu_ret_u2, rtu_u8_entry. intros until m.
  intros SP0 SP1 RW MI.
  pose proof (munch_refl [(bv_unsigned sp + 36, bv_unsigned sp + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep.
  pose proof (bv_unsigned_in_range 8 b) as HB. unfold bv_modulus in HB.
  change (2 ^ Z.of_N 8) with 256 in HB.
  rewrite (lf_fl_eq (bv_unsigned b)) in * by lia.
  unfold lf_fm in *.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 2z: the second rt_u8 returned the nd byte [b]: nd = (b & 7) + 1 (sp+44); the deflate steps' loop starts (s0 = 8 left, s1 = &d[0].flush = sp+72, s2 = 205, s3 = dflush_of's table, s4 = &d[0] = sp+56, s5 = ~s4, s6 = ~s3, the UBSan overflow-check operands); on to rt_piece(&cur, 65536). *)
Definition lfu_s2z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m ((bv_unsigned sp) + 44) [C4 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_d1) sp gp tp t0 t1 t2 (wz 8) (wz ((bv_unsigned sp) + 72)) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' ((bv_unsigned sp) + 44) [C4 (wz (lf_n8 (bv_unsigned b)))]
                 /\ munch [((bv_unsigned sp) + 44, (bv_unsigned sp) + 48)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_u2) fc None m (seg_rom psegs)).

Theorem lfu_s2z_proof : lfu_s2z_stmt.
Proof.
  unfold lfu_s2z_stmt, lfu_ret_u2, lfu_ret_d1, rtu_piece_entry, lf_dtab. intros until m.
  intros SP0 SP1 RW MI.
  pose proof (munch_refl [(bv_unsigned sp + 44, bv_unsigned sp + 48)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 14 zstep.
  unfold lf_n8 in *.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 3: the deflate steps' first rt_piece returned [V]: step K's .in (at Q - 16) = V; on to the second rt_piece(&cur, 65536).  Q = &step[K].flush = sp + 72 + 24 K; s0 = 8 - K steps left. *)
Definition lfu_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xin : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K <= 7 -> Q = (bv_unsigned sp) + 72 + 24 * K -> 0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q - 16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_d2) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 16) [C8 (wz V)]
                 /\ munch [(Q - 16, Q - 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_d1) fc None m (seg_rom psegs)).

Theorem lfu_s3_proof : lfu_s3_stmt.
Proof.
  unfold lfu_s3_stmt, lfu_ret_d1, lfu_ret_d2, rtu_piece_entry, lf_dtab. intros until V.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 16) with (Q + -16) in CIN by lia.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 5: the inflate steps' first rt_piece returned [V]: step K's .in (at Q - 16) = V; on to the second rt_piece(&cur, 65536).  Q = &step[K].flush = sp + 264 + 24 K; s0 = 8 - K steps left. *)
Definition lfu_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xin : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K <= 7 -> Q = (bv_unsigned sp) + 264 + 24 * K -> 0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q - 16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_i2) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 16) [C8 (wz V)]
                 /\ munch [(Q - 16, Q - 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_i1) fc None m (seg_rom psegs)).

Theorem lfu_s5_proof : lfu_s5_stmt.
Proof.
  unfold lfu_s5_stmt, lfu_ret_i1, lfu_ret_i2, rtu_piece_entry, lf_itab. intros until V.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 16) with (Q + -16) in CIN by lia.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 4l: the deflate steps' second rt_piece returned [V2] (a step follows): step K's .out (at Q - 8) = V2; on to rt_u8(&cur) (the flush byte).  Q = &step[K].flush = sp + 72 + 24 K. *)
Definition lfu_s4l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xout : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 7 -> Q = (bv_unsigned sp) + 72 + 24 * K -> 0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q - 8) [C8 xout] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_df) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 8) [C8 (wz V2)]
                 /\ munch [(Q - 8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_d2) fc None m (seg_rom psegs)).

Theorem lfu_s4l_proof : lfu_s4l_stmt.
Proof.
  unfold lfu_s4l_stmt, lfu_ret_d2, lfu_ret_df, rtu_u8_entry, lf_dtab. intros until V2.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 8) with (Q + -8) in CIN by lia.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 4i2: the deflate steps' second rt_piece returned [V2] (the last step): step K's .out (at Q - 8) = V2; on to rt_u8(&cur) (the flush byte).  Q = &step[K].flush = sp + 72 + 24 K. *)
Definition lfu_s4i2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xout : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    K = 7 -> Q = (bv_unsigned sp) + 72 + 24 * K -> 0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q - 8) [C8 xout] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_df) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 8) [C8 (wz V2)]
                 /\ munch [(Q - 8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_d2) fc None m (seg_rom psegs)).

Theorem lfu_s4i2_proof : lfu_s4i2_stmt.
Proof.
  unfold lfu_s4i2_stmt, lfu_ret_d2, lfu_ret_df, rtu_u8_entry, lf_dtab. intros until V2.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 8) with (Q + -8) in CIN by lia.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 6l: the inflate steps' second rt_piece returned [V2] (a step follows): step K's .out (at Q - 8) = V2; on to rt_u8(&cur) (the flush byte).  Q = &step[K].flush = sp + 264 + 24 K. *)
Definition lfu_s6l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xout : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 7 -> Q = (bv_unsigned sp) + 264 + 24 * K -> 0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q - 8) [C8 xout] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_if) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 8) [C8 (wz V2)]
                 /\ munch [(Q - 8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_i2) fc None m (seg_rom psegs)).

Theorem lfu_s6l_proof : lfu_s6l_stmt.
Proof.
  unfold lfu_s6l_stmt, lfu_ret_i2, lfu_ret_if, rtu_u8_entry, lf_itab. intros until V2.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 8) with (Q + -8) in CIN by lia.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 6xz: the inflate steps' second rt_piece returned [V2] (the last step): step K's .out (at Q - 8) = V2; on to rt_u8(&cur) (the flush byte).  Q = &step[K].flush = sp + 264 + 24 K. *)
Definition lfu_s6xz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xout : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    K = 7 -> Q = (bv_unsigned sp) + 264 + 24 * K -> 0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (Q - 8) [C8 xout] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_if) sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz ((bv_unsigned sp) + 440)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q - 8) [C8 (wz V2)]
                 /\ munch [(Q - 8, Q)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_i2) fc None m (seg_rom psegs)).

Theorem lfu_s6xz_proof : lfu_s6xz_stmt.
Proof.
  unfold lfu_s6xz_stmt, lfu_ret_i2, lfu_ret_if, rtu_u8_entry, lf_itab. intros until V2.
  intros SP0 SP1 RK EQ RV CIN MI.
  replace (Q - 8) with (Q + -8) in CIN by lia.
  pose proof (munch_refl [(Q + -8, Q)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Segment 4lz: rt_u8 returned the deflate flush byte [b] (step K < 7): step K's .flush (at Q) = dfl_of b (table read, in-bounds check passes); the step counter drops to 7 - K and the loop goes round to rt_piece(&cur, 65536).  Q = sp + 72 + 24 K. *)
Definition lfu_s4lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xfl : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 7 -> Q = (bv_unsigned sp) + 72 + 24 * K ->
    rw_cells psegs m Q [C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfu_ret_d1) sp gp tp t0 t1 t2 (wz (7 - K)) (wz (Q + 24)) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2' a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_df) fc None m (seg_rom psegs)).

Theorem lfu_s4lz_proof : lfu_s4lz_stmt.
Proof.
  unfold lfu_s4lz_stmt, lfu_ret_df, lfu_ret_d1, rtu_piece_entry, lf_dtab. intros until Q.
  intros SP0 SP1 RK EQ CUR MI.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 8 zstep.
  pose proof (bv_unsigned_in_range 8 b) as HBb. unfold bv_modulus in HBb.
  change (2 ^ Z.of_N 8) with 256 in HBb.
  lfu_idx0 b.
  if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  unfold lf_dfl. lfu_case5 b; lfu_nth.
  all: do 5 zstep.
  all: if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep.
  all: replace (8 - K + -1) with (7 - K) by lia.
  all: apply evt_done; eexists _, m0; split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [exact WM|exact MI].
Qed.

(** Segment 6lz: rt_u8 returned the inflate flush byte [b] (step K < 7): step K's .flush (at Q) = ifl_of b (table read, in-bounds check passes); the step counter drops to 7 - K and the loop goes round to rt_piece(&cur, 65536).  Q = sp + 264 + 24 K. *)
Definition lfu_s6lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xfl : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 7 -> Q = (bv_unsigned sp) + 264 + 24 * K ->
    rw_cells psegs m Q [C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfu_ret_i1) sp gp tp t0 t1 t2 (wz (7 - K)) (wz (Q + 24)) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2' a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_if) fc None m (seg_rom psegs)).

Theorem lfu_s6lz_proof : lfu_s6lz_stmt.
Proof.
  unfold lfu_s6lz_stmt, lfu_ret_if, lfu_ret_i1, rtu_piece_entry, lf_itab. intros until Q.
  intros SP0 SP1 RK EQ CUR MI.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 8 zstep.
  pose proof (bv_unsigned_in_range 8 b) as HBb. unfold bv_modulus in HBb.
  change (2 ^ Z.of_N 8) with 256 in HBb.
  lfu_idx0 b.
  if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  unfold lf_ifl. lfu_case5 b; lfu_nth.
  all: do 5 zstep.
  all: if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep.
  all: replace (8 - K + -1) with (7 - K) by lia.
  all: apply evt_done; eexists _, m0; split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [exact WM|exact MI].
Qed.

(** Segment 4iz: rt_u8 returned the deflate flush byte [b] of the last step (K = 7): .flush (at Q) = dflush_of b; the step counter reaches 0 and the loop ends; on to rt_u8(&cur) (the ni byte).  Q = sp + 72 + 24 * 7. *)
Definition lfu_s4iz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xfl : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    K = 7 -> Q = (bv_unsigned sp) + 72 + 24 * K ->
    rw_cells psegs m Q [C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lfu_ret_ni) sp gp tp t0 t1 t2 (wz 0) (wz (Q + 24)) (wz ((bv_unsigned sp) + 440)) a1' a2' a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_u8_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_dtab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_dtab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_df) fc None m (seg_rom psegs)).

Theorem lfu_s4iz_proof : lfu_s4iz_stmt.
Proof.
  unfold lfu_s4iz_stmt, lfu_ret_df, lfu_ret_ni, rtu_u8_entry, lf_dtab. intros until Q.
  intros SP0 SP1 K7 EQ CUR MI. subst K.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 8 zstep.
  pose proof (bv_unsigned_in_range 8 b) as HBb. unfold bv_modulus in HBb.
  change (2 ^ Z.of_N 8) with 256 in HBb.
  lfu_idx0 b.
  if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  unfold lf_dfl. lfu_case5 b; lfu_nth.
  all: do 5 zstep.
  all: if_cases KB; zify_cond KB; [exfalso; lia|].
  all: do 2 zstep.
  all: apply evt_done; eexists _, _, m0; split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit); reflexivity|].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [exact WM|exact MI].
Qed.

(** Segment 6x: rt_u8 returned the inflate flush byte [b] of the last step (K = 7): .flush (at Q) = iflush_of b; the loop ends; the plan is decoded: on to rt_take(&cur, -1, &path) (a0 = &cur, a1 = -1, a2 = sp+0).  Q = sp + 264 + 24 * 7. *)
Definition lfu_s6x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xfl : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    K = 7 -> Q = (bv_unsigned sp) + 264 + 24 * K ->
    rw_cells psegs m Q [C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_take) sp gp tp t0 t1 t2 (wz 0) (wz (Q + 24)) (wz ((bv_unsigned sp) + 440)) (wz (-1)) (wz (bv_unsigned sp)) a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_take_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' Q [C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(Q, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (8 - K)) (wz Q) (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) (wz ((bv_unsigned sp) + 56)) (wz (-((bv_unsigned sp) + 56) - 1)) (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_if) fc None m (seg_rom psegs)).

Theorem lfu_s6x_proof : lfu_s6x_stmt.
Proof.
  unfold lfu_s6x_stmt, lfu_ret_if, lfu_ret_take, rtu_take_entry, lf_itab. intros until Q.
  intros SP0 SP1 K7 EQ CUR MI. subst K.
  pose proof (munch_refl [(Q, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 8 zstep.
  pose proof (bv_unsigned_in_range 8 b) as HBb. unfold bv_modulus in HBb.
  change (2 ^ Z.of_N 8) with 256 in HBb.
  lfu_idx0 b.
  if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  unfold lf_ifl. lfu_case5 b; lfu_nth.
  all: do 5 zstep.
  all: if_cases KB; zify_cond KB; [exfalso; lia|].
  all: do 4 zstep.
  all: apply evt_done; exists m0; split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  all: split; [eassumption|]. all: split; [eassumption|]. all: split; [exact WM|exact MI].
Qed.

(** Segment 4i1: the rt_u8 after the deflate steps returned the ni byte [b]: ni = (b & 7) + 1 (sp+48); the inflate steps' loop starts (s0 = 8, s1 = &i[0].flush = sp+264, s2 = 205, s3 = iflush_of's table, s6 = ~s3; s4, s5 keep the deflate steps' values); on to rt_piece(&cur, 65536). *)
Definition lfu_s4i1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 : word) (b : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m ((bv_unsigned sp) + 48) [C4 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz lfu_ret_i1) sp gp tp t0 t1 t2 (wz 8) (wz ((bv_unsigned sp) + 264)) (wz ((bv_unsigned sp) + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz 205) (wz lf_itab) s4 s5 (wz (- lf_itab - 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' ((bv_unsigned sp) + 48) [C4 (wz (lf_n8 (bv_unsigned b)))]
                 /\ munch [((bv_unsigned sp) + 48, (bv_unsigned sp) + 52)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned b)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_ni) fc None m (seg_rom psegs)).

Theorem lfu_s4i1_proof : lfu_s4i1_stmt.
Proof.
  unfold lfu_s4i1_stmt, lfu_ret_ni, lfu_ret_i1, rtu_piece_entry, lf_itab. intros until m.
  intros SP0 SP1 RX MI.
  pose proof (munch_refl [((bv_unsigned sp) + 48, (bv_unsigned sp) + 52)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 12 zstep.
  apply evt_done. exists m0. split; [(try rewrite lfu_wnot by lia); (try rewrite lfu_wlit2); reflexivity|].
  split; [unfold lf_n8; eassumption|]. split; [eassumption|]. split; [exact WM|exact MI].
Qed.

(** Dispatch segments: rt_take returned (LLVMFuzzerTestOneInput+0x1ac): a0 = N, the bytes taken (the path length); the cursor's pointer [P] is in the
    out cell sp+0; file_mode (FM) is read from sp+36.  UBSan's rt_take has already advanced the cursor (the cursor cells are not touched here). *)

(** Segment Dw: whole-file mode (file_mode = 0) with at most 2^28 bytes: on to compressBound(len) (compressBound+0x0). *)
Definition lfu_dw_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp) [C8 (wz P)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 -> 0 <= N <= 2 ^ 28 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfu_ret_cb) sp gp tp t0 t1 t2 (wz N) (wz P) (wz N) (wz 0) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lfu_cbound) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_take) fc None m (seg_rom psegs)).

Theorem lfu_dw_proof : lfu_dw_stmt.
Proof.
  unfold lfu_dw_stmt, lfu_ret_take, lfu_ret_cb, lfu_cbound. intros until N.
  intros SP0 SP1 CUR CFM RP RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Dwb: whole-file mode with more than 2^28 bytes: no one-shot check; on to run_init(&r, &plan) = (sp+592, sp+8). *)
Definition lfu_dwb_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp) [C8 (wz P)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 -> 2 ^ 28 < N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfu_ret_ri2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592))
                               (wz (bv_unsigned sp + 8)) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_take) fc None m (seg_rom psegs)).

Theorem lfu_dwb_proof : lfu_dwb_stmt.
Proof.
  unfold lfu_dwb_stmt, lfu_ret_take, lfu_ret_ri2, rtu_run_init_entry. intros until N.
  intros SP0 SP1 CUR CFM RP RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Df0: streaming-file mode (file_mode != 0) with no path bytes left: LLVMFuzzerTestOneInput returns 0.
    No memory is touched; the frame (1008 bytes) is released and s0 .. s10, ra restored. *)
Definition lfu_df0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk1 jk2 jk3 : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo P CP FM : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      ([C8 (wz P); CB 28 jk1; C4 (wz FM); CB 400 jk2; C8 (wz CP); C8 (wz 0); CB 456 jk3]
         ++ lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) ->
    1 <= FM < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) (wz FM) a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_take) fc None m (seg_rom psegs)).

Theorem lfu_df0_proof : lfu_df0_stmt.
Proof.
  unfold lfu_df0_stmt, lfu_ret_take, lfu_saved. intros until FM.
  intros ST LO FR RFM MI. cbn [app] in FR.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment Df: streaming-file mode with path bytes left: on to memchr(path, '/', len) (memchr+0x0). *)
Definition lfu_df_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N FM : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp) [C8 (wz P)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz FM)] ->
    1 <= FM < 2 ^ 31 -> 0 <= P < 2 ^ 64 -> 1 <= N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lfu_ret_mc1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lfu_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfu_ret_take) fc None m (seg_rom psegs)).

Theorem lfu_df_proof : lfu_df_stmt.
Proof.
  unfold lfu_df_stmt, lfu_ret_take, lfu_ret_mc1, lfu_memchr. intros until FM.
  intros SP0 SP1 CP CFM HFM HP HN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.
