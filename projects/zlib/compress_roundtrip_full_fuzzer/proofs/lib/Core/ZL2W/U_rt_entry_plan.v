(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_entry_plan — G-W unit (plain 1.3.1 image): LLVMFuzzerTestOneInput(data, size) at        , its
      plan-decoding part,         ..         and the mode dispatch (          ,           ).  RtLoop's
      plan_decode: settings_decode, the mode byte (file_mode, finish_last), nd, eight deflate steps (two pieces and a
      flush byte each), ni, eight inflate steps.

    Stated in SEGMENTS cut at every call (rt_settings_decode        , rt_piece         from four sites,
    compressBound        , memchr        , run_init        ) and at the dispatch (       ), so each segment is
    loop-free; the two step loops live in the composition.

    Frame (992 bytes): the rt_plan at sp + 8 (settings 8, file_mode 36, finish_last 40, nd 44, ni 48, d[8] 56,
    i[8] 248; a step is in 0, out 8, flush 16, 24 bytes), the cursor (ptr 440, len 448), uncompress2's destLen 456
    (the file mode's struct stat at 456 .. 584), its sourceLen 584, the rt_run at 592 (320 bytes), then s8 .. s0, ra
    at 912 .. 984. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.U_rt_piece
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition lf_ret_sd : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x58)%Z).    (* after jal rt_settings_decode *)
Definition lf_ret_d1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0xe8)%Z).    (* after the deflate steps' first jal rt_piece *)
Definition lf_ret_d2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0xf8)%Z).    (* after the deflate steps' second jal rt_piece *)
Definition lf_ret_i1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x1b0)%Z).    (* after the inflate steps' first jal rt_piece *)
Definition lf_ret_i2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x1c0)%Z).    (* after the inflate steps' second jal rt_piece *)
Definition lf_dispatch : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x21c)%Z).  (* the mode dispatch *)
Definition lf_empty : Z := (symaddr Symbols.Plain.s_LLVMFuzzerTestOneInput_empty).     (* the static the harness reads when data is NULL *)
Definition lf_dtab : Z := (symaddr Symbols.Plain.s_rt_deflate_flush_f).      (* dflush_of's table *)
Definition lf_itab : Z := (symaddr Symbols.Plain.s_rt_inflate_flush_f).      (* iflush_of's table *)

Definition lf_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the cursor the harness starts from: data, or the empty static when data is NULL (then size counts as 0) *)
Definition lf_p0 (D : Z) : Z := if D =? 0 then lf_empty else D.
Definition lf_n0 (D SZ : Z) : Z := if D =? 0 then 0 else SZ.

Lemma lf_mask : forall D SZ, 0 <= D -> 0 <= SZ < 2 ^ 64 ->
  Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = lf_n0 D SZ.
Proof.
  intros D SZ HD HS. unfold lf_n0. destruct (Z.eqb_spec D 0) as [->|NE].
  - reflexivity.
  - rewrite (proj2 (Z.ltb_ge D 1)) by lia. cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with 18446744073709551615.
    apply U_deflate_step.ds_land_all. lia.
Qed.

(** Segment 1: entry to rt_settings_decode(&cur, &plan).  The frame is carved; the cursor is set. *)
Definition lf_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 992 ->
    0 <= D < 2 ^ 64 -> 0 <= SZ < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk1 jk2 : list byte) (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_sd) (wz (bv_unsigned sp - 992)) gp tp t0 t1 t2 s0 s1
                               (wz (bv_unsigned sp - 992 + 440)) (wz (bv_unsigned sp - 992 + 8)) a2' a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 992)
                      ([CB 440 jk1; C8 (wz (lf_p0 D)); C8 (wz (lf_n0 D SZ)); CB 456 jk2]
                         ++ lf_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8)
                 /\ stk psegs m' lo (bv_unsigned sp - 992)
                 /\ munch [(bv_unsigned sp - 992, bv_unsigned sp)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rt_entry_entry) fc None m (seg_rom psegs)).

Theorem lf_s1_proof : lf_s1_stmt.
Proof.
  unfold lf_s1_stmt, rt_entry_entry, lf_ret_sd, rt_settings_decode_entry, lf_saved. intros until SZ.
  intros ST LO RD RSZ MI.
  pose proof (munch_refl [(bv_unsigned sp - 992, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 992%nat ST.
  do 11 zstep.
  zstep. zstep. if_cases KA; zify_cond KA; [| zstep; zstep].
  all: do 7 U_run_init.zsl.
  all: rewrite (lf_mask D SZ) in * by lia.
  - replace (lf_p0 D) with D by (unfold lf_p0; destruct (Z.eqb_spec D 0); [lia | reflexivity]).
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [cbn [app]; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
  - subst D. change (lf_p0 0) with (symaddr Symbols.Plain.s_LLVMFuzzerTestOneInput_empty).
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [cbn [app]; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** the mode byte and the nd byte as the harness reads them *)
Definition lf_fm (b : Z) : Z := Z.land b 1.
Definition lf_fl (b : Z) : Z := Z.land (Z.shiftr b 1) 1.
Definition lf_n8 (b : Z) : Z := Z.land b 7 + 1.

(** the image takes bit 1 by slli 62 / srli 63 *)
Lemma lf_fl_eq : forall b, 0 <= b < 256 ->
  Z.shiftr (Z.shiftl b 62 mod 18446744073709551616) 63 = lf_fl b.
Proof.
  intros b Hb. unfold lf_fl.
  replace b with (Z.of_nat (Z.to_nat b)) by lia.
  assert (Hn : (Z.to_nat b < 256)%nat) by lia.
  generalize (Z.to_nat b) Hn. clear Hb Hn. intros n Hn.
  do 256 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

(** Segment 2b: rt_settings_decode returned with at least two bytes left: the mode byte b0 (file_mode = b0 & 1,
    finish_last = (b0 >> 1) & 1) and nd = (b1 & 7) + 1 are read; the deflate steps' loop starts (k = 0, s1 = 7
    left, s2 = &d[0].flush); on to rt_piece(&cur, 65536). *)
Definition lf_s2b_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 x2 : word) (b0 b1 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (P1 N1 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P1); C8 (wz N1)] ->
    rw_cells psegs m (bv_unsigned sp + 36) [C4 x0; C4 x1; C4 x2] ->
    ro_cells psegs m P1 [C1 b0; C1 b1] ->
    0 <= P1 -> P1 + 2 <= 2 ^ 64 -> 2 <= N1 < 2 ^ 64 ->
    (P1 + 2 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P1) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d1) sp gp tp t0 t1 t2 (wz 0) (wz 7) (wz (bv_unsigned sp + 440)) (wz 65536)
                               a2' a3' a4' a5 a6 a7 (wz (bv_unsigned sp + 72)) (wz 205) (wz (bv_unsigned sp + 56))
                               (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P1 + 2)); C8 (wz (N1 - 2))]
                 /\ rw_cells psegs m' (bv_unsigned sp + 36)
                      [C4 (wz (lf_fm (bv_unsigned b0))); C4 (wz (lf_fl (bv_unsigned b0)));
                       C4 (wz (lf_n8 (bv_unsigned b1)))]
                 /\ munch [(bv_unsigned sp + 36, bv_unsigned sp + 48); (bv_unsigned sp + 440, bv_unsigned sp + 456)]
                      m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_sd) fc None m (seg_rom psegs)).

Theorem lf_s2b_proof : lf_s2b_stmt.
Proof.
  unfold lf_s2b_stmt, lf_ret_sd, lf_ret_d1, rt_piece_entry, lf_dtab. intros until N1.
  intros SP0 SP1 CUR CPL CB RP RP2 RN DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 36, bv_unsigned sp + 48); (bv_unsigned sp + 440, bv_unsigned sp + 456)]%Z m)
    as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 12 zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 8 zstep. do 11 zstep.
  pose proof (bv_unsigned_in_range 8 b0) as HB0. unfold bv_modulus in HB0.
  change (2 ^ Z.of_N 8) with 256 in HB0.
  rewrite (lf_fl_eq (bv_unsigned b0)) in * by lia.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 2a: rt_settings_decode returned with one byte left: the mode byte is read, nd = 1; the deflate steps'
    loop starts; on to rt_piece(&cur, 65536). *)
Definition lf_s2a_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 x2 : word) (b0 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (P1 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P1); C8 (wz 1)] ->
    rw_cells psegs m (bv_unsigned sp + 36) [C4 x0; C4 x1; C4 x2] ->
    ro_cells psegs m P1 [C1 b0] ->
    0 <= P1 -> P1 + 1 < 2 ^ 64 ->
    (P1 + 1 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P1) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d1) sp gp tp t0 t1 t2 (wz 0) (wz 7) (wz (bv_unsigned sp + 440)) (wz 65536)
                               a2' a3' a4' a5 a6 a7 (wz (bv_unsigned sp + 72)) (wz 205) (wz (bv_unsigned sp + 56))
                               (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P1 + 1)); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp + 36)
                      [C4 (wz (lf_fm (bv_unsigned b0))); C4 (wz (lf_fl (bv_unsigned b0))); C4 (wz 1)]
                 /\ munch [(bv_unsigned sp + 36, bv_unsigned sp + 48); (bv_unsigned sp + 440, bv_unsigned sp + 456)]
                      m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_sd) fc None m (seg_rom psegs)).

Theorem lf_s2a_proof : lf_s2a_stmt.
Proof.
  unfold lf_s2a_stmt, lf_ret_sd, lf_ret_d1, rt_piece_entry, lf_dtab. intros until P1.
  intros SP0 SP1 CUR CPL CB RP RP2 DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 36, bv_unsigned sp + 48); (bv_unsigned sp + 440, bv_unsigned sp + 456)]%Z m)
    as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 12 U_run_init.zsl. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. do 11 U_run_init.zsl.
  pose proof (bv_unsigned_in_range 8 b0) as HB0. unfold bv_modulus in HB0.
  change (2 ^ Z.of_N 8) with 256 in HB0.
  rewrite (lf_fl_eq (bv_unsigned b0)) in * by lia.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 2z: rt_settings_decode returned with no byte left: file_mode = finish_last = 0, nd = 1; the deflate
    steps' loop starts; on to rt_piece(&cur, 65536). *)
Definition lf_s2z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x0 x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (P1 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P1); C8 (wz 0)] ->
    rw_cells psegs m (bv_unsigned sp + 36) [C4 x0; C4 x1; C4 x2] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d1) sp gp tp t0 t1 t2 (wz 0) (wz 7) (wz (bv_unsigned sp + 440)) (wz 65536)
                               a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 72)) (wz 205) (wz (bv_unsigned sp + 56))
                               (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz P1); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp + 36) [C4 (wz 0); C4 (wz 0); C4 (wz 1)]
                 /\ munch [(bv_unsigned sp + 36, bv_unsigned sp + 48)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_sd) fc None m (seg_rom psegs)).

Theorem lf_s2z_proof : lf_s2z_stmt.
Proof.
  unfold lf_s2z_stmt, lf_ret_sd, lf_ret_d1, rt_piece_entry, lf_dtab. intros until P1.
  intros SP0 SP1 CUR CPL MI.
  pose proof (munch_refl [(bv_unsigned sp + 36, bv_unsigned sp + 48)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 U_run_init.zsl. do 11 U_run_init.zsl.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 3: the deflate steps' first rt_piece returned [V]: d[k].in = V; on to the second rt_piece.  [Q] is
    s2 = &d[k].flush = sp + 72 + 24 k; the step's cells are named from it (Q - 16 in, Q - 8 out, Q flush). *)
Definition lf_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xin : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= K <= 7 -> Q = bv_unsigned sp + 72 + 24 * K ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d2) sp gp tp t0 t1 t2 (wz K) (wz (7 - K)) (wz (bv_unsigned sp + 440))
                               (wz 65536) a2 a3 a4 a5 a6 a7 (wz Q) (wz 205)
                               (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz K) (wz (7 - K)) (wz V) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d1) fc None m (seg_rom psegs)).

Theorem lf_s3_proof : lf_s3_stmt.
Proof.
  unfold lf_s3_stmt, lf_ret_d1, lf_ret_d2, rt_piece_entry, lf_dtab. intros until V.
  intros SP0 SP1 RK EQ RV CIN MI.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** dflush_of's table read: [0; 1; 2; 3; 5] at b mod 5 *)
Definition lf_dfl (b : Z) : Z := nth (Z.to_nat (b mod 5)) [0; 1; 2; 3; 5] 0.

(** the image computes b mod 5 as b - 5 * ((b * 205) >> 10) in 32-bit arithmetic, then scales it by 4: name the
    scaled index 4 * (b mod 5) (checked on all 256 byte values) *)
Local Ltac lf_idx b :=
  match goal with |- context [wz (?base + ?e)] =>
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
Local Ltac lf_case5 b :=
  let C := fresh "C" in
  assert (C : bv_unsigned b mod 5 = 0 \/ bv_unsigned b mod 5 = 1 \/ bv_unsigned b mod 5 = 2 \/
              bv_unsigned b mod 5 = 3 \/ bv_unsigned b mod 5 = 4)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 5); lia);
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C.

Local Ltac lf_nth :=
  repeat match goal with |- context [nth (Z.to_nat ?c) ?l ?d] =>
    let v := eval vm_compute in (nth (Z.to_nat c) l d) in change (nth (Z.to_nat c) l d) with v end.

(** Segment 4l: the deflate steps' second rt_piece returned [V2]: d[k].out = V2; a flush byte b is read
    (d[k].flush = dflush_of b); steps remain (k < 7): round the loop to the first rt_piece. *)
Definition lf_s4l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= K < 7 -> Q = bv_unsigned sp + 72 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] -> 0 <= P -> P + 1 < 2 ^ 64 -> 1 <= N < 2 ^ 64 ->
    (P + 1 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' a5' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d1) sp gp tp t0 t1 t2 (wz (K + 1)) (wz (7 - (K + 1)))
                               (wz (bv_unsigned sp + 440)) (wz 65536) a2' a3' a4' a5' a6 a7 (wz (Q + 24)) (wz 205)
                               (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ munch [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz K) (wz (7 - K)) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d2) fc None m (seg_rom psegs)).

Theorem lf_s4l_proof : lf_s4l_stmt.
Proof.
  unfold lf_s4l_stmt, lf_ret_d1, lf_ret_d2, rt_piece_entry, lf_dtab. intros until N.
  intros SP0 SP1 RK EQ RV CUR CST CB RP RP1 RN DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 11 zstep.
  lf_idx b. unfold lf_dfl. lf_case5 b; lf_nth.
  all: do 6 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 6 zstep; replace (7 - K + -1) with (7 - (K + 1)) by lia.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; eassumption.
Qed.

(** Segment 4lz: as 4l with the input used up: d[k].flush = 0; round the loop. *)
Definition lf_s4lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K Q V2 P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= K < 7 -> Q = bv_unsigned sp + 72 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_d1) sp gp tp t0 t1 t2 (wz (K + 1)) (wz (7 - (K + 1)))
                               (wz (bv_unsigned sp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (Q + 24)) (wz 205)
                               (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz K) (wz (7 - K)) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d2) fc None m (seg_rom psegs)).

Theorem lf_s4lz_proof : lf_s4lz_stmt.
Proof.
  unfold lf_s4lz_stmt, lf_ret_d1, lf_ret_d2, rt_piece_entry, lf_dtab. intros until P.
  intros SP0 SP1 RK EQ RV CUR CST MI.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  U_run_init.zsl. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 6 zstep. replace (7 - K + -1) with (7 - (K + 1)) by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

(** Segment 4iz: the last deflate step (k = 7) with the input used up: d[7].flush = 0, ni = 1; the inflate steps'
    loop starts (s1 = &i[0].flush, s2 = the loop's end); on to rt_piece(&cur, 65536). *)
Definition lf_s4iz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl xni : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q V2 P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> Q = bv_unsigned sp + 72 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] -> rw_cells psegs m (bv_unsigned sp + 48) [C4 xni] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i1) sp gp tp t0 t1 t2 (wz 8) (wz (bv_unsigned sp + 264))
                               (wz (bv_unsigned sp + 440)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456))
                               (wz lf_itab) (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp + 48) [C4 (wz 1)]
                 /\ munch [(Q + -8, Q + 4); (bv_unsigned sp + 48, bv_unsigned sp + 52)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 7) (wz 0) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d2) fc None m (seg_rom psegs)).

Theorem lf_s4iz_proof : lf_s4iz_stmt.
Proof.
  unfold lf_s4iz_stmt, lf_ret_d2, lf_ret_i1, rt_piece_entry, lf_dtab, lf_itab. intros until P.
  intros SP0 SP1 EQ RV CUR CST CNI MI.
  pose proof (munch_refl [(Q + -8, Q + 4); (bv_unsigned sp + 48, bv_unsigned sp + 52)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  U_run_init.zsl. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 10 U_run_init.zsl.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

(** Segment 4i1: the last deflate step (k = 7) with one byte left: d[7].flush = dflush_of b, ni = 1; the inflate
    steps' loop starts; on to rt_piece(&cur, 65536). *)
Definition lf_s4i1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl xni : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q V2 P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> Q = bv_unsigned sp + 72 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz 1)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] -> rw_cells psegs m (bv_unsigned sp + 48) [C4 xni] ->
    ro_cells psegs m P [C1 b] -> 0 <= P -> P + 1 < 2 ^ 64 ->
    (P + 1 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' a5' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i1) sp gp tp t0 t1 t2 (wz 8) (wz (bv_unsigned sp + 264))
                               (wz (bv_unsigned sp + 440)) (wz 65536) a2' a3' a4' a5' a6 a7 (wz (bv_unsigned sp + 456))
                               (wz lf_itab) (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P + 1)); C8 (wz 0)]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ rw_cells psegs m' (bv_unsigned sp + 48) [C4 (wz 1)]
                 /\ munch [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4);
                           (bv_unsigned sp + 48, bv_unsigned sp + 52)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 7) (wz 0) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d2) fc None m (seg_rom psegs)).

Theorem lf_s4i1_proof : lf_s4i1_stmt.
Proof.
  unfold lf_s4i1_stmt, lf_ret_d2, lf_ret_i1, rt_piece_entry, lf_dtab, lf_itab. intros until P.
  intros SP0 SP1 EQ RV CUR CST CNI CB RP RP1 DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4);
                          (bv_unsigned sp + 48, bv_unsigned sp + 52)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 11 zstep.
  lf_idx b. unfold lf_dfl. lf_case5 b; lf_nth.
  all: do 6 U_run_init.zsl; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: if_cases KB; zify_cond KB; [exfalso; lia|].
  all: zstep; zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: do 10 U_run_init.zsl.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
       split; [eassumption|]; eassumption.
Qed.

(** Segment 4i2: the last deflate step (k = 7) with two or more bytes left: d[7].flush = dflush_of b,
    ni = (b' & 7) + 1; the inflate steps' loop starts; on to rt_piece(&cur, 65536). *)
Definition lf_s4i2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl xni : word)
         (b b' : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q V2 P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> Q = bv_unsigned sp + 72 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] -> rw_cells psegs m (bv_unsigned sp + 48) [C4 xni] ->
    ro_cells psegs m P [C1 b; C1 b'] -> 0 <= P -> P + 2 <= 2 ^ 64 -> 2 <= N < 2 ^ 64 ->
    (P + 2 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' a4' a5' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i1) sp gp tp t0 t1 t2 (wz 8) (wz (bv_unsigned sp + 264))
                               (wz (bv_unsigned sp + 440)) (wz 65536) a2' a3' a4' a5' a6 a7 (wz (bv_unsigned sp + 456))
                               (wz lf_itab) (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P + 2)); C8 (wz (N - 2))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ rw_cells psegs m' (bv_unsigned sp + 48) [C4 (wz (lf_n8 (bv_unsigned b')))]
                 /\ munch [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4);
                           (bv_unsigned sp + 48, bv_unsigned sp + 52)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 7) (wz 0) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz Q)
               (wz 205) (wz (bv_unsigned sp + 56)) (wz lf_dtab) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_d2) fc None m (seg_rom psegs)).

Theorem lf_s4i2_proof : lf_s4i2_stmt.
Proof.
  unfold lf_s4i2_stmt, lf_ret_d2, lf_ret_i1, rt_piece_entry, lf_dtab, lf_itab. intros until N.
  intros SP0 SP1 EQ RV CUR CST CNI CB RP RP1 RN DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4);
                          (bv_unsigned sp + 48, bv_unsigned sp + 52)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 11 zstep.
  lf_idx b. unfold lf_dfl. lf_case5 b; lf_nth.
  all: do 6 U_run_init.zsl; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: if_cases KB; zify_cond KB; [exfalso; lia|].
  all: zstep; zstep; if_cases KC; zify_cond KC; [exfalso; lia|].
  all: do 8 zstep.
  all: do 9 U_run_init.zsl.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
       split; [eassumption|]; eassumption.
Qed.

(** iflush_of's table read: [0; 2; 5; 6; 4] at b mod 5 *)
Definition lf_ifl (b : Z) : Z := nth (Z.to_nat (b mod 5)) [0; 2; 5; 6; 4] 0.

(** Segment 5: the inflate steps' first rt_piece returned [V]: i[j].in = V; on to the second rt_piece.  [Q] is
    s1 = &i[j].flush = sp + 264 + 24 j. *)
Definition lf_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xin : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (J Q V : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= J <= 7 -> Q = bv_unsigned sp + 264 + 24 * J ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i2) sp gp tp t0 t1 t2 s0 (wz Q) (wz (bv_unsigned sp + 440)) (wz 65536)
                               a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab) (wz (bv_unsigned sp + 56))
                               (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz Q) (wz V) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_i1) fc None m (seg_rom psegs)).

Theorem lf_s5_proof : lf_s5_stmt.
Proof.
  unfold lf_s5_stmt, lf_ret_i1, lf_ret_i2, rt_piece_entry, lf_itab. intros until V.
  intros SP0 SP1 RJ EQ RV CIN MI.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 6l: the inflate steps' second rt_piece returned [V2]: i[j].out = V2; a flush byte b is read
    (i[j].flush = iflush_of b); steps remain (j < 7): round the loop to the first rt_piece. *)
Definition lf_s6l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (J Q V2 P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= J < 7 -> Q = bv_unsigned sp + 264 + 24 * J ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] -> 0 <= P -> P + 1 < 2 ^ 64 -> 1 <= N < 2 ^ 64 ->
    (P + 1 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i1) sp gp tp t0 t1 t2 (wz (N - 1)) (wz (Q + 24)) (wz (bv_unsigned sp + 440))
                               (wz 65536) a2' a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
                               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_i2) fc None m (seg_rom psegs)).

Theorem lf_s6l_proof : lf_s6l_stmt.
Proof.
  unfold lf_s6l_stmt, lf_ret_i1, lf_ret_i2, rt_piece_entry, lf_itab. intros until N.
  intros SP0 SP1 RJ EQ RV CUR CST CB RP RP1 RN DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 12 zstep. do 3 zstep.
  lf_idx b. unfold lf_ifl. lf_case5 b; lf_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 3 zstep.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; eassumption.
Qed.

(** Segment 6lz: as 6l with the input used up: i[j].flush = iflush_of 0 = 0; round the loop. *)
Definition lf_s6lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (J Q V2 P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= J < 7 -> Q = bv_unsigned sp + 264 + 24 * J ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lf_ret_i1) sp gp tp t0 t1 t2 (wz 0) (wz (Q + 24)) (wz (bv_unsigned sp + 440))
                               (wz 65536) a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
                               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rt_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_i2) fc None m (seg_rom psegs)).

Theorem lf_s6lz_proof : lf_s6lz_stmt.
Proof.
  unfold lf_s6lz_stmt, lf_ret_i1, lf_ret_i2, rt_piece_entry, lf_itab. intros until P.
  intros SP0 SP1 RJ EQ RV CUR CST MI.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep. do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  if_cases KB; zify_cond KB; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

(** Segment 6x: the last inflate step (j = 7): i[7].out = V2; a flush byte b is read (i[7].flush = iflush_of b);
    the plan is decoded: on to the mode dispatch with s0 = the cursor's length. *)
Definition lf_s6x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q V2 P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> Q = bv_unsigned sp + 264 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] -> 0 <= P -> P + 1 < 2 ^ 64 -> 1 <= N < 2 ^ 64 ->
    (P + 1 <= bv_unsigned sp \/ bv_unsigned sp + 992 <= P) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' a1' a2' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz (N - 1)) (wz (bv_unsigned sp + 456)) a0' a1' a2' a3 a4 a5 a6 a7
                               (wz (bv_unsigned sp + 456)) (wz lf_itab) (wz (bv_unsigned sp + 56)) (wz 205)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lf_dispatch) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 440) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_i2) fc None m (seg_rom psegs)).

Theorem lf_s6x_proof : lf_s6x_stmt.
Proof.
  unfold lf_s6x_stmt, lf_ret_i2, lf_dispatch, lf_itab. intros until N.
  intros SP0 SP1 EQ RV CUR CST CB RP RP1 RN DJ MI.
  pose proof (munch_refl [(bv_unsigned sp + 440, bv_unsigned sp + 456); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 12 zstep. do 3 zstep.
  lf_idx b. unfold lf_ifl. lf_case5 b; lf_nth.
  all: do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: if_cases KB; zify_cond KB; [exfalso; lia|].
  all: subst Q; replace (bv_unsigned sp + 264 + 24 * 7 + 24) with (bv_unsigned sp + 456) by lia.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; eassumption.
Qed.

(** Segment 6xz: as 6x with the input used up: i[7].flush = 0; on to the mode dispatch with s0 = 0. *)
Definition lf_s6xz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xout xfl : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q V2 P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> Q = bv_unsigned sp + 264 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz 0) (wz (bv_unsigned sp + 456)) a0' a1 a2 a3 a4 a5 a6 a7
                               (wz (bv_unsigned sp + 456)) (wz lf_itab) (wz (bv_unsigned sp + 56)) (wz 205)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lf_dispatch) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz Q) (wz V2) a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp + 456)) (wz lf_itab)
               (wz (bv_unsigned sp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_ret_i2) fc None m (seg_rom psegs)).

Theorem lf_s6xz_proof : lf_s6xz_stmt.
Proof.
  unfold lf_s6xz_stmt, lf_ret_i2, lf_dispatch, lf_itab. intros until P.
  intros SP0 SP1 EQ RV CUR CST MI.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep. do 4 zstep; rewrite ?U_run_init.ri_sx32_small in * by lia.
  if_cases KB; zify_cond KB; [exfalso; lia|].
  subst Q. replace (bv_unsigned sp + 264 + 24 * 7 + 24) with (bv_unsigned sp + 456) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Definition lf_cbound : Z := (symaddr Symbols.Plain.s_compressBound).   (* compressBound *)
Definition lf_memchr : Z := (symaddr Symbols.Plain.s_memchr).
Definition lf_ret_cb : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x2ac)%Z).   (* after jal compressBound *)
Definition lf_ret_ri2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x364)%Z).  (* after the whole-file mode's jal run_init *)
Definition lf_ret_mc1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x23c)%Z).  (* after the first jal memchr *)

(** Segment Dw: whole-file mode (file_mode = 0) with at most 2^28 bytes: the one-shot check first; on to
    compressBound(len). *)
Definition lf_dw_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 -> 0 <= N <= 2 ^ 28 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lf_ret_cb) sp gp tp t0 t1 t2 (wz N) (wz P) (wz N) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lf_cbound) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_dispatch) fc None m (seg_rom psegs)).

Theorem lf_dw_proof : lf_dw_stmt.
Proof.
  unfold lf_dw_stmt, lf_dispatch, lf_ret_cb, lf_cbound. intros until N.
  intros SP0 SP1 CUR CFM RP RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Dwb: whole-file mode with more than 2^28 bytes: no one-shot check; on to run_init(&r, &plan). *)
Definition lf_dwb_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 -> 2 ^ 28 < N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lf_ret_ri2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz (bv_unsigned sp + 8)) a2 a3 a4
                               a5 a6 a7 s2 (wz (bv_unsigned sp + 8)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_dispatch) fc None m (seg_rom psegs)).

Theorem lf_dwb_proof : lf_dwb_stmt.
Proof.
  unfold lf_dwb_stmt, lf_dispatch, lf_ret_ri2, run_init_entry. intros until N.
  intros SP0 SP1 CUR CFM RP RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Df0: streaming-file mode (file_mode != 0) with no path bytes left: LLVMFuzzerTestOneInput returns 0.
    No memory is touched; the frame is released. *)
Definition lf_df0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk1 jk2 jk3 : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo P FM : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      ([CB 36 jk1; C4 (wz FM); CB 400 jk2; C8 (wz P); C8 (wz 0); CB 456 jk3]
         ++ lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) ->
    1 <= FM < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 0) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_dispatch) fc None m (seg_rom psegs)).

Theorem lf_df0_proof : lf_df0_stmt.
Proof.
  unfold lf_df0_stmt, lf_dispatch, lf_saved. intros until FM.
  intros ST LO FR RFM MI. cbn [app] in FR.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment Df: streaming-file mode with path bytes left: on to memchr(path, '/', len). *)
Definition lf_df_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P N FM : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 440) [C8 (wz P); C8 (wz N)] -> ro_cells psegs m (bv_unsigned sp + 36) [C4 (wz FM)] ->
    1 <= FM < 2 ^ 31 -> 0 <= P < 2 ^ 64 -> 1 <= N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lf_ret_mc1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lf_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lf_dispatch) fc None m (seg_rom psegs)).

Theorem lf_df_proof : lf_df_stmt.
Proof.
  unfold lf_df_stmt, lf_dispatch, lf_ret_mc1, lf_memchr. intros until FM.
  intros SP0 SP1 CUR CFM RFM RP RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.
