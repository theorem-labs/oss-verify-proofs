(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_rt_entry_plan.v: LLVMFuzzerTestOneInput.plan's statements for zlib-compress_roundtrip_full_fuzzer-repro-asan, written by a STATEMENT unit from the frozen plain file U_rt_entry_plan.v (md5                                 ).
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): an input byte or table entry read under `acc` may take ASan's
   partial-granule check, which leaves (address & 7) [+ 3] in a scratch register (a3 for the input bytes, a2 for
   the tables).  The posts that kept that register now leave it existential.
             (             group A1,           ): PORTED to the v6 harness (the release build; LLVMFuzzerTestOneInput
   changed: the file-mode pass).  Every program point is written as symbol + offset of the v6 asan build
   (ZL2W/RtSymsA, generated from the unstripped ELF; [symaddr] elaborates to the number).  What the v6 code forces,
   and nothing else: the ASan frame is 1568 bytes (196 shadow bytes; __asan_stack_malloc_5 / _free_5), the plan
   sits at FR + 1072 (was + 896; the plan's 54 shadow bytes at shad FR + 134), the locals at S1 hold 8 = FR + 688,
   16 = FR + 512, 24 = FR + 528, 32 = FR + 416, 40 = FR + 480, 48 = &plan.d (and 0 = the fake-stack frame in the
   whole-file mode); and the registers: the shadow offset SHB in s5 (was s11), FR in s11, size / data in s2 / s6 up to
   the frame, the fake-stack frame (or 0) in s4 throughout; in the step loops s6 = FR + 32, s8 = 205, s9 = the
   table, s10 = FR + 448.

   ASan image, LLVMFuzzerTestOneInput at LLVMFuzzerTestOneInput + 0x0.  Layout: the 192-byte save frame at SP0 - 192
   (      cell first), sp realigned to 32 (S1 = (SP0 - 192) & -32).  The 1568-byte ASan frame FR (aligned 32): the
   fake stack frame (use-after-return flag = 1, a0 = FF <> 0: segment 1f) or the real stack FR = S1 - 1568 (a0 = 0:
   1r).  In it: the rt_run at FR + 32, uncompress2's lengths at FR + 416 / FR + 448, the file mode's buffers at
   FR + 480 .. FR + 1072, the rt_plan at FR + 1072 (as plain's plan: file_mode 28, finish_last 32, nd 36, ni 40,
   d[8] 48, i[8] 240).  s3 = shad FR is the frame's shadow base, s5 = SHB.  The data bytes and the tables are read
   behind ASan's shadow checks ([acc] premises); the frame's own accesses are unchecked.
   Extra segments beyond the plain 19: 1f / 1r (the two arms of the fake-stack call, the plain's segment 1 being cut at
   that call) and Df0xf / Df0xr (the exit after the frame release). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.Byte_stores.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** Program points of the v6 asan build: the returns after each call of LLVMFuzzerTestOneInput.plan, and the callees. *)
Definition lfa_ret_fsm : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x74).   (* after jal __asan_stack_malloc_5 *)
Definition lfa_fsm : Z := symaddr (RtSymsA.s___asan_stack_malloc_5 + 0x0).
Definition lfa_ret_sd : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x500).   (* after jal rt_settings_decode *)
Definition lfa_ret_d1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x5f4).   (* after the deflate steps' first rt_piece *)
Definition lfa_ret_d2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x604).   (* after the deflate steps' second rt_piece *)
Definition lfa_ret_i1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x710).   (* after the inflate steps' first rt_piece *)
Definition lfa_ret_i2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x720).   (* after the inflate steps' second rt_piece *)
Definition lfa_dispatch : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x7c0). (* the mode dispatch after the plan *)
Definition lfa_empty : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput_empty + 0x0). (* the static the harness reads when data is NULL *)
Definition lfa_dtab : Z := symaddr (RtSymsA.s_rt_deflate_flush_f + 0x0).          (* dflush_of's table *)
Definition lfa_itab : Z := symaddr (RtSymsA.s_rt_inflate_flush_f + 0x0).          (* iflush_of's table *)
Definition lfa_cbound : Z := symaddr (RtSymsA.s_compressBound + 0x0).
Definition lfa_memchr : Z := symaddr (RtSymsA.s___wrap_memchr + 0x0).
Definition lfa_ret_cb : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x834).   (* after jal compressBound *)
Definition lfa_ret_ri2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x9bc).  (* after the whole-file mode's jal run_init *)
Definition lfa_ret_mc1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x7e8).  (* after the first jal memchr *)
Definition lfa_fsfree : Z := symaddr (RtSymsA.s___asan_stack_free_5 + 0x0).       (* release of the fake-stack frame *)
Definition lfa_ret_ff : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcc4).   (* after jal __asan_stack_free_5 *)
Definition lfa_memset : Z := symaddr (RtSymsA.s___asan_set_shadow_00 + 0x0).      (* release of the real-stack frame: clears its 196 shadow bytes *)
Definition lfa_ret_ms : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcd4).   (* after jal __asan_set_shadow_00 *)
Definition lfa_flag_got : Z := symaddr (RtSymsA.sec_got + 0xb8).                  (* GOT cell: address of ASan's use-after-return flag *)
Definition lfa_desc : Z := symaddr (RtSymsA.sec_rodata + 0xf6d2).                 (* the frame's description string *)
Definition lfa_entry_pc : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x0).   (* the pc the frame header records *)

Definition lfa_saves (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the stack words at S1: [pad] bytes of alignment slack, then the 192-byte save frame *)
Definition lfa_top_in (pad : Z) (jx : list byte) (saves : list cell) : list cell :=
  CB (Z.to_nat (pad + 88)) jx :: saves.
Definition lfa_top_mid (pad : Z) (jA : list byte) (l56 l64 l72 l80 : word) (jg : list byte) (saves : list cell) : list cell :=
  CB 56 jA :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: saves.
Definition lfa_top_end (pad : Z) (jA : list byte) (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) (jg : list byte)
  (saves : list cell) : list cell :=
  CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
  :: CB (Z.to_nat pad) jg :: saves.

(** the cursor the harness starts from: data, or the empty static when data is NULL (then size counts as 0) *)
Definition lfa_p0 (D : Z) : Z := if D =? 0 then lfa_empty else D.

Definition lfa_b (x : Z) : byte := Z_to_bv 8 x.
(** the frame's 196 shadow bytes after the prologue: 0xf1 left redzone, 0xf8 (stack after return) on the run /
    lengths / file buffers / stat buffer / file run, 0xf2 between them, the plan's 54 granules unpoisoned (0), 0xf3
    right redzone *)
Definition lfa_sh_in : list byte :=
  map lfa_b (repeat 241 4 ++ repeat 248 40 ++ repeat 242 8 ++ [248; 242; 242; 242; 248; 242; 242; 242; 248; 242; 242; 242; 248; 242]
             ++ repeat 248 16 ++ repeat 242 4 ++ repeat 248 40 ++ repeat 242 8 ++ repeat 0 54 ++ repeat 243 8).
Definition lfa_sh_cells : list cell := map C1 lfa_sh_in.

(** the byte ranges (start, length) [R] read lie apart from those [W] written *)
Definition lfa_apart (R W : list (Z * Z)) : Prop :=
  forall r w, In r R -> In w W -> fst r + snd r <= fst w \/ fst w + snd w <= fst r.

(** the frame's geometry: aligned, in range, apart from the locals at S1, its shadow apart from both *)
Definition lfa_geo (S1 FR : Z) : Prop :=
  0 <= S1 /\ S1 + 88 <= 2 ^ 64 /\ 0 <= FR /\ FR + 1568 <= 2 ^ 64 /\ FR mod 32 = 0 /\
  (FR + 1568 <= S1 \/ S1 + 88 <= FR) /\ lfa_apart [(shad FR, 196)] [(FR, 1568); (S1, 88)].

Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.
Lemma lfa_shb_itab : Z.shiftr lfa_itab 3 + SHB = symaddr (Z.shiftr RtSymsA.s_rt_inflate_flush_f 3 + 2147450880).
Proof. reflexivity. Qed.
(** an equation on byte values, by computing both sides on all of them *)
Lemma lfa_all256 : forall f g : Z -> Z, forallb (fun n => f (Z.of_nat n) =? g (Z.of_nat n)) (seq 0 256) = true ->
  forall x, 0 <= x < 256 -> f x = g x.
Proof.
  intros f g H x Hx. rewrite forallb_forall in H. rewrite <- (Z2Nat.id x) by lia. apply Z.eqb_eq, H, in_seq. lia.
Qed.
Local Ltac lf_idx b :=
  match goal with |- context [wz (?base + ?e)] =>
    lazymatch e with context [bv_unsigned b] =>
      let E := fresh "E" in
      assert (E : e = 4 * (bv_unsigned b mod 5));
      [ let F := lazymatch (eval pattern (bv_unsigned b) in e) with ?F _ => F end in
        apply (lfa_all256 F (fun x => 4 * (x mod 5)));
        [ vm_compute; reflexivity | exact (bv_unsigned_in_range 8 b) ]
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

(** a closed shadow address (v + SHB, v a number) in the goal or in hypothesis H, computed to its number *)
Local Ltac lf_sh_goal :=
  try match goal with |- context [wz (?v + SHB)] =>
    let w := eval vm_compute in (v + SHB) in replace (v + SHB) with w by reflexivity end.

Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].
Ltac lfa_chk_lits OK x :=
  let Eb := fresh "Eb" in
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst x;
  [ | assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by lia;
      destruct KK as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]] ].

(** ASan's one-byte test of the input byte at [p] (p in a0, SHB in s5): srl / add / lb / bnez at [pc0], the slow
    path (p & 7 < shadow) rejoining at [pc0 + 16], the load. *)

(** ASan's test of the inflate steps' input byte at [p] (LLVMFuzzerTestOneInput + 0x730 .. + 0x73c, slow path
    + 0x7b4) *)
Lemma lfa_chk_in : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
  0 <= p -> p + 1 <= 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
  evt psegs (fun ms' => exists a2' a3' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x740))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x730))) fc None m (seg_rom psegs)).
Proof.
  intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  lfa_chk_lits OK b.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA;
      [ first [ exfalso; lia | vm_compute in KA; exfalso; lia ] |].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA;
       [ | first [ exfalso; lia | vm_compute in KA; exfalso; lia ] ];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

(** the nd byte (+ 0x55c .. + 0x568, slow path + 0x11e0) *)
Lemma lfa_chk_in_s2b : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
  0 <= p -> p + 1 <= 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
  evt psegs (fun ms' => exists a2' a3' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x56c))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x55c))) fc None m (seg_rom psegs)).
Proof.
  intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  lfa_chk_lits OK b.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA;
      [ first [ exfalso; lia | vm_compute in KA; exfalso; lia ] |].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA;
       [ | first [ exfalso; lia | vm_compute in KA; exfalso; lia ] ];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

(** the mode byte (+ 0x50c .. + 0x518, slow path + 0x11d4) *)
Lemma lfa_chk_in_s2 : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
  0 <= p -> p + 1 <= 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
  evt psegs (fun ms' => exists a2' a3' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x51c))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x50c))) fc None m (seg_rom psegs)).
Proof.
  intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  lfa_chk_lits OK b.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA;
      [ first [ exfalso; lia | vm_compute in KA; exfalso; lia ] |].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA;
       [ | first [ exfalso; lia | vm_compute in KA; exfalso; lia ] ];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

(** the deflate steps' input byte (+ 0x614 .. + 0x620, slow path + 0x69c) *)
Lemma lfa_chk_in_d : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
  0 <= p -> p + 1 <= 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
  evt psegs (fun ms' => exists a2' a3' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x624))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x614))) fc None m (seg_rom psegs)).
Proof.
  intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  lfa_chk_lits OK b.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA;
      [ first [ exfalso; lia | vm_compute in KA; exfalso; lia ] |].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA;
       [ | first [ exfalso; lia | vm_compute in KA; exfalso; lia ] ];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

Lemma lfa_shb_dtab : Z.shiftr lfa_dtab 3 + SHB = symaddr (Z.shiftr RtSymsA.s_rt_deflate_flush_f 3 + 2147450880).
Proof. reflexivity. Qed.
Lemma lfa_le1_m8 : le1 (wz (-8)) = [Z_to_bv 8 248].
Proof.
  first [ reflexivity | vm_compute; reflexivity
        | unfold le1; cbn; f_equal; apply bv_eq; vm_compute; reflexivity ].
Qed.
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

(** byte blocks as single-byte cells *)
Lemma lfa_c1_bytes : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma lfa_c1_size : forall bs, cells_size (map C1 bs) = length bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma lfa_c1_wf : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I|]. split; [exact I|exact IH]. Qed.
Lemma lfa_cb_to_c1 : forall segs m A n bs, rw_cells segs m A [CB n bs] ->
  length bs = n /\ rw_cells segs m A (map C1 bs).
Proof.
  intros segs m A n bs [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  cbn [cells_bytes cbytes cells_size csize] in Hb, Hw. rewrite app_nil_r in Hb. rewrite Nat.add_0_r in Hw.
  split; [exact Hl|]. split; [split|].
  - apply lfa_c1_wf.
  - rewrite lfa_c1_bytes. exact Hb.
  - rewrite lfa_c1_size, Hl. exact Hw.
Qed.
Lemma lfa_c1_to_cb : forall segs m A bs, rw_cells segs m A (map C1 bs) -> rw_cells segs m A [CB (length bs) bs].
Proof.
  intros segs m A bs [[_ Hb] Hw]. rewrite lfa_c1_bytes in Hb. rewrite lfa_c1_size in Hw.
  split; [split|].
  - cbn. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Hw.
Qed.

Lemma lfa_cells_mid : forall segs m A pre mid post, cells_at segs m A (pre ++ mid ++ post) ->
  cells_at segs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros segs m A pre mid post [Hwf Hb].
  apply cells_wf_app in Hwf as [Wp Wr]. apply cells_wf_app in Wr as [Wm Wq].
  split; [exact Wm|].
  unfold bytes_at in Hb |- *. destruct Hb as (H0 & H1 & H2).
  rewrite !cells_bytes_app, !app_length in H1.
  rewrite <- (cells_bytes_length pre Wp).
  split; [lia|]. split; [lia|].
  intros i Hi.
  assert (Hi2 : (length (cells_bytes pre) + i < length (cells_bytes (pre ++ mid ++ post)))%nat)
    by (rewrite !cells_bytes_app, !app_length; lia).
  specialize (H2 _ Hi2).
  rewrite !cells_bytes_app in H2.
  rewrite nth_error_app2 in H2 by lia.
  replace (length (cells_bytes pre) + i - length (cells_bytes pre))%nat with i in H2 by lia.
  rewrite nth_error_app1 in H2 by lia.
  rewrite <- H2. f_equal. f_equal. lia.
Qed.

(** the 32-alignment mask: x & -32 lies in [x - 31, x] *)
Lemma lfa_land32 : forall x : Z, x - 31 <= Z.land x (-32) <= x.
Proof.
  intros x.
  assert (E : Z.land x (-32) = x - Z.land x 31).
  { replace (-32) with (Z.lnot 31) by reflexivity.
    rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land x 31 = x mod 32).
  { replace 31 with (Z.ones 5) by reflexivity.
    rewrite Z.land_ones by lia. reflexivity. }
  pose proof (Z.mod_pos_bound x 32 ltac:(lia)).
  lia.
Qed.

(** Segment 1: entry up to the fake-stack call __asan_stack_malloc_5(1568): the 192-byte save frame is carved (sd zero,0(sp)       first), sp is realigned to 32 (S1), size / data move to s2 / s6, the runtime's use-after-return flag is read through the GOT and found 1 (a premise cell), the shadow offset is loaded into s5. *)
Definition lfa_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo D SZ S1 FA : Z),
    stk psegs m lo (bv_unsigned sp) ->
    S1 = Z.land (bv_unsigned sp - 192) (-32) ->
    lo <= S1 - 4096 ->
    rta_shadow_dyn + 8 <= lo ->
    bv_unsigned sp <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    rta_shadow_cells m ->
    ro_cells psegs m lfa_flag_got [C8 (wz FA)] ->
    ro_cells psegs m FA [C4 (wz 1)] ->
    0 <= FA < 2 ^ 64 ->
    (FA + 4 <= lo \/ bv_unsigned sp <= FA) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jx : list byte) (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_fsm)) (wz (S1)) gp tp t0 t1 t2 sp (wz (S1)) (wz 1568) (wz rta_shadow_dyn) (wz 1) a3 a4 a5 a6 a7 (wz (SZ)) s3 s4 (wz SHB) (wz (D)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lfa_fsm) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' S1 (lfa_top_in (bv_unsigned sp - 192 - S1) jx (lfa_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
                 /\ stk psegs m' lo S1
                 /\ munch [(S1, bv_unsigned sp)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (D)) (wz (SZ)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_entry_entry) fc None m (seg_rom psegs)).

Lemma lfa_rw_app : forall segs m A cs1 cs2, rw_cells segs m A cs1 ->
  rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite L1. exact B2.
  - rewrite cells_size_app. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.
Lemma lfa_rw_regroup : forall segs m A cs cs', rw_cells segs m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs -> rw_cells segs m A cs'.
Proof. intros segs m A cs cs' [[W B] R] W' Eb Es. split; [split; [exact W'|rewrite Eb; exact B]|rewrite Es; exact R]. Qed.
Lemma lfa_top_merge : forall segs m S1 pad jp cs8 cs,
  0 <= pad ->
  rw_cells segs m S1 [CB (Z.to_nat pad) jp] ->
  rw_cells segs m (S1 + pad) (cs8 ++ cs) ->
  cells_wf cs8 -> cells_size cs8 = 88%nat ->
  rw_cells segs m S1 (CB (Z.to_nat (pad + 88)) (jp ++ cells_bytes cs8) :: cs).
Proof.
  intros segs m S1 pad jp cs8 cs Hp R1 R2 W8 S8.
  pose proof R1 as [[W1 _] _]. cbn [cells_wf cell_wf] in W1. destruct W1 as [L1 _].
  assert (R3 : rw_cells segs m S1 ([CB (Z.to_nat pad) jp] ++ (cs8 ++ cs))).
  { apply lfa_rw_app; [exact R1|]. cbn [cells_size csize].
    replace (S1 + Z.of_nat (Z.to_nat pad + 0)) with (S1 + pad) by lia. exact R2. }
  eapply lfa_rw_regroup; [exact R3| | |].
  - cbn [cells_wf cell_wf]. pose proof R2 as [[W2 _] _]. apply cells_wf_app in W2 as [_ Wc]. split; [|exact Wc].
    rewrite app_length, (cells_bytes_length cs8 W8). lia.
  - cbn [app cells_bytes cbytes]. rewrite cells_bytes_app, app_assoc. reflexivity.
  - cbn [app cells_size csize]. rewrite cells_size_app, S8. lia.
Qed.

Lemma lfa_land_m32 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = Z.land x (-32).
Proof.
  intros x Hx.
  assert (A : Z.land x 18446744073709551584 = 32 * (x / 32)).
  { change 18446744073709551584 with (Z.ldiff (Z.ones 64) (Z.ones 5)).
    rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
    rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
    change (2^5) with 32. lia. }
  assert (E : Z.land x (-32) = x - Z.land x 31).
  { replace (-32) with (Z.lnot 31) by reflexivity.
    rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land x 31 = x mod 32).
  { replace 31 with (Z.ones 5) by reflexivity.
    rewrite Z.land_ones by lia. reflexivity. }
  rewrite A, E, L. pose proof (Z.div_mod x 32 ltac:(lia)). lia.
Qed.

Theorem lfa_s1_proof : lfa_s1_stmt.
Proof.
  unfold lfa_s1_stmt, rta_entry_entry, lfa_ret_fsm, lfa_fsm. intros until FA.
  intros ST S1EQ LO SHD BND DZ SZB RSC FLG FAC FA0 FAP MI.
  pose proof (lfa_land32 (bv_unsigned sp - 192)) as PB. rewrite <- S1EQ in PB.
  destruct RSC as [G1 G2].
  unfold rta_got_shadow, rta_shadow_dyn in G1, G2, SHD. unfold rta_shadow_dyn. unfold lfa_flag_got in FLG.
  pose proof (munch_refl [(S1, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 192%nat ST.
  do 24 zsl.
  let g1 := eval vm_compute in lfa_flag_got in
  let g2 := eval vm_compute in rta_got_shadow in
  repeat match goal with
         | H : ro_cells _ _ ?a _ |- _ => first [ constr_eq a g1 | constr_eq a g2 ]; clear H
         end.
  zsl.
  zsl.
  zsl.
  assert (KZ : bv_eqb (sx32 (wz 1)) (wz 0) = false) by (vm_compute; reflexivity). rewrite KZ.
  zsl.
  zsl.
  lazymatch goal with
  | STx : stk psegs ?mm lo ?hi |- _ =>
      destruct (stk_carve psegs mm lo hi (Z.to_nat (bv_unsigned sp - 192 - S1)) STx ltac:(lia)) as [ST2 [jp FRP]];
      assert (E1 : hi - Z.of_nat (Z.to_nat (bv_unsigned sp - 192 - S1)) = S1) by lia;
      rewrite E1 in ST2, FRP; clear STx
  end.
  rewrite (lfa_land_m32 (bv_unsigned sp + -192)) by lia. rewrite <- S1EQ.
  replace (sx32 (wz 1)) with (wz 1) by (vm_compute; reflexivity).
  repeat match goal with z := zhandle _ |- _ => subst z end.
  unfold zhandle in *.
  apply evt_done. eexists. eexists. split; [reflexivity|].
  split.
  { unfold lfa_top_in, lfa_saves.
    lazymatch goal with
    | FRx : rw_cells psegs _ (bv_unsigned sp + -192) (?c1 :: ?c2 :: _) |- _ =>
        pose proof FRx as [[Wx _] _]; cbn [cells_wf cell_wf] in Wx;
        eapply (lfa_top_merge psegs _ S1 _ jp [c1; c2]); [lia | exact FRP | | cbn [cells_wf cell_wf]; tauto | reflexivity];
        match goal with |- rw_cells _ _ ?aa _ => replace aa with (bv_unsigned sp + -192) by lia end; exact FRx
    end. }
  split; [exact ST2|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 1f: the fake-stack call returned a nonzero frame FF (the use-after-return arm): the 1568-byte frame is the fake frame FF (no stack       loop); FF is kept in s4 and s11; its header (0x41b58ab3, the description lfa_desc, the pc lfa_entry_pc) is stored, the redzones are poisoned through the shadow (196 shadow bytes at shad FF: lfa_sh_in, the plan's 54 bytes cleared), the cursor is set (data, or the empty static when data is NULL; then size counts as 0); on to rt_settings_decode(&cur, &plan). *)
Definition lfa_arm_s1f : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo D SZ S1 SP0 FF : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem) (ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0 : word) (jx jsh jf : list byte),
    stk psegs m lo S1 ->
    S1 = Z.land (SP0 - 192) (-32) ->
    SP0 <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    0 < FF ->
    FF + 1568 <= 2 ^ 64 ->
    FF mod 32 = 0 ->
    (FF + 1568 <= lo \/ SP0 <= FF) ->
    rw_cells psegs m S1 (lfa_top_in (SP0 - 192 - S1) jx (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)) ->
    rw_cells psegs m FF [CB 1568 jf] ->
    rw_cells psegs m (shad FF) [CB 196 jsh] ->
    lfa_apart [(shad FF, 196)] [(FF, 1568); (lo, SP0 - lo)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jf' jA jg : list byte) (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_sd)) (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (S1 + 72)) (wz (FF + 1072)) (wz (-13)) (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz (SZ)) (wz (shad FF)) (wz FF) (wz SHB) (wz (lfa_p0 D)) s7 s8 s9 s10 (wz (FF)) t3 t4 t5 t6)
                          F (wz rta_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad FF) lfa_sh_cells
                 /\ rw_cells psegs m' FF ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
                 /\ rw_cells psegs m' S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FF + 1072)) (wz FF) (wz (lfa_p0 D)) (wz (lf_n0 D SZ)) jg (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0))
                 /\ stk psegs m' lo S1
                 /\ munch [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (FF)) a1 a2 a3 a4 a5 a6 a7 (wz (SZ)) s3 s4 (wz SHB) (wz (D)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_fsm) fc None m (seg_rom psegs)).

(** Segment 1r: the fake-stack call returned 0 (the real-stack fallback): the 1568-byte frame FR = S1 - 1568 is carved on the stack by the       loop (one iteration: sd zero at S1 - 4096, the       cell; then sp = FR); s4 = 0, FR in s11; header, redzone poisoning (196 shadow bytes at shad FR: lfa_sh_in) and cursor as in 1f; on to rt_settings_decode(&cur, &plan). *)
Definition lfa_arm_s1r : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo D SZ S1 SP0 FR : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem) (ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0 xp : word) (jx jsh : list byte),
    stk psegs m lo S1 ->
    S1 = Z.land (SP0 - 192) (-32) ->
    FR = S1 - 1568 ->
    lo <= S1 - 4096 ->
    SP0 <= 2 ^ 64 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    rw_cells psegs m (S1 - 4096) [C8 xp] ->
    rw_cells psegs m S1 (lfa_top_in (SP0 - 192 - S1) jx (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)) ->
    rw_cells psegs m (shad FR) [CB 196 jsh] ->
    shad FR + 196 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jf' jA jg : list byte) (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_sd)) (wz (FR)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13)) (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz (SZ)) (wz (shad FR)) (wz 0) (wz SHB) (wz (lfa_p0 D)) s7 s8 s9 s10 (wz (FR)) t3 t4 t5 t6)
                          F (wz rta_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 - 4096) [C8 (wz 0)]
                 /\ rw_cells psegs m' (shad FR) lfa_sh_cells
                 /\ rw_cells psegs m' FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
                 /\ rw_cells psegs m' S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz (lfa_p0 D)) (wz (lf_n0 D SZ)) jg (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0))
                 /\ stk psegs m' lo FR
                 /\ munch [(S1 - 4096, S1 - 4088); (FR, FR + 24); (shad FR, shad FR + 196); (S1 + 56, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (SZ)) s3 s4 (wz SHB) (wz (D)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_fsm) fc None m (seg_rom psegs)).

(** Segment 2b: rt_settings_decode returned with at least two bytes left: the mode byte b0 and nd = (b1 & 7) + 1 are read (each byte behind ASan's shadow check [acc]); the frame's addresses go to the locals 8 .. 48; the deflate steps' loop starts (s2 = &d[0].flush, s7 = 8 left, s8 = 205, s9 = the table, s10 = FR + 448, s6 = FR + 32); on to rt_piece(&cur, 65536). *)
Definition lfa_s2b_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
         (x0 x1 x2 x8 x16 x24 x32 x40 x48 : word) (b0 b1 : byte) (S1 FR P1 N1 : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    rw_cells psegs m (S1 + 8) [C8 x8; C8 x16; C8 x24; C8 x32; C8 x40; C8 x48; C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz P1); C8 (wz N1)] ->
    rw_cells psegs m ((FR + 1072) + 28) [C4 x0; C4 x1; C4 x2] ->
    ro_cells psegs m P1 [C1 b0; C1 b1] ->
    acc psegs m P1 2 ->
    0 <= P1 ->
    P1 + 2 <= 2 ^ 64 ->
    2 <= N1 < 2 ^ 64 ->
    lfa_apart [(P1, 2); (shad P1, 2)] [((FR + 1072) + 28, 12); (S1 + 8, 80)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) (wz (bv_unsigned b1)) a3' a4 a5 a6 a7 (wz (FR + 1072 + 64)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 8) [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz (P1 + 2)); C8 (wz (N1 - 2))]
                 /\ rw_cells psegs m' ((FR + 1072) + 28) [C4 (wz (lf_fm (bv_unsigned b0))); C4 (wz (lf_fl (bv_unsigned b0))); C4 (wz (lf_n8 (bv_unsigned b1)))]
                 /\ munch [((FR + 1072) + 28, (FR + 1072) + 40); (S1 + 8, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) s6 s7 s8 s9 s10 (wz (FR)) t3 t4 t5 t6)
          F (wz lfa_ret_sd) fc None m (seg_rom psegs)).

Theorem lfa_s2b_proof : lfa_s2b_stmt.
Proof.
  unfold lfa_s2b_stmt, lfa_ret_sd, lfa_ret_d1, lfa_dtab. intros until m.
  intros GEO CUR CPL CB AC RP RP2 RN AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P1, 2) (FR + 1072 + 28, 12) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P1, 2) (S1 + 8, 80) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P1, 2) (FR + 1072 + 28, 12) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P1, 2) (S1 + 8, 80) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  cbn [fst snd] in D1, D2, D3, D4. clear AP.
  destruct (acc_cell psegs m P1 2 0 AC ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  destruct (acc_cell psegs m P1 2 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
  assert (ES1 : Z.shiftr (P1 + 1) 3 = (P1 + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ES0 : Z.shiftr P1 3 = P1 / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EL : P1 / 8 <= (P1 + 1) / 8 <= P1 / 8 + 1) by (split; [apply Z.div_le_mono; lia | ];
    pose proof (Z.div_mod P1 8 ltac:(lia)); pose proof (Z.mod_pos_bound P1 8 ltac:(lia));
    pose proof (Z.div_mod (P1+1) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (P1+1) 8 ltac:(lia)); lia).
  unfold shad in D3, D4.
  replace (FR + 1072 + 28) with (FR + 1100) in CPL, D1, D3 by lia.
  pose proof (munch_refl [(FR + 1100, FR + 1112); (S1 + 8, S1 + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_s2; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  idtac "S2B_A".
  do 14 U_run_init.zsl.
  if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_s2b; [lia | lia | exact SB1 | exact OK1] |].
  intros ms' (a2'' & a3'' & ->).
  idtac "S2B_B".
  do 8 U_run_init.zsl.
  do 25 U_run_init.zsl.
  idtac "S2B_C".
  pose proof (bv_unsigned_in_range 8 b0) as HB0. unfold bv_modulus in HB0.
  change (2 ^ Z.of_N 8) with 256 in HB0.
  rewrite (lf_fl_eq (bv_unsigned b0)) in * by lia.
  unfold lf_fm, lf_n8 in *.
  replace (FR + 1072 + 28) with (FR + 1100) by lia.
  replace (FR + 1072 + 40) with (FR + 1112) by lia.
  replace (N1 + -1 + -1) with (N1 - 2) in * by lia.
  replace (P1 + 1 + 1) with (P1 + 2) in * by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 2a: rt_settings_decode returned with one byte left: the mode byte is read, nd = 1; the locals and the deflate steps' loop as in 2b; on to rt_piece(&cur, 65536). *)
Definition lfa_s2a_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
         (x0 x1 x2 x8 x16 x24 x32 x40 x48 : word) (b0 : byte) (S1 FR P1 N1 : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    rw_cells psegs m (S1 + 8) [C8 x8; C8 x16; C8 x24; C8 x32; C8 x40; C8 x48; C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz P1); C8 (wz N1)] ->
    rw_cells psegs m ((FR + 1072) + 28) [C4 x0; C4 x1; C4 x2] ->
    ro_cells psegs m P1 [C1 b0] ->
    acc psegs m P1 1 ->
    0 <= P1 ->
    P1 + 1 <= 2 ^ 64 ->
    N1 = 1 ->
    lfa_apart [(P1, 1); (shad P1, 1)] [((FR + 1072) + 28, 12); (S1 + 8, 80)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) (wz (lf_fl (bv_unsigned b0))) a3' a4 a5 a6 a7 (wz (FR + 1072 + 64)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 8) [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz (P1 + 1)); C8 (wz (N1 - 1))]
                 /\ rw_cells psegs m' ((FR + 1072) + 28) [C4 (wz (lf_fm (bv_unsigned b0))); C4 (wz (lf_fl (bv_unsigned b0))); C4 (wz 1)]
                 /\ munch [((FR + 1072) + 28, (FR + 1072) + 40); (S1 + 8, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) s6 s7 s8 s9 s10 (wz (FR)) t3 t4 t5 t6)
          F (wz lfa_ret_sd) fc None m (seg_rom psegs)).

Theorem lfa_s2a_proof : lfa_s2a_stmt.
Proof.
  unfold lfa_s2a_stmt, lfa_ret_sd, lfa_ret_d1, lfa_dtab. intros until m.
  intros GEO CUR CPL CB AC RP RP2 RN AP MI. subst N1.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P1, 1) (FR + 1072 + 28, 12) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P1, 1) (S1 + 8, 80) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P1, 1) (FR + 1072 + 28, 12) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P1, 1) (S1 + 8, 80) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  cbn [fst snd] in D1, D2, D3, D4. clear AP.
  destruct (acc_cell psegs m P1 1 0 AC ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  assert (ED3 : shad P1 = Z.shiftr P1 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  replace (FR + 1072 + 28) with (FR + 1100) in CPL, D1, D3 by lia.
  pose proof (munch_refl [(FR + 1100, FR + 1112); (S1 + 8, S1 + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  idtac "S2A_A".
  eapply evt_cut; [eapply lfa_chk_in_s2; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 14 U_run_init.zsl.
  idtac "S2A_B".
  if_cases KB; zify_cond KB; [|exfalso; lia].
  do 26 U_run_init.zsl.
  idtac "S2A_C".
  pose proof (bv_unsigned_in_range 8 b0) as HB0. unfold bv_modulus in HB0.
  change (2 ^ Z.of_N 8) with 256 in HB0.
  rewrite (lf_fl_eq (bv_unsigned b0)) in * by lia.
  unfold lf_fm. change (1 - 1) with 0.
  replace (FR + 1072 + 28) with (FR + 1100) by lia.
  replace (FR + 1072 + 40) with (FR + 1112) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 2z: rt_settings_decode returned with no byte left: file_mode = finish_last = 0, nd = 1; the locals and the deflate steps' loop as in 2b (a3 = FR + 448); on to rt_piece(&cur, 65536). *)
Definition lfa_s2z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
         (x0 x1 x2 x8 x16 x24 x32 x40 x48 : word) (S1 FR P1 N1 : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    rw_cells psegs m (S1 + 8) [C8 x8; C8 x16; C8 x24; C8 x32; C8 x40; C8 x48; C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz P1); C8 (wz N1)] ->
    rw_cells psegs m ((FR + 1072) + 28) [C4 x0; C4 x1; C4 x2] ->
    0 <= P1 < 2 ^ 64 ->
    N1 = 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) (wz 0) (wz (FR + 448)) a4 a5 a6 a7 (wz (FR + 1072 + 64)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 8) [C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416)); C8 (wz (FR + 480)); C8 (wz (FR + 1072 + 48)); C8 (wz (FR + 1072)); C8 (wz FR); C8 (wz (P1)); C8 (wz (N1))]
                 /\ rw_cells psegs m' ((FR + 1072) + 28) [C4 (wz 0); C4 (wz 0); C4 (wz 1)]
                 /\ munch [((FR + 1072) + 28, (FR + 1072) + 40); (S1 + 8, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) s6 s7 s8 s9 s10 (wz (FR)) t3 t4 t5 t6)
          F (wz lfa_ret_sd) fc None m (seg_rom psegs)).

Theorem lfa_s2z_proof : lfa_s2z_stmt.
Proof.
  unfold lfa_s2z_stmt, lfa_ret_sd, lfa_ret_d1, lfa_dtab. intros until m.
  intros GEO CUR CPL RP RN MI. subst N1.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  replace (FR + 1072 + 28) with (FR + 1100) in CPL by lia.
  pose proof (munch_refl [(FR + 1100, FR + 1112); (S1 + 8, S1 + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 9 U_run_init.zsl.
  idtac "S2Z_B".
  if_cases KB; zify_cond KB; [|exfalso; lia].
  do 26 U_run_init.zsl.
  idtac "S2Z_C".
  replace (FR + 1072 + 28) with (FR + 1100) by lia.
  replace (FR + 1072 + 40) with (FR + 1112) by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 3: the deflate steps' first rt_piece returned [V]: d[k].in = V; on to the second rt_piece.  Q = s2 = &d[k].flush = FR + 1072 + 64 + 24 k. *)
Definition lfa_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xin : word) (S1 FR K Q V : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K <= 7 ->
    Q = FR + 1072 + 64 + 24 * K ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d2)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d1) fc None m (seg_rom psegs)).

Theorem lfa_s3_proof : lfa_s3_stmt.
Proof.
  unfold lfa_s3_stmt, lfa_ret_d1, lfa_ret_d2. intros until m.
  intros GEO RK EQ RV CIN MI.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment 5: the inflate steps' first rt_piece returned [V]: i[j].in = V; on to the second rt_piece.  Q = s2 = &i[j].flush = FR + 1072 + 256 + 24 j. *)
Definition lfa_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xin : word) (S1 FR K Q V : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K <= 7 ->
    Q = FR + 1072 + 256 + 24 * K ->
    0 <= V < 2 ^ 64 ->
    rw_cells psegs m (Q + -16) [C8 xin] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i2)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -16) [C8 (wz V)]
                 /\ munch [(Q + -16, Q + -8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_i1) fc None m (seg_rom psegs)).

Theorem lfa_s5_proof : lfa_s5_stmt.
Proof.
  unfold lfa_s5_stmt, lfa_ret_i1, lfa_ret_i2. intros until m.
  intros GEO RK EQ RV CIN MI.
  pose proof (munch_refl [(Q + -16, Q + -8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** The lookup of a deflate step's flush, from b (a2) to the loaded entry (a0): the index b mod 5 by a multiplication,
    ASan's test of the four bytes of the entry (its shadow byte tb), the load.  The segments below that read a flush
    byte use this lemma, so that the entries and the values of tb are gone through once. *)
Lemma lfa_dfl_look : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (b tb : byte),
  ro_cells psegs m (shad (lfa_dtab + 4 * (bv_unsigned b mod 5))) [C1 tb] ->
  sh_ok tb (lfa_dtab + 4 * (bv_unsigned b mod 5) + 3) -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1' a2' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (lf_dfl (bv_unsigned b))) a1' a2' s10 a4 a5 a6 a7 s2 s3 s4 (wz SHB)
                    s6 s7 (wz 205) (wz lfa_dtab) s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x678))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (zxb b) a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB)
             s6 s7 (wz 205) (wz lfa_dtab) s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x638))) fc None m (seg_rom psegs)).
Proof.
  intros until tb. intros TB TOK MI. unfold lf_dfl.
  do 10 zstep.
  lf_idx b. unfold lfa_dtab, shad, SHB in *. lf_case5 b; rewrite C in TB, TOK; cbn [Z.add Z.mul Z.div] in TB, TOK |- *.
  all: lazymatch type of TB with ro_cells _ _ ?x _ => let v := eval vm_compute in x in change x with v in TB end.
  all: lfa_chk_lits TOK tb.
  all: try (exfalso; cbn in Hpk; lia).
  all: do 2 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal.
  all: do 2 zstep; if_cases KB; zify_cond KB; try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  all: zstep; lf_nth; apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The lookup of an inflate step's flush, from b (a2) to the loaded entry (a0): the index b mod 5 by a multiplication,
    ASan's test of the four bytes of the entry (its shadow byte tb), the load.  The segments below that read a flush
    byte use this lemma, so that the entries and the values of tb are gone through once. *)
Lemma lfa_ifl_look : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (b tb : byte),
  ro_cells psegs m (shad (lfa_itab + 4 * (bv_unsigned b mod 5))) [C1 tb] ->
  sh_ok tb (lfa_itab + 4 * (bv_unsigned b mod 5) + 3) -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a1' a2' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (lf_ifl (bv_unsigned b))) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB)
                    s6 s7 (wz 205) (wz lfa_itab) s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x790))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (zxb b) a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB)
             s6 s7 (wz 205) (wz lfa_itab) s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x754))) fc None m (seg_rom psegs)).
Proof.
  intros until tb. intros TB TOK MI. unfold lf_ifl.
  do 9 zstep.
  lf_idx b. unfold lfa_itab, shad, SHB in *. lf_case5 b; rewrite C in TB, TOK; cbn [Z.add Z.mul Z.div] in TB, TOK |- *.
  all: lazymatch type of TB with ro_cells _ _ ?x _ => let v := eval vm_compute in x in change x with v in TB end.
  all: lfa_chk_lits TOK tb.
  all: try (exfalso; cbn in Hpk; lia).
  all: do 2 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal.
  all: do 2 zstep; if_cases KB; zify_cond KB; try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  all: zstep; lf_nth; apply evt_done; do 2 eexists; reflexivity.
Qed.

(** Segment 4l: the deflate steps' second rt_piece returned [V2]: d[k].out = V2; a flush byte b is read (behind ASan's byte check) and d[k].flush = dflush_of b is read from the table behind ASan's table check; steps remain (k < 7): round the loop to the first rt_piece. *)
Definition lfa_s4l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (b : byte) (S1 FR K Q V2 P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K < 7 ->
    Q = FR + 1072 + 64 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] ->
    0 <= P ->
    P + 1 <= 2 ^ 64 ->
    1 <= N < 2 ^ 64 ->
    acc psegs m P 1 ->
    acc psegs m (lfa_dtab + 4 * (bv_unsigned b mod 5)) 4 ->
    lfa_apart [(P, 1); (shad P, 1); (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' a3' a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (7 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 72) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ munch [(S1 + 72, S1 + 88); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d2) fc None m (seg_rom psegs)).


Theorem lfa_s4l_proof : lfa_s4l_stmt.
Proof.
  unfold lfa_s4l_stmt, lfa_ret_d2, lfa_ret_d1, lfa_dtab. intros until m.
  intros GEO RK EQ RV CUR CST CB RP RP1 RN AC1 AC2 AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P, 1) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P, 1) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P, 1) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P, 1) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (S1 + 72, 16) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as D5.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (Q + -8, 12) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as D6.
  cbn [fst snd] in D1, D2, D3, D4, D5, D6. clear AP. unfold lfa_dtab in D5, D6.
  destruct (acc_cell psegs m P 1 0 AC1 ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  assert (ED3 : shad P = Z.shiftr P 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  pose proof (munch_refl [(S1 + 72, S1 + 88); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (TBE : Z.shiftr (lfa_dtab + 4 * (bv_unsigned b mod 5) + 3) 3 + SHB = shad
    (lfa_dtab + 4 * (bv_unsigned b mod 5)))
    by (lf_case5 b; reflexivity).
  destruct (acc_cell psegs m _ 4 3 AC2 ltac:(lia) ltac:(unfold lfa_dtab; pose proof (Z.mod_pos_bound (bv_unsigned b) 5);
    lia))
    as (tb & TB & TOK).
  unfold lfa_dtab in TBE, TOK. rewrite TBE in TB. clear TBE.
  do 3 zstep; if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_d; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 5 U_run_init.zsl.
  eapply evt_cut; [eapply lfa_dfl_look; [exact TB | exact TOK | eassumption] |].
  intros ms' (a1y & a2y & ->).
  do 4 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  do 4 zstep.
  replace (8 - K + -1) with (7 - K) by lia.
  subst Q; apply evt_done; do 3 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** the common front of the table check with the input used up (entry 0): the table's shadow byte, its partial-granule
    cases, the check *)

(** Segment 4lz: as 4l with the input used up: d[k].flush = 0 (table entry 0, checked); round the loop. *)
Definition lfa_s4lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (S1 FR K Q V2 P : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K < 7 ->
    Q = FR + 1072 + 64 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    0 <= P < 2 ^ 64 ->
    acc psegs m lfa_dtab 4 ->
    lfa_apart [(shad lfa_dtab, 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_d1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' (wz (FR + 448)) a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (7 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d2) fc None m (seg_rom psegs)).

Theorem lfa_s4lz_proof : lfa_s4lz_stmt.
Proof.
  unfold lfa_s4lz_stmt, lfa_ret_d2, lfa_ret_d1. intros until m.
  intros GEO RK EQ RV CUR CST RP AC AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (shad lfa_dtab, 4) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D3.
  pose proof (AP (shad lfa_dtab, 4) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D4.
  cbn [fst snd] in D3, D4. unfold lfa_dtab in D3, D4, AC |- *. unfold shad, SHB in D3, D4. cbn [Z.add Z.mul Z.div] in D3, D4.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (acc_cell psegs m (symaddr (RtSymsA.s_rt_deflate_flush_f + 0x0)) 4 3 ltac:(eassumption) ltac:(lia) ltac:(lia)) as (b & SB & OK).
  match type of SB with ro_cells _ _ (Z.shiftr ?x 3 + SHB) _ =>
    let v := eval vm_compute in (Z.shiftr x 3 + SHB) in replace (Z.shiftr x 3 + SHB) with v in SB by reflexivity end.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst b;
  [ | assert (k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by (cbn in Hpk; lia);
      destruct KK as [-> | [-> | [-> | ->]]] ].
  all: do 6 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal; do 2 zstep; if_cases KB; zify_cond KB;
       try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  idtac "ZF_A".
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  idtac "ZF_B".
  all: do 5 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  idtac "S4LZ_C".
  all: do 4 zstep.
  idtac "S4LZ_D".
  all: replace (8 - K + -1) with (7 - K) by lia.
  all: subst Q; apply evt_done; do 2 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 4iz: the last deflate step (k = 7) with the input used up: d[7].flush = 0, ni = 1; the inflate steps' loop starts (s2 = &i[0].flush, s7 = 8, s9 = the inflate table); on to rt_piece(&cur, 65536). *)
Definition lfa_s4iz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (xni : word) (S1 FR Q V2 P : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    Q = FR + 1072 + 64 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    rw_cells psegs m (FR + 1072 + 40) [C4 xni] ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))] ->
    0 <= P < 2 ^ 64 ->
    acc psegs m lfa_dtab 4 ->
    lfa_apart [(shad lfa_dtab, 4); (S1 + 56, 8)] [(S1 + 72, 16); (Q + -8, 12); (FR + 1072 + 40, 4)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' (wz (FR + 448)) a4 a5 a6 a7 (wz (FR + 1072 + 256)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ rw_cells psegs m' (FR + 1072 + 40) [C4 (wz 1)]
                 /\ munch [(Q + -8, Q + 4); (FR + 1072 + 40, FR + 1072 + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (1)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d2) fc None m (seg_rom psegs)).

Theorem lfa_s4iz_proof : lfa_s4iz_stmt.
Proof.
  unfold lfa_s4iz_stmt, lfa_ret_d2, lfa_ret_i1, lfa_itab. intros until m.
  intros GEO QK RV CUR CST CNI CN56 RP AC AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (shad lfa_dtab, 4) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D3.
  pose proof (AP (shad lfa_dtab, 4) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D4.
  pose proof (AP (shad lfa_dtab, 4) (FR + 1072 + 40, 4) (or_introl eq_refl) (or_intror (or_intror (or_introl eq_refl)))) as D4b.
  pose proof (AP (S1 + 56, 8) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D5.
  pose proof (AP (S1 + 56, 8) (FR + 1072 + 40, 4) (or_intror (or_introl eq_refl)) (or_intror (or_intror (or_introl eq_refl)))) as D6.
  pose proof (AP (S1 + 56, 8) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D7.
  cbn [fst snd] in D3, D4, D4b, D5, D6, D7. unfold lfa_dtab in D3, D4, D4b, AC |- *.
  unfold shad, SHB in D3, D4, D4b. cbn [Z.add Z.mul Z.div] in D3, D4, D4b.
  pose proof (munch_refl [(Q + -8, Q + 4); (FR + 1112, FR + 1116)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (EQ0 : bv_eqb (wz 0) (wz 0) = true) by (vm_compute; reflexivity).
  destruct (acc_cell psegs m (symaddr (RtSymsA.s_rt_deflate_flush_f + 0x0)) 4 3 ltac:(eassumption) ltac:(lia) ltac:(lia)) as (b & SB & OK).
  match type of SB with ro_cells _ _ (Z.shiftr ?x 3 + SHB) _ =>
    let v := eval vm_compute in (Z.shiftr x 3 + SHB) in replace (Z.shiftr x 3 + SHB) with v in SB by reflexivity end.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst b;
  [ | assert (k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by (cbn in Hpk; lia);
      destruct KK as [-> | [-> | [-> | ->]]] ].
  all: do 6 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal; do 2 zstep; if_cases KB; zify_cond KB;
       try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  idtac "ZF_A".
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  idtac "ZF_B".
  all: do 5 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  all: zstep; zstep; zstep; if_cases KZ; zify_cond KZ; try (exfalso; lia).
  all: replace (FR + 1072 + 40) with (FR + 1112) in CNI by lia.
  all: do 11 U_run_init.zsl.
  all: try replace (FR + 1072 + 40) with (FR + 1112) by lia.
  all: try replace (FR + 1072 + 44) with (FR + 1116) by lia.
  all: subst Q; apply evt_done; do 2 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 4i1: the last deflate step (k = 7) with one byte left: d[7].flush = dflush_of b, ni = 1; the inflate steps' loop starts; on to rt_piece(&cur, 65536). *)
Definition lfa_s4i1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (xni : word) (b : byte) (S1 FR Q V2 P : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    Q = FR + 1072 + 64 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz 1)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    rw_cells psegs m (FR + 1072 + 40) [C4 xni] ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))] ->
    ro_cells psegs m P [C1 b] ->
    0 <= P ->
    P + 1 <= 2 ^ 64 ->
    acc psegs m P 1 ->
    acc psegs m (lfa_dtab + 4 * (bv_unsigned b mod 5)) 4 ->
    lfa_apart [(P, 1); (shad P, 1); (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4); (S1 + 56, 8)] [(S1 + 72, 16); (Q + -8, 12); (FR + 1072 + 40, 4)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' a3' a4 a5 a6 a7 (wz (FR + 1072 + 256)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 72) [C8 (wz (P + 1)); C8 (wz 0)]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ rw_cells psegs m' (FR + 1072 + 40) [C4 (wz 1)]
                 /\ munch [(S1 + 72, S1 + 88); (Q + -8, Q + 4); (FR + 1072 + 40, FR + 1072 + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (1)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d2) fc None m (seg_rom psegs)).

Theorem lfa_s4i1_proof : lfa_s4i1_stmt.
Proof.
  unfold lfa_s4i1_stmt, lfa_ret_d2, lfa_ret_i1, lfa_itab. intros until m.
  intros GEO QK RV CUR CST CNI CN56 CB RP RP1 AC1 AC2 AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P, 1) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P, 1) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P, 1) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P, 1) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (S1 + 72, 16) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as D5.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (Q + -8, 12) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as D6.
  pose proof (AP (S1 + 56, 8) (Q + -8, 12) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_intror (or_introl eq_refl))) as E5.
  pose proof (AP (S1 + 56, 8) (FR + 1072 + 40, 4) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_intror (or_intror (or_introl eq_refl)))) as E6.
  pose proof (AP (S1 + 56, 8) (S1 + 72, 16) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_introl eq_refl)) as E7.
  cbn [fst snd] in D1, D2, D3, D4, D5, D6, E5, E6, E7. clear AP. unfold lfa_dtab in D5, D6, AC2 |- *.
  destruct (acc_cell psegs m P 1 0 AC1 ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  assert (ED3 : shad P = Z.shiftr P 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  pose proof (munch_refl [(S1 + 72, S1 + 88); (Q + -8, Q + 4); (FR + 1112, FR + 1116)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (TBE : Z.shiftr (lfa_dtab + 4 * (bv_unsigned b mod 5) + 3) 3 + SHB = shad
    (lfa_dtab + 4 * (bv_unsigned b mod 5)))
    by (lf_case5 b; reflexivity).
  destruct (acc_cell psegs m _ 4 3 AC2 ltac:(lia) ltac:(unfold lfa_dtab; pose proof (Z.mod_pos_bound (bv_unsigned b) 5);
    lia))
    as (tb & TB & TOK).
  unfold lfa_dtab in TBE, TOK. rewrite TBE in TB. clear TBE.
  do 3 zstep; if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_d; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 5 U_run_init.zsl.
  eapply evt_cut; [eapply lfa_dfl_look; [exact TB | exact TOK | eassumption] |].
  intros ms' (a1y & a2y & ->).
  do 4 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  zstep; zstep; zstep; if_cases KZ; zify_cond KZ; try (exfalso; lia).
  replace (FR + 1072 + 40) with (FR + 1112) in CNI by lia.
  do 11 U_run_init.zsl.
  try replace (FR + 1072 + 40) with (FR + 1112) by lia.
  try replace (FR + 1072 + 44) with (FR + 1116) by lia.
  subst Q; apply evt_done; do 3 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 4i2: the last deflate step (k = 7) with two or more bytes left: d[7].flush = dflush_of b, ni = (b' & 7) + 1 (b' read behind its own ASan check); the inflate steps' loop starts; on to rt_piece(&cur, 65536). *)
(** the ni byte (+ 0x6b4 .. + 0x6c0, slow path + 0x11ec) *)
Lemma lfa_chk_in_d2 : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
  0 <= p -> p + 1 <= 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
  evt psegs (fun ms' => exists a2' a3' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2' a3' a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x6c4))) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x6b4))) fc None m (seg_rom psegs)).
Proof.
  intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  lfa_chk_lits OK b.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA;
      [ first [ exfalso; lia | vm_compute in KA; exfalso; lia ] |].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA;
       [ | first [ exfalso; lia | vm_compute in KA; exfalso; lia ] ];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

Definition lfa_s4i2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (xni : word) (b b' : byte) (S1 FR Q V2 P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    Q = FR + 1072 + 64 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    rw_cells psegs m (FR + 1072 + 40) [C4 xni] ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))] ->
    ro_cells psegs m P [C1 b; C1 b'] ->
    0 <= P ->
    P + 2 <= 2 ^ 64 ->
    2 <= N < 2 ^ 64 ->
    acc psegs m P 2 ->
    acc psegs m (lfa_dtab + 4 * (bv_unsigned b mod 5)) 4 ->
    lfa_apart [(P, 2); (shad P, 2); (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4); (S1 + 56, 8)] [(S1 + 72, 16); (Q + -8, 12); (FR + 1072 + 40, 4)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' a3' a4 a5 a6 a7 (wz (FR + 1072 + 256)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 8) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 72) [C8 (wz (P + 2)); C8 (wz (N - 2))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_dfl (bv_unsigned b)))]
                 /\ rw_cells psegs m' (FR + 1072 + 40) [C4 (wz (lf_n8 (bv_unsigned b')))]
                 /\ munch [(S1 + 72, S1 + 88); (Q + -8, Q + 4); (FR + 1072 + 40, FR + 1072 + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (1)) (wz 205) (wz lfa_dtab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_d2) fc None m (seg_rom psegs)).

Theorem lfa_s4i2_proof : lfa_s4i2_stmt.
Proof.
  unfold lfa_s4i2_stmt, lfa_ret_d2, lfa_ret_i1, lfa_itab. intros until m.
  intros GEO QK RV CUR CST CNI CN56 CB RP RP2 RN AC1 AC2 AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P, 2) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P, 2) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P, 2) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P, 2) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (S1 + 72, 16) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as D5.
  pose proof (AP (shad (lfa_dtab + 4 * (bv_unsigned b mod 5)), 4) (Q + -8, 12) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as D6.
  pose proof (AP (S1 + 56, 8) (Q + -8, 12) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_intror (or_introl eq_refl))) as E5.
  pose proof (AP (S1 + 56, 8) (FR + 1072 + 40, 4) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_intror (or_intror (or_introl eq_refl)))) as E6.
  pose proof (AP (S1 + 56, 8) (S1 + 72, 16) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_introl eq_refl)) as E7.
  cbn [fst snd] in D1, D2, D3, D4, D5, D6, E5, E6, E7. clear AP. unfold lfa_dtab in D5, D6, AC2 |- *.
  destruct (acc_cell psegs m P 2 0 AC1 ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  destruct (acc_cell psegs m P 2 1 AC1 ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
  assert (ED3 : shad P = Z.shiftr P 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  assert (ES1 : Z.shiftr (P + 1) 3 = (P + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ES0 : Z.shiftr P 3 = P / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EL : P / 8 <= (P + 1) / 8 <= P / 8 + 1) by (split; [apply Z.div_le_mono; lia | ];
    pose proof (Z.div_mod P 8 ltac:(lia)); pose proof (Z.mod_pos_bound P 8 ltac:(lia));
    pose proof (Z.div_mod (P + 1) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (P + 1) 8 ltac:(lia)); lia).
  pose proof (munch_refl [(S1 + 72, S1 + 88); (Q + -8, Q + 4); (FR + 1112, FR + 1116)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (TBE : Z.shiftr (lfa_dtab + 4 * (bv_unsigned b mod 5) + 3) 3 + SHB = shad
    (lfa_dtab + 4 * (bv_unsigned b mod 5)))
    by (lf_case5 b; reflexivity).
  destruct (acc_cell psegs m _ 4 3 AC2 ltac:(lia) ltac:(unfold lfa_dtab; pose proof (Z.mod_pos_bound (bv_unsigned b) 5);
    lia))
    as (tb & TB & TOK).
  unfold lfa_dtab in TBE, TOK. rewrite TBE in TB. clear TBE.
  do 3 zstep; if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_d; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 5 U_run_init.zsl.
  eapply evt_cut; [eapply lfa_dfl_look; [exact TB | exact TOK | eassumption] |].
  intros ms' (a1y & a2y & ->).
  do 4 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  zstep; zstep; zstep; if_cases KZ; zify_cond KZ; try (exfalso; lia).
  replace (FR + 1072 + 40) with (FR + 1112) in CNI by lia.
  zstep.
  eapply evt_cut; [eapply lfa_chk_in_d2; [lia | lia | exact SB1 | exact OK1] |].
  intros ms' (a2x & a3x & ->).
  do 8 U_run_init.zsl.
  do 10 U_run_init.zsl.
  try replace (FR + 1072 + 40) with (FR + 1112) by lia.
  try replace (FR + 1072 + 44) with (FR + 1116) by lia.
  try unfold lf_n8 in *.
  subst Q; apply evt_done; do 3 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.


(** Segment 6l: the inflate steps' second rt_piece returned [V2]: i[j].out = V2; a flush byte b is read (i[j].flush = iflush_of b, table behind ASan's check); steps remain (j < 7): round the loop to the first rt_piece. *)
Definition lfa_s6l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (b : byte) (S1 FR K Q V2 P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K < 7 ->
    Q = FR + 1072 + 256 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] ->
    0 <= P ->
    P + 1 <= 2 ^ 64 ->
    1 <= N < 2 ^ 64 ->
    acc psegs m P 1 ->
    acc psegs m (lfa_itab + 4 * (bv_unsigned b mod 5)) 4 ->
    lfa_apart [(P, 1); (shad P, 1); (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' a3' a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (7 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 72) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(S1 + 72, S1 + 88); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_i2) fc None m (seg_rom psegs)).

Theorem lfa_s6l_proof : lfa_s6l_stmt.
Proof.
  unfold lfa_s6l_stmt, lfa_ret_i2, lfa_ret_i1, lfa_itab. intros until m.
  intros GEO RK EQ RV CUR CST CB RP RP1 RN AC1 AC2 AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P, 1) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P, 1) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P, 1) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P, 1) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  pose proof (AP (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4) (S1 + 72, 16) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as D5.
  pose proof (AP (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4) (Q + -8, 12) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as D6.
  cbn [fst snd] in D1, D2, D3, D4, D5, D6. clear AP. unfold lfa_itab in D5, D6.
  destruct (acc_cell psegs m P 1 0 AC1 ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  assert (ED3 : shad P = Z.shiftr P 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  pose proof (munch_refl [(S1 + 72, S1 + 88); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (TBE : Z.shiftr (lfa_itab + 4 * (bv_unsigned b mod 5) + 3) 3 + SHB = shad
    (lfa_itab + 4 * (bv_unsigned b mod 5)))
    by (lf_case5 b; reflexivity).
  destruct (acc_cell psegs m _ 4 3 AC2 ltac:(lia) ltac:(unfold lfa_itab; pose proof (Z.mod_pos_bound (bv_unsigned b) 5);
    lia))
    as (tb & TB & TOK).
  unfold lfa_itab in TBE, TOK. rewrite TBE in TB. clear TBE.
  do 3 zstep; if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 5 U_run_init.zsl.
  eapply evt_cut; [eapply lfa_ifl_look; [exact TB | exact TOK | eassumption] |].
  intros ms' (a1y & a2y & ->).
  do 4 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  do 3 zstep.
  replace (8 - K + -1) with (7 - K) by lia.
  subst Q; apply evt_done; do 3 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 6lz: as 6l with the input used up: i[j].flush = 0; round the loop. *)
Definition lfa_s6lz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (S1 FR K Q V2 P : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    0 <= K < 7 ->
    Q = FR + 1072 + 256 + 24 * K ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    0 <= P < 2 ^ 64 ->
    acc psegs m lfa_itab 4 ->
    lfa_apart [(shad lfa_itab, 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_i1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (S1 + 72)) (wz 65536) a2' a3 a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (7 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_piece_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (8 - K)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_i2) fc None m (seg_rom psegs)).

Theorem lfa_s6lz_proof : lfa_s6lz_stmt.
Proof.
  unfold lfa_s6lz_stmt, lfa_ret_i2, lfa_ret_i1. intros until m.
  intros GEO RK EQ RV CUR CST RP AC AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (shad lfa_itab, 4) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D3.
  pose proof (AP (shad lfa_itab, 4) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D4.
  cbn [fst snd] in D3, D4. unfold lfa_itab in D3, D4, AC |- *. unfold shad, SHB in D3, D4. cbn [Z.add Z.mul Z.div] in D3, D4.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (acc_cell psegs m (symaddr (RtSymsA.s_rt_inflate_flush_f + 0x0)) 4 3 ltac:(eassumption) ltac:(lia) ltac:(lia)) as (b & SB & OK).
  match type of SB with ro_cells _ _ (Z.shiftr ?x 3 + SHB) _ =>
    let v := eval vm_compute in (Z.shiftr x 3 + SHB) in replace (Z.shiftr x 3 + SHB) with v in SB by reflexivity end.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst b;
  [ | assert (k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by (cbn in Hpk; lia);
      destruct KK as [-> | [-> | [-> | ->]]] ].
  all: do 5 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal; do 2 zstep; if_cases KB; zify_cond KB;
       try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  idtac "ZF_A".
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  idtac "ZF_B".
  all: do 5 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  idtac "S6LZ_C".
  all: do 3 zstep.
  idtac "S6LZ_D".
  all: replace (8 - K + -1) with (7 - K) by lia.
  all: subst Q; apply evt_done; do 2 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 6x: the last inflate step (j = 7): i[7].out = V2; a flush byte b is read (i[7].flush = iflush_of b); the plan is decoded: on to the mode dispatch. *)
Definition lfa_s6x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (b : byte) (S1 FR Q V2 P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    Q = FR + 1072 + 256 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz N)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    ro_cells psegs m P [C1 b] ->
    0 <= P ->
    P + 1 <= 2 ^ 64 ->
    1 <= N < 2 ^ 64 ->
    acc psegs m P 1 ->
    acc psegs m (lfa_itab + 4 * (bv_unsigned b mod 5)) 4 ->
    lfa_apart [(P, 1); (shad P, 1); (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' a1' a2' a3' : word) (m' : mem) ,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0' a1' a2' a3' a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 0) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_dispatch) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 + 72) [C8 (wz (P + 1)); C8 (wz (N - 1))]
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz (lf_ifl (bv_unsigned b)))]
                 /\ munch [(S1 + 72, S1 + 88); (Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (1)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_i2) fc None m (seg_rom psegs)).

Theorem lfa_s6x_proof : lfa_s6x_stmt.
Proof.
  unfold lfa_s6x_stmt, lfa_ret_i2, lfa_dispatch, lfa_itab. intros until m.
  intros GEO EQ RV CUR CST CB RP RP1 RN AC1 AC2 AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (P, 1) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (P, 1) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  pose proof (AP (shad P, 1) (S1 + 72, 16) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as D3.
  pose proof (AP (shad P, 1) (Q + -8, 12) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as D4.
  pose proof (AP (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4) (S1 + 72, 16) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as D5.
  pose proof (AP (shad (lfa_itab + 4 * (bv_unsigned b mod 5)), 4) (Q + -8, 12) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as D6.
  cbn [fst snd] in D1, D2, D3, D4, D5, D6. clear AP. unfold lfa_itab in D5, D6.
  destruct (acc_cell psegs m P 1 0 AC1 ltac:(lia) ltac:(lia)) as (sb & SB & OK). rewrite Z.add_0_r in SB, OK.
  assert (ED3 : shad P = Z.shiftr P 3 + SHB) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite ED3 in D3, D4.
  pose proof (munch_refl [(S1 + 72, S1 + 88); (Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (TBE : Z.shiftr (lfa_itab + 4 * (bv_unsigned b mod 5) + 3) 3 + SHB = shad
    (lfa_itab + 4 * (bv_unsigned b mod 5)))
    by (lf_case5 b; reflexivity).
  destruct (acc_cell psegs m _ 4 3 AC2 ltac:(lia) ltac:(unfold lfa_itab; pose proof (Z.mod_pos_bound (bv_unsigned b) 5);
    lia))
    as (tb & TB & TOK).
  unfold lfa_itab in TBE, TOK. rewrite TBE in TB. clear TBE.
  do 3 zstep; if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  eapply evt_cut; [eapply lfa_chk_in; [lia | lia | exact SB | exact OK] |].
  intros ms' (a2' & a3' & ->).
  do 5 U_run_init.zsl.
  eapply evt_cut; [eapply lfa_ifl_look; [exact TB | exact TOK | eassumption] |].
  intros ms' (a1y & a2y & ->).
  do 4 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  zstep.
  subst Q; apply evt_done; do 5 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment 6xz: as 6x with the input used up: i[7].flush = 0; on to the mode dispatch. *)
Definition lfa_s6xz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word)
         (xout xfl : word) (S1 FR Q V2 P : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    Q = FR + 1072 + 256 + 24 * 7 ->
    0 <= V2 < 2 ^ 64 ->
    rw_cells psegs m (S1 + 72) [C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m (Q + -8) [C8 xout; C4 xfl] ->
    0 <= P < 2 ^ 64 ->
    acc psegs m lfa_itab 4 ->
    lfa_apart [(shad lfa_itab, 4)] [(S1 + 72, 16); (Q + -8, 12)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a0' a1' a2' : word) (m' : mem) ,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0' a1' a2' a3 a4 a5 a6 a7 (wz (Q + 24)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz 0) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_dispatch) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (Q + -8) [C8 (wz V2); C4 (wz 0)]
                 /\ munch [(Q + -8, Q + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (V2)) a1 a2 a3 a4 a5 a6 a7 (wz (Q)) (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (1)) (wz 205) (wz lfa_itab) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_ret_i2) fc None m (seg_rom psegs)).

Theorem lfa_s6xz_proof : lfa_s6xz_stmt.
Proof.
  unfold lfa_s6xz_stmt, lfa_ret_i2, lfa_dispatch. intros until m.
  intros GEO EQ RV CUR CST RP AC AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (AP (shad lfa_itab, 4) (Q + -8, 12) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D3.
  pose proof (AP (shad lfa_itab, 4) (S1 + 72, 16) (or_introl eq_refl) (or_introl eq_refl)) as D4.
  cbn [fst snd] in D3, D4. unfold lfa_itab in D3, D4, AC |- *. unfold shad, SHB in D3, D4. cbn [Z.add Z.mul Z.div] in D3, D4.
  pose proof (munch_refl [(Q + -8, Q + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (acc_cell psegs m (symaddr (RtSymsA.s_rt_inflate_flush_f + 0x0)) 4 3 ltac:(eassumption) ltac:(lia) ltac:(lia)) as (b & SB & OK).
  match type of SB with ro_cells _ _ (Z.shiftr ?x 3 + SHB) _ =>
    let v := eval vm_compute in (Z.shiftr x 3 + SHB) in replace (Z.shiftr x 3 + SHB) with v in SB by reflexivity end.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst b;
  [ | assert (k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by (cbn in Hpk; lia);
      destruct KK as [-> | [-> | [-> | ->]]] ].
  all: do 5 zstep; rewrite ?Z.add_0_r in *; lf_sh_goal; do 2 zstep; if_cases KB; zify_cond KB;
       try (exfalso; lia); try (vm_compute in KB; exfalso; lia).
  idtac "ZF_A".
  all: try (do 3 zstep; if_cases KD; zify_cond KD; try (exfalso; lia); try (vm_compute in KD; exfalso; lia)).
  idtac "ZF_B".
  all: do 5 U_run_init.zsl; if_cases KC; zify_cond KC; try (exfalso; lia).
  all: zstep.
  idtac "S6XZ_D".
  all: subst Q; apply evt_done; do 4 eexists; split; [reflexivity|];
       split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment Dw: whole-file mode (file_mode = 0) with at most 2^28 bytes: the fake-stack frame s4 is kept in the local at S1; the one-shot check first; on to compressBound(len). *)
Definition lfa_dw_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 t3 t4 t5 t6 : word)
         (x0 x64 : word) (S1 FR P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    rw_cells psegs m S1 [C8 x0] ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N)] ->
    ro_cells psegs m (FR + 1072 + 28) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 ->
    0 <= N <= 2 ^ 28 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_cb)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (N)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (N)) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_cbound) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' S1 [C8 s4]
                 /\ munch [(S1, S1 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_dispatch) fc None m (seg_rom psegs)).

Theorem lfa_dw_proof : lfa_dw_stmt.
Proof.
  unfold lfa_dw_stmt, lfa_dispatch, lfa_ret_cb, lfa_cbound. intros until m.
  intros GEO C0 CUR CFM RP RN MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  replace (FR + 1072 + 28) with (FR + 1100) in CFM by lia.
  pose proof (munch_refl [(S1, S1 + 8)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment Dwb: whole-file mode with more than 2^28 bytes: no one-shot check; s4 is kept in the local at S1 and FR in the local at S1 + 40; the run's 40 shadow bytes are cleared (the frame's [FR + 32, FR + 352) is unpoisoned); on to run_init(&r, &plan). *)
Definition lfa_dwb_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 t3 t4 t5 t6 : word)
         (x0 x40 x64 : word) (jz : list byte) (S1 FR P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    rw_cells psegs m S1 [C8 x0] ->
    rw_cells psegs m (S1 + 40) [C8 x40] ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N)] ->
    ro_cells psegs m (FR + 1072 + 28) [C4 (wz 0)] ->
    0 <= P < 2 ^ 64 ->
    2 ^ 28 < N < 2 ^ 64 ->
    rw_cells psegs m (shad FR + 4) [CB 40 jz] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem) ,
                 ms' = MS (mkR (wz (lfa_ret_ri2)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (FR + 32)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (N)) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz rta_run_init_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' S1 [C8 s4]
                 /\ rw_cells psegs m' (S1 + 40) [C8 (wz FR)]
                 /\ rw_cells psegs m' (shad FR + 4) [CB 40 (repeat z8 40)]
                 /\ munch [(S1, S1 + 8); (S1 + 40, S1 + 48); (shad FR + 4, shad FR + 44)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_dispatch) fc None m (seg_rom psegs)).

Theorem lfa_dwb_proof : lfa_dwb_stmt.
Proof.
  unfold lfa_dwb_stmt, lfa_dispatch, lfa_ret_ri2. intros until m.
  intros GEO C0 C40 CUR CFM RP RN ZS MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (G7 (shad FR, 196) (FR, 1568) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (G7 (shad FR, 196) (S1, 88) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  cbn [fst snd] in D1, D2.
  replace (FR + 1072 + 28) with (FR + 1100) in CFM by lia.
  rewrite (bytes_as_numbers jz 40) in ZS by (destruct ZS as [[[W _] _] _]; exact W).
  pose proof (munch_refl [(S1, S1 + 8); (S1 + 40, S1 + 48); (shad FR + 4, shad FR + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep.
  sb_steps_at (Z_to_bv 5 19) 4 40%nat ZS.
  do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|].
  split; [exact ZS|].
  split; [exact MU|]. split; assumption.
Qed.

(** Segment Df: streaming-file mode (file_mode != 0) with path bytes left: on to memchr(path, '/', len). *)
Definition lfa_df_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 t3 t4 t5 t6 : word)
         (x64 : word) (FM : Z) (S1 FR P N : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    lfa_geo S1 FR ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N)] ->
    ro_cells psegs m (FR + 1072 + 28) [C4 (wz FM)] ->
    0 <= P < 2 ^ 64 ->
    1 <= N < 2 ^ 64 ->
    1 <= FM < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lfa_ret_mc1)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (P)) (wz 47) (wz (N)) a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) (wz (N)) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_dispatch) fc None m (seg_rom psegs)).

Theorem lfa_df_proof : lfa_df_stmt.
Proof.
  unfold lfa_df_stmt, lfa_dispatch, lfa_ret_mc1, lfa_memchr. intros until m.
  intros GEO CUR CFM RP RN RFM.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  replace (FR + 1072 + 28) with (FR + 1100) in CFM by lia.
  zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment Df0: streaming-file mode (file_mode != 0) with no path bytes left: LLVMFuzzerTestOneInput's exit path.  The plan's shadow is re-poisoned (0xf8), the frame's header word is retired (0x45e0360e), and the frame is released: by __asan_stack_free_5 (a0 = the fake frame F2 = s4, a1 = 1568) when s4 is nonzero, else by the shadow clear __asan_set_shadow_00(shad FR, 196).  The walk is cut at that call; the exit after it is Df0xf / Df0xr. *)
Definition lfa_df0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word)
         (x64 xh : word) (jf jz : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo S1 FR P F2 FM : Z),
    lfa_geo S1 FR ->
    stk psegs m lo (bv_unsigned sp) ->
    lo <= bv_unsigned sp ->
    (F2 <> 0 -> bv_unsigned sp = S1) ->
    (F2 = 0 -> bv_unsigned sp = FR) ->
    0 <= F2 < 2 ^ 64 ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m FR [C8 xh; CB 1560 jf] ->
    rw_cells psegs m (shad FR + 134) [CB 54 jz] ->
    ro_cells psegs m (FR + 1072 + 28) [C4 (wz FM)] ->
    1 <= FM < 2 ^ 31 ->
    0 <= P < 2 ^ 64 ->
    lfa_apart [(shad FR + 134, 54)] [(FR, 8)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ((F2 <> 0 /\ ms' = MS (mkR (wz (lfa_ret_ff)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (F2)) (wz 1568) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) (wz 0) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_fsfree) fc None m' (seg_rom psegs))
                  \/ (F2 = 0 /\ ms' = MS (mkR (wz (lfa_ret_ms)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (shad FR)) (wz 196) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) (wz 0) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_memset) fc None m' (seg_rom psegs)))
                 /\ rw_cells psegs m' FR [C8 (wz 0x45e0360e); CB 1560 jf]
                 /\ rw_cells psegs m' (shad FR + 134) [CB 54 (repeat (lfa_b 248) 54)]
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(FR, FR + 8); (shad FR + 134, shad FR + 188)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_dispatch) fc None m (seg_rom psegs)).

Theorem lfa_df0_proof : lfa_df0_stmt.
Proof.
  unfold lfa_df0_stmt, lfa_dispatch, lfa_ret_ff, lfa_ret_ms, lfa_fsfree, lfa_memset. intros until FM.
  intros GEO ST LO HF1 HF0 RF2 CUR FRH ZS CFM RFM RP AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (G7 (shad FR, 196) (FR, 1568) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (G7 (shad FR, 196) (S1, 88) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  cbn [fst snd] in D1, D2.
  replace (FR + 1072 + 28) with (FR + 1100) in CFM by lia.
  rewrite (bytes_as_numbers jz 54) in ZS by (destruct ZS as [[[W _] _] _]; exact W).
  pose proof (munch_refl [(FR, FR + 8); (shad FR + 134, shad FR + 188)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (HF : True -> rw_cells psegs m FR [C8 xh; CB 1560 jf]) by (intros; exact FRH). clear FRH.
  zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  pose proof (HF I) as FRH; clear HF.
  zstep.
  sb_steps_stk (Z_to_bv 5 19) 134 54%nat ZS ST.
  zstep. zstep.
  zstep; try fix_lit_store; try mem_after_store.
  zstep. if_cases KC; zify_cond KC.
  - (* F2 = 0: the shadow clear *)
    zstep. zstep. zstep.
    apply evt_done. eexists. split; [right; split; [lia|reflexivity]|].
    split; [exact FRH|].
    split; [exact ZS|].
    split; [assumption|]. split; [exact MU|]. split; assumption.
  - zstep. zstep. zstep.
    apply evt_done. eexists. split; [left; split; [lia|reflexivity]|].
    split; [exact FRH|].
    split; [exact ZS|].
    split; [assumption|]. split; [exact MU|]. split; assumption.
Qed.

(** Segment Df0xf: after __asan_stack_free_5 (the fake-stack arm; sp = the aligned frame top S1): a0 = 0, the frame released, the callee-saved registers restored from the 192-byte save frame, return.  No memory is touched. *)
Definition lfa_arm_df0xf : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jx : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FR : Z),
    stk psegs m lo (bv_unsigned sp) ->
    lo <= bv_unsigned sp ->
    S1 = Z.land (SP0 - 192) (-32) ->
    S1 + 88 <= SP0 - 104 ->
    0 <= SP0 <= 2 ^ 64 ->
    SP0 - 104 - bv_unsigned sp >= 0 ->
    rw_cells psegs m (bv_unsigned sp) (CB (Z.to_nat (SP0 - 104 - bv_unsigned sp)) jx :: lfa_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    bv_unsigned sp = S1 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo SP0)
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_ff) fc None m (seg_rom psegs)).

(** Segment Df0xr: after the shadow clear (the real-stack arm; sp = the 1568-byte frame FR): a0 = 0, the frame released, the callee-saved registers restored, return.  No memory is touched. *)
Definition lfa_arm_df0xr : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jx : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 S1 FR : Z),
    stk psegs m lo (bv_unsigned sp) ->
    lo <= bv_unsigned sp ->
    S1 = Z.land (SP0 - 192) (-32) ->
    S1 + 88 <= SP0 - 104 ->
    0 <= SP0 <= 2 ^ 64 ->
    SP0 - 104 - bv_unsigned sp >= 0 ->
    rw_cells psegs m (bv_unsigned sp) (CB (Z.to_nat (SP0 - 104 - bv_unsigned sp)) jx :: lfa_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    bv_unsigned sp = FR ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo SP0)
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_ms) fc None m (seg_rom psegs)).
