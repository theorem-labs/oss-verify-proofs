(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_run_init — G-W unit (UBSan 1.3.1 image): run_init(r, pl) at        , 64 instructions
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      (          ,           ).  As U_run_init, with three differences: memset clears all 320 bytes of [r] (       );
      UBSan checks the alignment of [r] and of [pl] ([unimp] on failure; the premises exclude it); and the frame
      keeps ra, s0 .. s3 (zalloc / zfree stay in s2 / s3).  Callees: deflateInit2_        , inflateInit2_        ,
      malloc        ; abort        .  Segments as in U_run_init. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rtu_ri_ret1 : Z := (symaddr (Symbols.Ubsan.s_run_init + 0x2c)%Z).   (* after jal memset *)
Definition rtu_ri_ret2 : Z := (symaddr (Symbols.Ubsan.s_run_init + 0x88)%Z).   (* after jal deflateInit2_ *)
Definition rtu_ri_ret3 : Z := (symaddr (Symbols.Ubsan.s_run_init + 0xb8)%Z).   (* after jal inflateInit2_ *)
Definition rtu_ri_ret4 : Z := (symaddr (Symbols.Ubsan.s_run_init + 0xc4)%Z).   (* after the first jal malloc *)
Definition rtu_ri_ret5 : Z := (symaddr (Symbols.Ubsan.s_run_init + 0xd4)%Z).   (* after the second jal malloc *)
Definition rtu_memset : Z := (symaddr Symbols.Ubsan.s_memset).
Definition rtu_deflateInit2 : Z := (symaddr Symbols.Ubsan.s_deflateInit2_).
Definition rtu_inflateInit2 : Z := (symaddr Symbols.Ubsan.s_inflateInit2_).

Definition zbu (k : nat) : list byte := repeat (Z_to_bv 8 0) k.

Definition rtu_ri_frame (jk : list byte) (ra s0 s1 s2 s3 : word) : list cell :=
  [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition rtu_ri_run1 (PL : Z) : list cell :=
  [C8 (wz PL); CB 64 (zbu 64); C8 (wz rtu_zalloc_entry); C8 (wz rtu_zfree_entry); CB 200 (zbu 200); C4 (wz (-1));
   CB 28 (zbu 28)].

Definition rtu_ri_is1 : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 (zbu 52); C8 (wz rtu_zalloc_entry); C8 (wz rtu_zfree_entry); C8 (wz 0); CB 24 (zbu 24)].

(** Segment 1: entry to memset's entry, memset(r, 0, 320). *)
Definition rtu_run_init_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtu_ri_ret1) (wz (bv_unsigned sp - 48)) gp tp t0 t1 t2 (wz R) (wz PL) (wz R)
                               (wz 0) (wz 320) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_memset) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 48) (rtu_ri_frame jk ra s0 s1 s2 s3)
                 /\ stk psegs m' lo (bv_unsigned sp - 48)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz PL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_run_init_entry) fc None m (seg_rom psegs)).

(** Segment 2: memset returned ([r] is 0); r->pl, r->efd, ds.zalloc, ds.zfree stored; on to deflateInit2_. *)
Definition rtu_run_init_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL lv st fmt win wb ml iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 28 <= 2 ^ 64 -> PL mod 8 = 0 ->
    (R + 320 <= PL \/ PL + 28 <= R) ->
    rw_cells psegs m R [CB 320 (zbu 320)] ->
    ro_cells psegs m PL [C4 (wz lv); C4 (wz st); C4 (wz fmt); C4 (wz win); C4 (wz wb); C4 (wz ml); C4 (wz iwb)] ->
    - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 -> - 2 ^ 31 <= wb < 2 ^ 31 -> - 2 ^ 31 <= ml < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtu_ri_ret2) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz lv) (wz 8) (wz wb) (wz ml) (wz st) (wz U_run_init.ri_version) (wz 112)
                               (wz rtu_zalloc_entry) (wz rtu_zfree_entry) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_deflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' R (rtu_ri_run1 PL)
                 /\ munch [(R, R + 320)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_ri_ret1) fc None m (seg_rom psegs)).

(** Segment 3: deflateInit2_ returned Z_OK; r->is's fields stored; on to inflateInit2_. *)
Definition rtu_run_init_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 28 <= 2 ^ 64 ->
    (R + 232 <= PL + 24 \/ PL + 28 <= R + 120) ->
    rw_cells psegs m (R + 120) [CB 112 (zbu 112)] ->
    ro_cells psegs m (PL + 24) [C4 (wz iwb)] -> - 2 ^ 31 <= iwb < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtu_ri_ret3) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 120))
                               (wz iwb) (wz U_run_init.ri_version) (wz 112) a4 a5 a6 a7
                               (wz rtu_zalloc_entry) (wz rtu_zfree_entry) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_inflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) rtu_ri_is1
                 /\ munch [(R + 120, R + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz rtu_zalloc_entry) (wz rtu_zfree_entry)
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_ri_ret2) fc None m (seg_rom psegs)).

(** Segment 4: inflateInit2_ returned Z_OK; on to malloc(65536). *)
Definition rtu_run_init_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz rtu_ri_ret4) sp gp tp t0 t1 t2 s0 s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_ri_ret3) fc None m (seg_rom psegs)).

(** Segment 5: the first malloc returned [p], not NULL: r->cbuf = p; on to malloc(65536) again. *)
Definition rtu_run_init_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 232) [C8 x] ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtu_ri_ret5) sp gp tp t0 t1 t2 (wz R) s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 232) [C8 p]
                 /\ munch [(R + 232, R + 240)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_ri_ret4) fc None m (seg_rom psegs)).

(** Segment 6: the second malloc returned [p], not NULL: r->obuf = p; the frame is released; return. *)
Definition rtu_run_init_s6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (rax s0x s1x s2x s3x : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (rtu_ri_frame jk rax s0x s1x s2x s3x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 240) [C8 x] ->
    (R + 248 <= bv_unsigned sp \/ bv_unsigned sp + 48 <= R + 240) ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 48)) gp tp t0 t1 t2 s0x s1x p
                               a1 a2 a3 a4 a5 a6 a7 s2x s3x s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 240) [C8 p]
                 /\ stk psegs m' lo (bv_unsigned sp + 48)
                 /\ munch [(R + 240, R + 248)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_ri_ret5) fc None m (seg_rom psegs)).

Ltac fix_lit_store_u :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Ltac zslu := zstep; try fix_lit_store_u.

Theorem rtu_run_init_s1_proof : rtu_run_init_s1_stmt.
Proof.
  unfold rtu_run_init_s1_stmt, rtu_run_init_entry, rtu_ri_ret1, rtu_memset, rtu_ri_frame. intros until PL.
  intros ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 11 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rtu_run_init_s2_proof : rtu_run_init_s2_stmt.
Proof.
  unfold rtu_run_init_s2_stmt, rtu_ri_ret1, rtu_ri_ret2, rtu_deflateInit2, rtu_zalloc_entry, rtu_zfree_entry,
    U_run_init.ri_version.
  intros until iwb. intros HR0 HR1 HRA HP0 HP1 HPA DJ RUN SET Rlv Rst Rwb Rml MI.
  pose proof (munch_refl [(R, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [rewrite UU_rt_cur.land7_mod8 in KA by lia; exfalso; lia|].
  do 11 zslu. if_cases KB; zify_cond KB; [rewrite UU_rt_cur.land7_mod8 in KB by lia; exfalso; lia|].
  do 10 zslu.
  rewrite !U_run_init.ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm R _ |- _ => change (rw_cells psegs mm R (rtu_ri_run1 PL)) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rtu_run_init_s3_proof : rtu_run_init_s3_stmt.
Proof.
  unfold rtu_run_init_s3_stmt, rtu_ri_ret2, rtu_ri_ret3, rtu_inflateInit2, rtu_zalloc_entry, rtu_zfree_entry,
    U_run_init.ri_version.
  intros until iwb. intros HR0 HR1 HP0 HP1 DJ IS SET Riwb MI.
  pose proof (munch_refl [(R + 120, R + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 11 zslu.
  rewrite !U_run_init.ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm (R + 120) _ |- _ => change (rw_cells psegs mm (R + 120) rtu_ri_is1) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rtu_run_init_s4_proof : rtu_run_init_s4_stmt.
Proof.
  unfold rtu_run_init_s4_stmt, rtu_ri_ret3, rtu_ri_ret4, rtu_malloc. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Theorem rtu_run_init_s5_proof : rtu_run_init_s5_stmt.
Proof.
  unfold rtu_run_init_s5_stmt, rtu_ri_ret4, rtu_ri_ret5, rtu_malloc. intros until R.
  intros HR0 HR1 CB HP MI.
  pose proof (munch_refl [(R + 232, R + 240)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rtu_run_init_s6_proof : rtu_run_init_s6_stmt.
Proof.
  unfold rtu_run_init_s6_stmt, rtu_ri_ret5, rtu_ri_frame. intros until R.
  intros ST LO FR HR0 HR1 CB DJ HP MI.
  pose proof (munch_refl [(R + 240, R + 248)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  do 7 zstep.
  release_frame FR ST (bv_unsigned sp + 48).
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
