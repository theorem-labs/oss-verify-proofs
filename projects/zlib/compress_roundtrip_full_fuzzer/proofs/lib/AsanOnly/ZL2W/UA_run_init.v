(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_run_init — G-W unit (ASan image, v6 build): run_init(r, pl) at run_init + 0x0, 190 instructions
      (          ,           ; addresses moved to the v6 asan build and written as symbol + offset over
      ZL2W/RtSymsA by          ,           ).  As U_run_init (memset(r + 8, 0, 312), then the stores,
      deflateInit2_, the is fields, inflateInit2_, two mallocs), with every access to [r] and [pl] checked by ASan
      against zero shadow granules ([zshR]); a poisoned byte calls a report function.  The shadow offset is loaded
      into s3 and kept; zalloc / zfree stay in s4 / s5.  Callees: __asan_memset, deflateInit2_, inflateInit2_,
      malloc; the failing checks call an ASan report function then abort.  The version string is the v6 .rodata
      string run_init passes at run_init + 0x11c.  Segments as in U_run_init. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Asan.ZL2W.UA_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

Definition rta_ri_ret1 : Z := symaddr (RtSymsA.s_run_init + 0x48).    (* after jal __asan_memset *)
Definition rta_ri_ret2 : Z := symaddr (RtSymsA.s_run_init + 0x12c).   (* after jal deflateInit2_ *)
Definition rta_ri_ret3 : Z := symaddr (RtSymsA.s_run_init + 0x1d0).   (* after jal inflateInit2_ *)
Definition rta_ri_ret4 : Z := symaddr (RtSymsA.s_run_init + 0x1dc).   (* after the first jal malloc *)
Definition rta_ri_ret5 : Z := symaddr (RtSymsA.s_run_init + 0x200).   (* after the second jal malloc *)
Definition rta_memset : Z := symaddr (RtSymsA.s___asan_memset + 0x0).
Definition rta_deflateInit2 : Z := symaddr (RtSymsA.s_deflateInit2_ + 0x0).
Definition rta_inflateInit2 : Z := symaddr (RtSymsA.s_inflateInit2_ + 0x0).
Definition rta_version : Z := symaddr (RtSymsA.sec_rodata + 0x10e20). (* the v6 version string (.str.2), as run_init + 0x11c passes it *)

Definition rta_ri_frame (jk : list byte) (ra s0 s1 s2 s3 s4 s5 : word) : list cell :=
  [CB 8 jk; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition rta_ri_run1 (PL : Z) : list cell :=
  [C8 (wz PL); CB 64 (U_run_init.zb 64); C8 (wz rta_zalloc_entry); C8 (wz rta_zfree_entry); CB 200 (U_run_init.zb 200);
   C4 (wz (-1)); CB 28 (U_run_init.zb 28)].

Definition rta_ri_is1 : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 (U_run_init.zb 52); C8 (wz rta_zalloc_entry); C8 (wz rta_zfree_entry); C8 (wz 0);
   CB 24 (U_run_init.zb 24)].

Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.
Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

(** Segment 1: entry to memset's entry, memset(r + 8, 0, 312); the shadow offset is in s3. *)
Definition rta_run_init_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> rta_shadow_dyn + 8 <= lo ->
    UA_run_end.rta_shadow_cells m -> 0 <= R -> R + 320 <= 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rta_ri_ret1) (wz (bv_unsigned sp - 64)) gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz 0) (wz 312) a3 a4 a5 a6 a7 (wz (R + 8)) (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rta_memset) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 64) (rta_ri_frame jk ra s0 s1 s2 s3 s4 s5)
                 /\ stk psegs m' lo (bv_unsigned sp - 64)
                 /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz PL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_run_init_entry) fc None m (seg_rom psegs)).

Theorem rta_run_init_s1_proof : rta_run_init_s1_stmt.
Proof.
  unfold rta_run_init_s1_stmt, rta_run_init_entry, rta_ri_ret1, rta_memset, rta_ri_frame. intros until PL.
  intros ST LO LOG [G1 G2] HR0 HR1 MI.
  unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 64%nat ST.
  do 18 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 2: memset returned (r + 8 .. r + 320 are 0); r->pl, r->efd, ds.zalloc, ds.zfree stored and the
    settings read, each access checked; on to deflateInit2_. *)
Definition rta_run_init_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL lv st fmt win wb ml iwb : Z) (j0 : list byte),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 32 <= 2 ^ 64 -> PL mod 8 = 0 ->
    (R + 320 <= PL \/ PL + 32 <= R) ->
    rw_cells psegs m R [CB 8 j0; CB 312 (U_run_init.zb 312)] ->
    ro_cells psegs m PL [C4 (wz lv); C4 (wz st); C4 (wz fmt); C4 (wz win); C4 (wz wb); C4 (wz ml); C4 (wz iwb)] ->
    - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 -> - 2 ^ 31 <= wb < 2 ^ 31 -> - 2 ^ 31 <= ml < 2 ^ 31 ->
    zshR psegs m R 40 -> zshR psegs m PL 4 ->
    (shad R + 40 <= R \/ R + 320 <= shad R) -> (shad PL + 4 <= R \/ R + 320 <= shad PL) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rta_ri_ret2) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz lv) (wz 8) (wz wb) (wz ml) (wz st) (wz rta_version) (wz 112)
                               (wz (R + 8)) (wz SHB) (wz rta_zalloc_entry) (wz rta_zfree_entry) s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rta_deflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' R (rta_ri_run1 PL)
                 /\ munch [(R, R + 320)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) a0 a1 a2 a3 a4 a5 a6 a7 (wz (R + 8)) (wz SHB) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz rta_ri_ret1) fc None m (seg_rom psegs)).

Theorem rta_run_init_s2_proof : rta_run_init_s2_stmt.
Proof.
  unfold rta_run_init_s2_stmt, rta_ri_ret1, rta_ri_ret2, rta_deflateInit2, rta_zalloc_entry, rta_zfree_entry,
    rta_version.
  intros until j0. intros HR0 HR1 HRA HP0 HP1 HPA DJ RUN SET Rlv Rst Rwb Rml ZR ZP DSH DSP MI.
  pose proof (munch_refl [(R, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zshR, shad, SHB in ZR, ZP, DSH, DSP. cbn [repeat] in ZR, ZP.
  do 3 zstep. bad_br.
  do 5 zsl. bad_br.
  do 6 zsl. bad_br.
  do 7 zsl. bad_br.
  do 6 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 7 zsl.
  rewrite !U_run_init.ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm R _ |- _ => change (rw_cells psegs mm R (rta_ri_run1 PL)) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 3: deflateInit2_ returned Z_OK; r->is's fields stored and inf_window_bits read, each access
    checked; on to inflateInit2_(&r->is, inf_window_bits, version, 112). *)
Definition rta_run_init_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 32 <= 2 ^ 64 -> PL mod 8 = 0 ->
    (R + 232 <= PL + 24 \/ PL + 28 <= R + 120) ->
    rw_cells psegs m (R + 120) [CB 112 (U_run_init.zb 112)] ->
    ro_cells psegs m (PL + 24) [C4 (wz iwb)] -> - 2 ^ 31 <= iwb < 2 ^ 31 ->
    zshR psegs m R 40 -> zshR psegs m PL 4 ->
    (shad R + 40 <= R + 120 \/ R + 232 <= shad R) -> (shad PL + 4 <= R + 120 \/ R + 232 <= shad PL) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rta_ri_ret3) sp gp tp t0 t1 t2 (wz R) (wz (PL + 24)) (wz (R + 120))
                               (wz iwb) (wz rta_version) (wz 112) a4 a5 a6 a7
                               s2 (wz SHB) (wz rta_zalloc_entry) (wz rta_zfree_entry) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_inflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) rta_ri_is1
                 /\ munch [(R + 120, R + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz SHB) (wz rta_zalloc_entry)
               (wz rta_zfree_entry) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_ri_ret2) fc None m (seg_rom psegs)).

Theorem rta_run_init_s3_proof : rta_run_init_s3_stmt.
Proof.
  unfold rta_run_init_s3_stmt, rta_ri_ret2, rta_ri_ret3, rta_inflateInit2, rta_zalloc_entry, rta_zfree_entry,
    rta_version.
  intros until iwb. intros HR0 HR1 HRA HP0 HP1 HPA DJ IS SET Riwb ZR ZP DSH DSP MI.
  pose proof (munch_refl [(R + 120, R + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zshR, shad, SHB in ZR, ZP, DSH, DSP. cbn [repeat] in ZR, ZP.
  bad_br.
  do 4 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl.
  rewrite !U_run_init.ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm (R + 120) _ |- _ => change (rw_cells psegs mm (R + 120) rta_ri_is1) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 4: inflateInit2_ returned Z_OK; on to malloc(65536).  No memory is touched. *)
Definition rta_run_init_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz rta_ri_ret4) sp gp tp t0 t1 t2 s0 s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_ri_ret3) fc None m (seg_rom psegs)).

Theorem rta_run_init_s4_proof : rta_run_init_s4_stmt.
Proof.
  unfold rta_run_init_s4_stmt, rta_ri_ret3, rta_ri_ret4, rta_malloc. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 5: the first malloc returned [p], not NULL: r->cbuf = p (checked); on to malloc(65536) again. *)
Definition rta_run_init_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 232) [C8 x] -> zshR psegs m (R + 232) 1 ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR (wz rta_ri_ret5) sp gp tp t0 t1 t2 (wz R) s1 (wz 65536)
                               a1' a2' a3 a4 a5 a6 a7 s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rta_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 232) [C8 p]
                 /\ munch [(R + 232, R + 240)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_ri_ret4) fc None m (seg_rom psegs)).

Theorem rta_run_init_s5_proof : rta_run_init_s5_stmt.
Proof.
  unfold rta_run_init_s5_stmt, rta_ri_ret4, rta_ri_ret5, rta_malloc. intros until R.
  intros HR0 HR1 HRA CB ZS HP MI.
  pose proof (munch_refl [(R + 232, R + 240)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  bad_br.
  do 4 zstep. bad_br.
  zstep. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 6: the second malloc returned [p], not NULL: r->obuf = p (checked); the frame is released; return. *)
Definition rta_run_init_s6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (rax s0x s1x s2x s3x s4x s5x : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (rta_ri_frame jk rax s0x s1x s2x s3x s4x s5x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 240) [C8 x] -> zshR psegs m (R + 240) 1 ->
    (R + 248 <= bv_unsigned sp \/ bv_unsigned sp + 64 <= R + 240) ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x p
                               a1' a2' a3 a4 a5 a6 a7 s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 240) [C8 p]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 240, R + 248)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_ri_ret5) fc None m (seg_rom psegs)).

Theorem rta_run_init_s6_proof : rta_run_init_s6_stmt.
Proof.
  unfold rta_run_init_s6_stmt, rta_ri_ret5, rta_ri_frame. intros until R.
  intros ST LO FR HR0 HR1 HRA CB ZS DJ HP MI.
  pose proof (munch_refl [(R + 240, R + 248)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  bad_br.
  do 4 zstep. bad_br.
  zstep.
  do 9 zstep.
  release_frame FR ST (bv_unsigned sp + 64).
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
