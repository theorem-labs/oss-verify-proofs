(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_run_init — G-W unit (both image): run_init(r, pl) at        , 190 instructions (          ,
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
                ).  As UU_run_init (memset of all 320 bytes, UBSan's alignment checks of [r] and [pl]) with every
      access to [r] and [pl] checked by ASan against zero shadow granules, as in UA_run_init.  The shadow offset is in
      s2; zalloc / zfree stay in s3 / s4.  The two buffers come from the harness's own rt_xmalloc (       ,
      UB_rt_alloc), which never returns NULL.  Callees: memset        , deflateInit2_        , inflateInit2_
             ; the failing checks              then abort, or [unimp].  Segments cut at each call. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.UU_rt_cur
  AsanUbsan.ZL2W.UB_rt_cur.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Definition rtb_ri_ret1 : Z := 0x86cd8.
Definition rtb_ri_ret2 : Z := 0x86dcc.
Definition rtb_ri_ret3 : Z := 0x86e70.
Definition rtb_ri_ret4 : Z := 0x86e7c.
Definition rtb_ri_ret5 : Z := 0x86e9c.
Definition rtb_memset : Z := 0x56a3c.
Definition rtb_deflateInit2 : Z := 0x882c0.
Definition rtb_inflateInit2 : Z := 0xa078c.
Definition rtb_version : Z := 0x21100.

Definition rtb_ri_frame (ra s0 s1 s2 s3 s4 : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition rtb_ri_run1 (PL : Z) : list cell :=
  [C8 (wz PL); CB 64 (U_run_init.zb 64); C8 (wz rtb_zalloc_entry); C8 (wz rtb_zfree_entry); CB 200 (U_run_init.zb 200);
   C4 (wz (-1)); CB 28 (U_run_init.zb 28)].

Definition rtb_ri_is1 : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 (U_run_init.zb 52); C8 (wz rtb_zalloc_entry); C8 (wz rtb_zfree_entry); C8 (wz 0);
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
  [ first [ (exfalso; lia) | (rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia)
          | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

(** Segment 1: entry to memset's entry, memset(r, 0, 320); the shadow offset is in s2. *)
Definition rtb_run_init_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> rtb_shadow_dyn + 8 <= lo ->
    UB_rt_cur.rtb_shadow_cells m ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtb_ri_ret1) (wz (bv_unsigned sp - 48)) gp tp t0 t1 t2 (wz R) (wz PL) (wz R)
                               (wz 0) (wz 320) a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_memset) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 48) (rtb_ri_frame ra s0 s1 s2 s3 s4)
                 /\ stk psegs m' lo (bv_unsigned sp - 48)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz PL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_run_init_entry) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s1_proof : rtb_run_init_s1_stmt.
Proof.
  unfold rtb_run_init_s1_stmt, rtb_run_init_entry, rtb_ri_ret1, rtb_memset, rtb_ri_frame. intros until PL.
  intros ST LO LOG [G1 G2] MI.
  unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 15 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 2: memset returned ([r] is 0); r->pl, r->efd, ds.zalloc, ds.zfree stored and the settings read, each
    access checked; on to deflateInit2_. *)
Definition rtb_run_init_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL lv st fmt win wb ml iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 32 <= 2 ^ 64 -> PL mod 8 = 0 ->
    (R + 320 <= PL \/ PL + 32 <= R) ->
    rw_cells psegs m R [CB 320 (U_run_init.zb 320)] ->
    ro_cells psegs m PL [C4 (wz lv); C4 (wz st); C4 (wz fmt); C4 (wz win); C4 (wz wb); C4 (wz ml); C4 (wz iwb)] ->
    - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 -> - 2 ^ 31 <= wb < 2 ^ 31 -> - 2 ^ 31 <= ml < 2 ^ 31 ->
    zshR psegs m R 40 -> zshR psegs m PL 4 ->
    (shad R + 40 <= R \/ R + 320 <= shad R) -> (shad PL + 4 <= R \/ R + 320 <= shad PL) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtb_ri_ret2) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz lv) (wz 8) (wz wb) (wz ml) (wz st) (wz rtb_version) (wz 112)
                               (wz SHB) (wz rtb_zalloc_entry) (wz rtb_zfree_entry) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_deflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' R (rtb_ri_run1 PL)
                 /\ munch [(R, R + 320)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rtb_ri_ret1) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s2_proof : rtb_run_init_s2_stmt.
Proof.
  unfold rtb_run_init_s2_stmt, rtb_ri_ret1, rtb_ri_ret2, rtb_deflateInit2, rtb_zalloc_entry, rtb_zfree_entry,
    rtb_version.
  intros until iwb. intros HR0 HR1 HRA HP0 HP1 HPA DJ RUN SET Rlv Rst Rwb Rml ZR ZP DSH DSP MI.
  pose proof (munch_refl [(R, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zshR, shad, SHB in ZR, ZP, DSH, DSP. cbn [repeat] in ZR, ZP.
  zstep. bad_br.
  do 3 zstep. bad_br.
  do 5 zsl. bad_br.
  do 6 zsl. bad_br.
  do 7 zsl. bad_br.
  do 4 zsl. bad_br.
  do 3 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 5 zsl. bad_br.
  do 7 zsl.
  rewrite !U_run_init.ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm R _ |- _ => change (rw_cells psegs mm R (rtb_ri_run1 PL)) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 3: deflateInit2_ returned Z_OK; r->is's fields stored and inf_window_bits read, each access checked;
    on to inflateInit2_(&r->is, inf_window_bits, version, 112). *)
Definition rtb_run_init_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 -> 0 <= PL -> PL + 32 <= 2 ^ 64 -> PL mod 8 = 0 ->
    (R + 232 <= PL + 24 \/ PL + 28 <= R + 120) ->
    rw_cells psegs m (R + 120) [CB 112 (U_run_init.zb 112)] ->
    ro_cells psegs m (PL + 24) [C4 (wz iwb)] -> - 2 ^ 31 <= iwb < 2 ^ 31 ->
    zshR psegs m R 40 -> zshR psegs m PL 4 ->
    (shad R + 40 <= R + 120 \/ R + 232 <= shad R) -> (shad PL + 4 <= R + 120 \/ R + 232 <= shad PL) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz rtb_ri_ret3) sp gp tp t0 t1 t2 (wz R) (wz (PL + 24)) (wz (R + 120))
                               (wz iwb) (wz rtb_version) (wz 112) a4 a5 a6 a7
                               (wz SHB) (wz rtb_zalloc_entry) (wz rtb_zfree_entry) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_inflateInit2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) rtb_ri_is1
                 /\ munch [(R + 120, R + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz rtb_zalloc_entry)
               (wz rtb_zfree_entry) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_ri_ret2) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s3_proof : rtb_run_init_s3_stmt.
Proof.
  unfold rtb_run_init_s3_stmt, rtb_ri_ret2, rtb_ri_ret3, rtb_inflateInit2, rtb_zalloc_entry, rtb_zfree_entry,
    rtb_version.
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
  match goal with H : rw_cells _ ?mm (R + 120) _ |- _ => change (rw_cells psegs mm (R + 120) rtb_ri_is1) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 4: inflateInit2_ returned Z_OK; on to rt_xmalloc(65536).  No memory is touched. *)
Definition rtb_run_init_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz rtb_ri_ret4) sp gp tp t0 t1 t2 s0 s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_ri_ret3) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s4_proof : rtb_run_init_s4_stmt.
Proof.
  unfold rtb_run_init_s4_stmt, rtb_ri_ret3, rtb_ri_ret4, rtb_xmalloc_entry. intros until m.
  bad_br.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment 5: rt_xmalloc returned [p]: r->cbuf = p (checked); on to rt_xmalloc(65536) again. *)
Definition rtb_run_init_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 232) [C8 x] -> zshR psegs m (R + 232) 1 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR (wz rtb_ri_ret5) sp gp tp t0 t1 t2 (wz R) s1 (wz 65536)
                               a1' a2' a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_xmalloc_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 232) [C8 p]
                 /\ munch [(R + 232, R + 240)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_ri_ret4) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s5_proof : rtb_run_init_s5_stmt.
Proof.
  unfold rtb_run_init_s5_stmt, rtb_ri_ret4, rtb_ri_ret5, rtb_xmalloc_entry. intros until R.
  intros HR0 HR1 HRA CB ZS MI.
  pose proof (munch_refl [(R + 232, R + 240)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. bad_br.
  zstep. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** Segment 6: rt_xmalloc returned [p]: r->obuf = p (checked); the frame is released; return. *)
Definition rtb_run_init_s6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (rax s0x s1x s2x s3x s4x : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (rtb_ri_frame rax s0x s1x s2x s3x s4x) ->
    0 <= R -> R + 320 <= 2 ^ 64 -> R mod 8 = 0 ->
    rw_cells psegs m (R + 240) [C8 x] -> zshR psegs m (R + 240) 1 ->
    (R + 248 <= bv_unsigned sp \/ bv_unsigned sp + 48 <= R + 240) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 48)) gp tp t0 t1 t2 s0x s1x p
                               a1' a2' a3 a4 a5 a6 a7 s2x s3x s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 240) [C8 p]
                 /\ stk psegs m' lo (bv_unsigned sp + 48)
                 /\ munch [(R + 240, R + 248)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_ri_ret5) fc None m (seg_rom psegs)).

Theorem rtb_run_init_s6_proof : rtb_run_init_s6_stmt.
Proof.
  unfold rtb_run_init_s6_stmt, rtb_ri_ret5, rtb_ri_frame. intros until R.
  intros ST LO FR HR0 HR1 HRA CB ZS DJ MI.
  pose proof (munch_refl [(R + 240, R + 248)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 4 zstep. bad_br.
  do 9 zstep.
  release_frame FR ST (bv_unsigned sp + 48).
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
