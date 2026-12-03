(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzBW.PGzputcB — gzputc's walks on gzio's ASan image; GzBW/PGzputcOkB composes them
(* reloc_lits: moved to the unpatched link (gzio5a) *)

    gzputc (ASan 0x892fc) has gzgetc shape (GzB/PGzgetcB): a 96-byte frame with s0 as frame pointer and sp
    aligned to 32, a fake-stack frame of class 0 ([__asan_stack_malloc_0], the UAR flag being 1) whose byte 32 is
    the local [buf[1]] (shadow F1 F1 F1 F1 01 F3 F3 F3), then gzputc's body, and the fake frame's release (F5
    poison, its flag byte cleared).  Its frame saves ra and s0..s7 (gzgetc's saves s8 too) and keeps the fake frame
    at sp1 + 16.  The body: NULL, a handle not writing or in error: -1; a pending seek cleared and gz_zero(state,
    skip) run (its failure: -1); then the byte stored into [in] when there is room, or gz_write(state, buf, 1). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.

Definition ggc_hd (B STR : Z) : list cell := [C8 (Z_to_bv 64 0x41b58ab3); C8 (Z_to_bv 64 STR); C8 (Z_to_bv 64 B)].
Definition ggc_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 1);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].
Definition ggc_f5 : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The compress_fuzzer proof's store and shadow-load hooks (as GzB/PGzgetcB). *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzputc's addresses: its entry, the return from __asan_stack_malloc_0, the NULL test, the release's two halves,
    and the returns from gz_zero and gz_write. *)
Definition GPC_B : Z := 0x98ecc.
Definition GPC_RA1 : Z := 0x98f30.
Definition GPC_D : Z := 0x98fc8.
Definition GPC_E : Z := 0x9919c.
Definition GPC_E2 : Z := 0x991d8.
Definition GPC_RAZ : Z := 0x99064.
Definition GPC_RAW : Z := 0x991f8.
(** 1.4: gz_error's entry and gzputc's return from it; the release's first half duplicated after gz_write's return. *)
Definition GPC_ERR : Z := 0x88d4c.
Definition GPC_RAE : Z := 0x99040.
Definition GPC_EW : Z := 0x9920c.

(** The prologue for a 32-aligned sp: the frame, the GOT reads, the UAR flag (1), up to the jal to
    __asan_stack_malloc_0 (1.4: s3 := c, s4 := the state, s7 := the shadow base; 1.3.1 used s2 / s3 / s6). *)
Lemma gzputc_wpro0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 96 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j1 j2 : list byte),
      ms = entry_st (wz GPC_RA1) (wz (usp + -96)) gp tp t0 t1 t2 (wz usp) (wz (usp + -96))
             (wz 64) (wz 0xd1d78) (wz 1) a3 a4 a5 a6 a7 s2 a1 a0 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 96, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -96)
      /\ rw_cells bsegs m1 (usp + -96) [C8 (wz 0); CB 8 j1; CB 8 j2; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                         C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc GPC_B m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB, GPC_B, GPC_RA1 in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 11 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -96) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the frame then sits 16 above the aligned sp. *)
Lemma gzputc_wpro16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 112 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (jg j1 j2 : list byte),
      ms = entry_st (wz GPC_RA1) (wz (usp + -112)) gp tp t0 t1 t2 (wz usp) (wz (usp + -112))
             (wz 64) (wz 0xd1d78) (wz 1) a3 a4 a5 a6 a7 s2 a1 a0 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 112, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -112)
      /\ rw_cells bsegs m1 (usp + -112) [CB 16 jg; C8 (wz 0); CB 8 j1; CB 8 j2; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                                          C8 s2; C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc GPC_B m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB, GPC_B, GPC_RA1 in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 112, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 11 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -112) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** After __asan_stack_malloc_0 returns the fake frame [f]: the frame pointer stored at sp1 + 16, the frame
    descriptor (PGzgetcB's [ggc_hd] at gzputc's pc and its description string [str], whose address the patched link
    moves apart from the code; nothing reads it), the local byte's shadow ([ggc_sh]), a1 = -1, up to the NULL
    test. *)
Lemma gzputc_wfr : forall (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 24 <= usp -> usp < 2 ^ 47 ->
  f + 64 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m (sp1 + 16) [CB 8 jx] -> rw_cells bsegs m f [CB 24 jh] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (str : Z),
      ms = MS (mkR (wz GPC_RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) (wz str) (wz GPC_B) (wz (-13))
                   a4 a5 a6 a7 (wz f) s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) (wz 2147450880)
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz GPC_D) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 16, sp1 + 24); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 16) [C8 (wz f)] /\ rw_cells bsegs m' f (ggc_hd GPC_B str)
      /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_sh)
    (MS (mkR (wz GPC_RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz 2147450880)
             s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPC_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr HX HD HS MI.
  unfold GPC_RA1, GPC_D, GPC_B, ggc_hd in *.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB bsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 16, sp1 + 24); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. br K0.
  do 24 ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HX|]. split; [exact HD| exact HS].
Qed.

(** The release, first half (from the body's end, the result in a0 at 1.4; a1 in 1.3.1): the local byte's shadow F8, the descriptor's
    magic 0x45e0360e, the frame being a fake one, its shadow F5, up to the load of its flag pointer. *)
Lemma gzputc_wep1 : forall (f : Z)
    (v ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m f [CB 8 jh] -> rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v (wz (-11)) a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                   (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPC_E2) fc None m' (seg_rom bsegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' f [C8 (wz 0x45e0360e)] /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_f5)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7
             s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPC_E) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hfr HD HS MI.
  unfold GPC_E, GPC_E2, ggc_f5 in *.
  apply (rw_cells_split_CB bsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (EF : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  zstep. ls. zstep. zstep. ls. zstep. br K0.
  do 9 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HD| exact HS].
Qed.

(** 1.4: the same first half, duplicated after gz_write's return (0x89b00; its test is bnez s2, to 0x89aa8). *)
Lemma gzputc_wep1w : forall (f : Z)
    (v ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m f [CB 8 jh] -> rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v (wz (-11)) a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f)
                   (wz (f ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPC_E2) fc None m' (seg_rom bsegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' f [C8 (wz 0x45e0360e)] /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_f5)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) (wz (f ≫ 3 + 2147450880)) s7
             s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPC_EW) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hfr HD HS MI.
  unfold GPC_EW, GPC_E2, ggc_f5 in *.
  apply (rw_cells_split_CB bsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (EF : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  zstep. ls. zstep. zstep. ls. zstep. br K0.
  do 9 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HD| exact HS].
Qed.

(** gzputc's saved registers: s7 .. s0 and ra, from the frame's byte 24. *)
Definition gpc_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The release, second half: the flag byte cleared through the frame's flag pointer (at f + 56; 1.4 loads it into a1
    through s2), the result already in a0, the saved registers, the return. *)
Lemma gzputc_wep2 : forall (f fl usp : Z) (v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (b : byte),
  0 < f -> f + 64 < 2 ^ 47 -> 0 < fl -> fl + 1 <= usp - 96 -> usp < 2 ^ 47 ->
  ro_cells bsegs m (f + 56) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 b] ->
  rw_cells bsegs m (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)]
      /\ rw_cells bsegs m' (usp + -72) (gpc_saved cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GPC_E2) fc None m (seg_rom bsegs)).
Proof.
  intros until b. intros Hf0 Hfh Hl0 Hlu Hu47 RF HF HSV MI.
  unfold GPC_E2, gpc_saved in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. ls. zstep. zstep.
  do 9 zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HF| exact HSV].
Qed.

(** zext.b of a word holding [cv]. *)
Lemma gpc_land255 : forall cv, Z.land (cv mod 18446744073709551616) 255 = Z.land cv 255.
Proof.
  intros cv. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  assert (E : cv = cv mod 18446744073709551616 + (cv / 18446744073709551616 * 2 ^ 56) * 2 ^ 8)
    by (pose proof (Z.div_mod cv 18446744073709551616 ltac:(lia)); lia).
  rewrite E at 2. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma gpc_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** lwu of a word holding a value below 2^32 (GzBW/PGzzeroB's [zx32_wzA]). *)
Lemma gpc_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** subw of a difference below 2^31 (GzBW/PGzwriteB's [swrap32_idA]). *)
Lemma gpc_swrap32 : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** gz_zero's entry (GzAW entries: gz_zero at 0x89724, gz_write at 0x88e18). *)
Definition GPC_GZZ : Z := 0x99320.
Definition GPC_GZW : Z := 0x9880c.

(** The body, from the NULL test.  The state's shadow reads come from the runtime ([solve_load_shz]: the state
    block is a live chunk, 8-aligned), as in PGzgetcB. *)
Section Body.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt fd path want inp outp direct how start eof past level strategy reset skip msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd pos mode size seek err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** NULL: -1 (a0 at 1.4, set before the test; the state is in s4). *)
Lemma gzputc_wnull : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 0) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz GPC_E) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 0) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GPC_D) fc None m (seg_rom bsegs)).
Proof.
  intros until m. unfold GPC_D, GPC_E.
  zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

Local Definition hd_ag (pos mode size err again : Z) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz again);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Lemma hd_again : forall (m : mem) (pos mode size seek err again : Z),
  length pad0 = 16%nat -> length pad1 = 4%nat -> firstn 4 (skipn 8 pad0) = le4 (wz again) ->
  rw_cells bsegs m A (hd pos mode size seek err) -> rw_cells bsegs m A (hd_ag pos mode size err again).
Proof.
  intros m pos mode size seek err again LP0 LP1 HAG GH. unfold gz_head in GH.
  apply (rw_cells_recast m A _ _ GH).
  - unfold hd_ag. cbn [cells_wf cell_wf]. rewrite ?length_firstn, ?length_skipn, LP0, LP1.
    repeat split; reflexivity.
  - unfold hd_ag. cbn [cells_bytes cbytes]. rewrite HAG. reflexivity.
Qed.

(** Not writing, or an error with no EAGAIN pending (1.4: [state->err != Z_OK && !state->again]): -1 (a0, set
    before the test). *)
Lemma gzputc_wnotw : forall (Σ : rts RT) (pos mode size seek err again : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos mode size seek err) -> - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (mode <> GZ_WRITE \/ (err <> 0 /\ again = 0)) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1' a2' a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz GPC_E) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_D) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hm He LP0 LP1 HAG Hag HN MI.
  unfold GPC_D, GPC_E. unfold GZ_WRITE in HN.
  pose proof (hd_again m pos mode size seek err again LP0 LP1 HAG GH) as GH'. clear GH. unfold hd_ag in GH'.
  zstep. br K0.
  (* B (UBSan): and a1,s4,7; bnez a1 (the handle alignment; A mod 8 = 0) *)
  zstep. zstep. ubr Kal.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  1: (apply evt_done; do 2 eexists; reflexivity).
  apply mod64_int_eq_l in K2; [|lia|lia].
  destruct HN as [HN|(HE & HAG0)]; [exfalso; exact (HN K2)|].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply HE; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  subst again.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done; do 2 eexists; reflexivity.
Qed.


(** A writing handle with no error, or an error with EAGAIN pending (1.4): gz_error(state, Z_OK, NULL) is called
    (0x89968; it clears the error and the again flag).  Both ways set a0 / a1 / a2 at 0x8995c, so the call state is
    exact. *)
Lemma gzputc_wtoerr : forall (Σ : rts RT) (pos size seek err again : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos GZ_WRITE size seek err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv bsegs m ->
  evt bsegs (eq (MS (mkR (wz GPC_RAE) sp gp tp t0 t1 t2 s0 s1 (wz A) (wz 0) (wz 0) a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6
                         (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz GPC_ERR) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_D) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG Hag HN MI.
  unfold GPC_D, GPC_ERR, GPC_RAE.
  pose proof (hd_again m pos GZ_WRITE size seek err again LP0 LP1 HAG GH) as GH'. clear GH.
  unfold hd_ag, GZ_WRITE in GH'.
  zstep. br K0.
  (* B (UBSan): and a1,s4,7; bnez a1 (the handle alignment; A mod 8 = 0) *)
  zstep. zstep. ubr Kal.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    zstep. zstep. zstep. zstep.
    apply evt_done. reflexivity.
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    zstep. zstep. zstep. zstep.
    apply evt_done. reflexivity.
Qed.

(** After gz_error returns (0x8996c), a pending skip: gz_zero(state) (1.4 takes the state only; the head's skip is
    an 8-byte field at 112 and no store is made here). *)
Lemma gzputc_wtozero : forall (Σ : rts RT) (pos size seek : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos GZ_WRITE size seek 0) -> skip <> 0 -> 0 <= skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word, ms' =
      MS (mkR (wz GPC_RAZ) sp gp tp t0 t1 t2 s0 s1 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB)
              s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz GPC_GZZ) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_RAE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk0 Hsk MI.
  unfold GPC_RAE, GPC_RAZ, GPC_GZZ. unfold gz_head, GZ_WRITE in GH.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep.
  zstep. brf K2.
  1: (exfalso; apply Hsk0; try rewrite Z.mod_small in K2 by lia; lia).
  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The test on size (0x8999c), reached with no skip pending or after gz_zero succeeded. *)
Definition GPC_P494 : Z := 0x99070.

(** After gz_error returns, no skip pending: to the test on size. *)
Lemma gzputc_wto494 : forall (Σ : rts RT) (pos size seek : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos GZ_WRITE size seek 0) -> skip = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word, ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz GPC_P494) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_RAE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk MI.
  unfold GPC_RAE, GPC_P494. unfold gz_head, GZ_WRITE in GH. rewrite Hsk in GH.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_zero's return (0x89990) with its result [r] (0 or -1): a0 = -1 set before the test; -1 goes to the release
    with the result -1, 0 to the test on size. *)
Lemma gzputc_wzret : forall (r : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  r = 0 \/ r = -1 ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F (wz (if r =? -1 then GPC_E else GPC_P494)) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (gzw r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GPC_RAZ) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hr. unfold GPC_RAZ, GPC_E, GPC_P494.
  rewrite gzw_wz.
  destruct Hr as [-> | ->]; cbn [Z.eqb Pos.eqb].
  - zstep. zstep. zstep. first [if_lit | br K0].
    apply evt_done. eexists. reflexivity.
  - zstep. zstep. zstep. first [if_lit | br K0].
    apply evt_done. eexists. reflexivity.
Qed.

(** The call of gz_write(state, buf, 1) from 0x89ad8: the byte c (s3) stored into the fake frame's byte 32 (the
    fake frame in s5 and s2). *)
Definition GPC_SLOW : Z := 0x991e4.

Lemma gzputc_wslow : forall (f cv : Z) (b : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < f -> f + 64 < 2 ^ 47 -> rw_cells bsegs m (f + 32) [C1 b] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists m' : mem,
      ms' = MS (mkR (wz GPC_RAW) sp gp tp t0 t1 t2 s0 s1 (wz A) (wz (f + 32)) (wz 1) a3 a4 a5 a6 a7 (wz f) (wz cv)
                    (wz A) (wz f) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz GPC_GZW) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (f + 32) [C1 (Z_to_bv 8 cv)]
      /\ munch [(f + 32, f + 33)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz f) (wz cv) (wz A) (wz f) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_SLOW) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hf0 Hfh HB MI. unfold GPC_SLOW, GPC_RAW, GPC_GZW.
  pose proof (munch_refl [(f + 32, f + 33)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. ls.
  zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact HB|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The test on size, nothing allocated (size = 0): to the slow path. *)
Lemma gzputc_w494z : forall (Σ : rts RT) (pos mode seek err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos mode 0 seek err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' a4', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4' a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz GPC_SLOW) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_P494) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold GPC_P494, GPC_SLOW. unfold gz_head in GH.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  apply evt_done. do 3 eexists. reflexivity.
Qed.

(** The test on size with buffers and room in [in] (have < size): the byte c stored at in + have, next_in pointed at
    [in] first if nothing was pending, avail_in and x.pos stepped; the result c & 255 (a1); on to the release.
    [hv] is have: the pending input's end less [in]. *)
Lemma gzputc_wfast : forall (Σ : rts RT) (lo pos mode size seek err ni ai ti no ao to N hv cv : Z) (p1 p2 : list byte)
    (bo : byte) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (inp, N) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos mode size seek err) -> 0 < size < 2 ^ 31 ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to p1 p2) -> 0 <= ai < 2 ^ 31 ->
  (ai <> 0 -> ni + ai - inp = hv) -> (ai = 0 -> hv = 0) -> 0 <= hv < size -> hv < N ->
  (ai <> 0 -> 0 < ni < 2 ^ 63) -> 0 < inp -> inp + N < 2 ^ 63 ->
  rw_cells bsegs m (inp + hv) [C1 bo] -> (inp + hv + 1 <= A \/ A + 248 <= inp + hv) ->
  - 2 ^ 62 <= pos < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (Z.land cv 255)) a1' a2' a3' a4' a5' a6' a7' s2 (wz cv) (wz A) s5 s6
              (wz ((A + 16) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz GPC_E) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (hd (pos + 1) mode size seek err)
      /\ rw_cells bsegs m' (A + 136) (zs_head (if ai =? 0 then inp else ni) (ai + 1) ti no ao to p1 p2)
      /\ rw_cells bsegs m' (inp + hv) [C1 (Z_to_bv 8 cv)]
      /\ munch [(A, A + 184); (inp + hv, inp + hv + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz cv) (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_P494) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW INA INP GH Hsz ZS Hai Hhv1 Hhv0 Hhv HhvN Hni Hinp0 Hinp1 BIN Hsep HP MI.
  unfold GPC_P494, GPC_E. unfold gz_head in GH. unfold zs_head in ZS.
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  pose proof (munch_refl [(A, A + 184); (inp + hv, inp + hv + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184); (inp + hv, inp + hv + 1)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 248; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx; right; right; left; exists inp, N; split; [exact INP| lia]. }
  assert (LND : Z.land (inp + hv) 7 = (inp + hv) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  (* the check on size; size <> 0 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. br K2.
  (* avail_in's check; lwu avail_in; next_in's and in's addresses *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite gpc_zx32 by lia.
  zstep. zstep. zstep.
  (* bnez avail_in *)
  zstep. brf K4.
  1: (assert (Ha : ai <> 0) by (try rewrite Z.mod_small in K4 by lia; lia); specialize (Hhv1 Ha); specialize (Hni Ha);
      replace (if ai =? 0 then inp else ni) with ni by (destruct (Z.eqb_spec ai 0); [contradiction| reflexivity])).
  2: (assert (Ha : ai = 0) by (try rewrite Z.mod_small in K4 by lia; lia); subst ai; pose proof (Hhv0 eq_refl) as Ehv;
      replace (if 0 =? 0 then inp else ni) with inp by reflexivity;
      (* nothing pending: next_in := in, behind in's and next_in's checks *)
      zstep; zstep; zstep; zstep; first [if_lit | br K5];
      zstep; zstep; zstep; first [if_lit | br K6];
      zstep; ls).
  (* both at 0x894fc: next_in's and in's checks; have = next_in + avail_in - in; have < size *)
  all: zstep; zstep; zstep; first [if_lit | br K7].
  (* B: ld a2,0(a2): next_in; add a5,a2,a5: next_in + avail_in *)
  all: zstep; zstep.
  all: try rewrite (Z.mod_small (ni + ai) 18446744073709551616) by lia.
  all: try rewrite (Z.mod_small (inp + 0) 18446744073709551616) by lia.
  (* B (UBSan, pointer overflow): bltu a5,a2; snez a2,a2; seqz a6,a5; xor a2,a2,a6; beqz a2 *)
  all: zstep; ubr Kp1.
  all: zstep; zstep; zstep; zstep; ubr Kp2.
  (* in's check: srl a2,a1,3; add a2,a2,s7; lbu a2,0(a2); bnez a2 *)
  all: zstep; zstep; zstep; zstep; first [if_lit | br K8].
  (* B: ld a2,0(a1): in; subw a1,a5,a2: have *)
  all: zstep; zstep.
  all: try rewrite (Z.mod_small inp 18446744073709551616) by lia.
  all: try rewrite (Z.mod_small (ni + ai) 18446744073709551616) by lia.
  all: try replace (ni + ai + - inp) with hv by lia.
  all: try replace (ni + ai - inp) with hv by lia.
  all: try replace (inp + 0 + - inp) with hv by lia.
  all: try replace (inp + 0 - inp) with hv by lia.
  all: try replace (inp + - inp) with hv by lia.
  all: try replace (inp - inp) with hv by lia.
  all: try rewrite (Z.mod_small hv 18446744073709551616) by lia.
  all: try rewrite (gpc_swrap32 hv) by lia.
  all: zstep; br K9.
  (* the byte's address in + have: sub a5,a5,a2; sll a5,a5,32; srl a1,a5,32; add a1,a2,a1 *)
  all: zstep; zstep; zstep; zstep.
  all: try rewrite (Z.mod_small inp 18446744073709551616) by lia.
  all: try rewrite (Z.mod_small (ni + ai) 18446744073709551616) by lia.
  all: try replace (ni + ai + - inp) with hv by lia.
  all: try replace (ni + ai - inp) with hv by lia.
  all: try replace (inp + 0 + - inp) with hv by lia.
  all: try replace (inp + 0 - inp) with hv by lia.
  all: try replace (inp + - inp) with hv by lia.
  all: try replace (inp - inp) with hv by lia.
  all: try rewrite (Z.mod_small hv 18446744073709551616) by lia.
  all: try rewrite (Z.mod_small hv 4294967296) by lia.
  all: try rewrite (Z.mod_small (inp + hv) 18446744073709551616) by lia.
  (* B (UBSan, pointer overflow of in + have): bltu a1,a2; snez a4,a2; seqz a5,a1; xor a4,a4,a5; beqz a4;
     beqz a2 (in = NULL) *)
  all: zstep; ubr Kp3.
  all: zstep; zstep; zstep; zstep; ubr Kp4.
  all: zstep; ubr Kp5.
  (* its shadow byte, read from the runtime at the current memory: 0, or a partial granule covering it *)
  all: pose proof (AM _ MU WM) as HAc.
  all: unfold keep in KP.
  all: destruct (proj2 (af_acc_live RT AF Σ _ inp N HAc KP) hv ltac:(lia)) as (b & HB & SB).
  all: unfold shad in HB.
  all: replace ((inp + hv) / 8) with (Z.shiftr (inp + hv) 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  all: pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  all: rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD.
  all: unfold sh_ok in SB.
  all: pose proof (Z.mod_pos_bound (inp + hv) 8 ltac:(lia)) as NM.
  all: zstep; zstep.
  all: destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K10]
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K10; zstep; rewrite ?LND; zstep; brf K11;
      [ | rewrite !signed_wz in K11 by lia; exfalso; lia ] ].
  (* sb s2: in[have] = c (the stepper finds a cell by a base and a literal offset, so the address is named);
     avail_in's check; avail_in + 1 *)
  all: remember (inp + hv) as q eqn:Eq in *.
  all: ls.
  all: zstep; zstep; first [if_lit | br K12].
  all: zstep; rewrite sx32_wz by lia.
  all: zstep; ls.
  (* x.pos's check (B: add a0,s4,16; srl a1,a0,3; add s7,a1,s7; lbu a1,0(s7); bnez a1) *)
  all: zstep; zstep; zstep; zstep; zstep; first [if_lit | br K13].
  (* B (UBSan, signed overflow of x.pos + 1): ld a2,0(a0); add a1,a2,1; blt a1,a2 *)
  all: zstep; zstep; zstep; ubr Kp6.
  (* B: lbu a2,0(s7); bnez a2 (x.pos's shadow again); sd a1,0(a0) *)
  all: zstep; zstep; first [if_lit | br K14].
  all: ls.
  (* zext.b a0,s3; on into the release (1.4 falls through) *)
  all: zstep.
  all: rewrite gpc_land255.
  all: apply evt_done; do 8 eexists; split; [reflexivity|].
  all: split; [exact GH|]; split; [exact ZS|]; split; [exact BIN|]; split; [exact MU|]; split; [exact WM| exact MI].
Qed.

(** The test on size with buffers but no room in [in] (have >= size; something is pending, since have = 0 when
    nothing is): to the slow path. *)
Lemma gzputc_wfull : forall (Σ : rts RT) (pos mode size seek err ni ai ti no ao to hv : Z) (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd pos mode size seek err) -> 0 < size < 2 ^ 31 ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to p1 p2) -> 0 < ai < 2 ^ 31 ->
  ni + ai - inp = hv -> size <= hv < 2 ^ 31 -> 0 < ni < 2 ^ 63 -> 0 < inp < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a0' a1' a2' a3' a4' a5' a6' a7' : word), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz GPC_SLOW) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 (wz SHB) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_P494) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA INA GH Hsz ZS Hai Hhv1 Hhv Hni Hinp MI.
  unfold GPC_P494, GPC_SLOW. unfold gz_head in GH. unfold zs_head in ZS.
  (* the check on size; size <> 0 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. br K2.
  (* avail_in's check; lwu avail_in; next_in's and in's addresses; bnez avail_in (taken) *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite gpc_zx32 by lia.
  zstep. zstep. zstep.
  zstep. brf K4.
  2: (exfalso; try rewrite Z.mod_small in K4 by lia; lia).
  (* next_in's check (add a6,a6,s7; lbu a6,0(a6); bnez a6) *)
  zstep. zstep. zstep. first [if_lit | br K7].
  (* B: ld a2,0(a2): next_in; add a5,a2,a5; the UBSan pointer-overflow checks of next_in + avail_in *)
  zstep. zstep.
  try rewrite (Z.mod_small (ni + ai) 18446744073709551616) by lia.
  zstep. ubr Kp1.
  zstep. zstep. zstep. zstep. ubr Kp2.
  (* in's check; B: ld a2,0(a1): in; subw a1,a5,a2: have *)
  zstep. zstep. zstep. zstep. first [if_lit | br K8].
  zstep. zstep.
  try rewrite (Z.mod_small inp 18446744073709551616) by lia.
  try rewrite (Z.mod_small (ni + ai) 18446744073709551616) by lia.
  try replace (ni + ai + - inp) with hv by lia.
  try replace (ni + ai - inp) with hv by lia.
  try rewrite (Z.mod_small hv 18446744073709551616) by lia.
  try rewrite (gpc_swrap32 hv) by lia.
  zstep. br K9.
  apply evt_done. do 8 eexists. reflexivity.
Qed.

(** gz_write's return (0x89aec) with the count [put] it wrote (0 or 1): the result c & 255 if it wrote the byte,
    else -1, in a0 (1.4); on to the release's duplicated first half (0x89b00). *)
Lemma gzputc_wwret : forall (put cv : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  put = 0 \/ put = 1 ->
  evt bsegs (fun ms' => exists a1',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if put =? 1 then Z.land cv 255 else -1)) a1' a2 a3 a4 a5 a6 a7
                    s2 (wz cv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz GPC_EW) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (gzw put) a1 a2 a3 a4 a5 a6 a7 s2 (wz cv) s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GPC_RAW) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hp. unfold GPC_RAW, GPC_EW.
  rewrite gzw_wz.
  destruct Hp as [-> | ->]; cbn [Z.eqb Pos.eqb].
  - (* nothing written: -1 *)
    do 5 zstep.
    rewrite gpc_land255.
    lazymatch goal with |- context [Z.lor ?x (Z.land cv 255)] =>
      let v := eval vm_compute in x in change x with v end.
    rewrite gpc_lor_ones by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia;
                             pose proof (Z.mod_pos_bound cv (2 ^ 8) ltac:(lia)); lia).
    replace (wz 18446744073709551615) with (wz (-1)) by (apply bv_eq; reflexivity).
    apply evt_done. eexists. reflexivity.
  - (* the byte written: c & 255 *)
    do 5 zstep.
    rewrite gpc_land255.
    lazymatch goal with |- context [Z.lor ?x (Z.land cv 255)] =>
      let v := eval vm_compute in x in change x with v end.
    rewrite Z.lor_0_l.
    apply evt_done. eexists. reflexivity.
Qed.

End Body.
