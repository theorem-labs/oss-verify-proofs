(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzB.PGzgetcB — gzgetc on gzio's ASan image
(* reloc_lits: moved to the unpatched link (gzio5a) *)

    gzgetc (ASan 0xa1dd8): a 96-byte frame with s0 as frame pointer and sp aligned to 32, a fake-stack frame of
    class 0 ([__asan_stack_malloc_0], the UAR flag being 1), the local byte's shadow F1 F1 F1 F1 01 F3 F3 F3, then
    gzgetc's body (NULL / not reading / an error: -1; a pushed-back byte; otherwise gz_read(state, local, 1)),
    and the fake frame's release (F5 poison, its flag byte cleared).  The prologue follows compress_fuzzer's inflate
    prologue: sp is 16-aligned, so its 32-alignment is one of two cases. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadContractsB GzKeepB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import UTrapB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The compress_fuzzer proof's store and shadow-load hooks (A/Zg_fastA_lit): fast stores, shadow facts ([zsh]) carried across
    stores and calls, and shadow loads read from the runtime ([solve_load_shz]). *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzgetc (0xa1dd8) and gzgetc_ (0xa20d0) are the same code at two addresses: their entry [B], the return from
    __asan_stack_malloc_0 [RA1], the NULL test [D], the release's two halves [E] / [E2], the return from gz_read
    [RA2], and the frame description string [STR] each points its fake frame at.  Every walk below takes the pair
    and splits on it first, then steps both copies with one script (the default goal selector is [all]). *)
Definition ggc_pcs (B RA1 D E E2 RA2 STR : Z) : Prop :=
  (B = 0x8b16c /\ RA1 = 0x8b1d0 /\ D = 0x8b268 /\ E = 0x8b3d0 /\ E2 = 0x8b40c /\ RA2 = 0x8b3b0 /\ STR = 0x1af8e).

Ltac ggc_pcs_cases PCS :=
  destruct PCS as (-> & -> & -> & -> & -> & -> & ->).

Lemma ggc_pcs_facts : forall B RA1 D E E2 RA2 STR, ggc_pcs B RA1 D E E2 RA2 STR ->
  0 < B < 2 ^ 20 /\ RA1 mod 2 = 0 /\ 0 < RA1 < 2 ^ 20 /\ RA2 mod 2 = 0 /\ 0 < RA2 < 2 ^ 20.
Proof. intros B RA1 D E E2 RA2 STR PCS. ggc_pcs_cases PCS; repeat split; reflexivity. Qed.

Local Set Default Goal Selector "all".

(** The prologue for a 32-aligned sp: the frame, the GOT reads, the UAR flag (1), up to the jal to
    __asan_stack_malloc_0. *)
Lemma gzgetc_wpro0 : forall (B RA1 D E E2 RA2 STR : Z) (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR -> stk bsegs m lo usp -> lo <= usp - 96 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j : list byte),
      ms = entry_st (wz RA1) (wz (usp + -96)) gp tp t0 t1 t2 (wz usp) (wz (usp + -96))
             (wz 64) (wz 859512) (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 96, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -96)
      /\ rw_cells bsegs m1 (usp + -96) [C8 (wz 0); CB 8 j; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                         C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc B m).
Proof.
  intros until m. intros PCS ST LO LOS SPH S32 CC MI. ggc_pcs_cases PCS.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 12 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -96) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the frame then sits 16 above the aligned sp. *)
Lemma gzgetc_wpro16 : forall (B RA1 D E E2 RA2 STR : Z) (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR -> stk bsegs m lo usp -> lo <= usp - 112 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (jg j : list byte),
      ms = entry_st (wz RA1) (wz (usp + -112)) gp tp t0 t1 t2 (wz usp) (wz (usp + -112))
             (wz 64) (wz 859512) (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 112, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -112)
      /\ rw_cells bsegs m1 (usp + -112) [CB 16 jg; C8 (wz 0); CB 8 j; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2;
                                          C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc B m).
Proof.
  intros until m. intros PCS ST LO LOS SPH S32 CC MI. ggc_pcs_cases PCS.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 112, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 12 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -112) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The fake frame's descriptor (its magic, the frame description string [STR], the function's pc [B]), the local
    byte's shadow (F1 F1 F1 F1 01 F3 F3 F3) and the released frame's shadow (F5). *)
Definition ggc_hd (B STR : Z) : list cell := [C8 (wz 0x41b58ab3); C8 (wz STR); C8 (wz B)].
Definition ggc_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 1);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].
Definition ggc_f5 : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].

(** After __asan_stack_malloc_0 returns the fake frame [f]: the frame pointer stored at sp1 + 8, the frame
    descriptor, the local byte's shadow, s3 = -1, up to the NULL test. *)
Lemma gzgetc_wfr : forall (B RA1 D E E2 RA2 STR : Z) (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh js : list byte),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 16 <= usp -> usp < 2 ^ 47 ->
  f + 64 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m (sp1 + 8) [CB 8 jx] -> rw_cells bsegs m f [CB 24 jh] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                   (wz (-13)) a4 a5 a6 a7 (wz f) s3 s4 (wz f) (wz 2147450880) (wz (f ≫ 3 + 2147450880))
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz D) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 8, sp1 + 16); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 8) [C8 (wz f)] /\ rw_cells bsegs m' f (ggc_hd B STR)
      /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_sh)
    (MS (mkR (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz 2147450880)
             s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros PCS Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr HX HD HS MI.
  ggc_pcs_cases PCS.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB bsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 8, sp1 + 16); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. br K0.
  do 24 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HX|]. split; [exact HD| exact HS].
Qed.

(** The release, first half (from the body's end): the local byte's shadow F8, the descriptor's magic 0x45e0360e,
    the frame being a fake one, its shadow F5, up to the load of its flag pointer. *)
Lemma gzgetc_wep1 : forall (B RA1 D E E2 RA2 STR : Z) (f : Z)
    (v ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jh js : list byte),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m f [CB 8 jh] -> rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v (wz (-11)) a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6
                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz E2) fc None m' (seg_rom bsegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' f [C8 (wz 0x45e0360e)] /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_f5)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880))
             s8 s9 s10 s11 t3 t4 t5 t6) F (wz E) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros PCS Hf0 Hf64 Hfh Hfr HD HS MI.
  ggc_pcs_cases PCS.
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

(** The release, second half: the flag byte cleared through the frame's flag pointer (at f + 56), the result,
    the saved registers, the return. *)
Lemma gzgetc_wep2 : forall (B RA1 D E E2 RA2 STR : Z) (f fl usp : Z) (v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : word)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (b : byte),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  0 < f -> f + 64 < 2 ^ 47 -> 0 < fl -> fl + 1 <= usp - 96 -> usp < 2 ^ 47 ->
  ro_cells bsegs m (f + 56) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 b] ->
  rw_cells bsegs m (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 s9 s10 s11
                   t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)]
      /\ rw_cells bsegs m' (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra])
    (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz E2) fc None m (seg_rom bsegs)).
Proof.
  intros until b. intros PCS Hf0 Hfh Hl0 Hlu Hu47 RF HF HSV MI.
  ggc_pcs_cases PCS.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. ls. zstep. zstep.
  do 10 zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HF| exact HSV].
Qed.

(** The body, from the NULL test to the release or to the call of gz_read.  The state's shadow reads come from the
    runtime ([solve_load_shz]: the state is a live chunk, 8-aligned); the pending byte's shadow byte from [acc] on
    its buffer (a live chunk too). *)
Definition GZ_RD_A : Z := 0x8aa18.

Section Body.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (fd path size want inp outp direct how start eof past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

(** 1.4's head: the word [ag] (again) sits at offset 76, in pad0's bytes [8,12). *)
Local Notation hd have nxt pos mode ag err :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd); C8 (wz path);
   C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0));
   C4 (wz how); C4 (wz ag); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

Lemma gzgetc_wnull : forall (B RA1 D E E2 RA2 STR : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  evt bsegs (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz E) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom bsegs)).
Proof using.
  intros until m. intros PCS. ggc_pcs_cases PCS.
  zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

(** Refused by 1.4's entry test: not reading, or a serious error with no stall and nothing buffered: -1. *)
Lemma gzgetc_wnotread : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos mode ag err) -> - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  - 2 ^ 31 <= ag < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  (mode <> GZ_READ \/ (err <> 0 /\ err <> -5 /\ ag = 0 /\ have = 0)) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' a3' s4' s8', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 (wz A) s4' s5 (wz SHB) s7 s8' s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA IN GH Hm He Hag Hh HN MI. ggc_pcs_cases PCS.
  unfold GZ_READ in HN.
  zstep. br K0.
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA HA8; lia).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  1: (apply evt_done; do 5 eexists; reflexivity).
  apply mod64_int_eq_l in K2; [|lia|lia].
  destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN K2)|].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. brf K4.
  1: (exfalso; apply mod64_int_eq_l in K4; lia).
  zstep. brf K5.
  1: (exfalso; apply mod64_int_eq_l in K5; lia).
  subst ag have.
  zstep. zstep. zstep. zstep. first [if_lit | br K6].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K7].
  zstep. zstep. zstep. first [if_lit | br K8].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K9].
  apply evt_done; do 5 eexists; reflexivity.
Qed.

(** A byte pending in out: x.have, x.pos, x.next stepped; the byte's check passes on its buffer's shadow byte
    ([acc]: 0, or a partial granule covering it); the byte is the result (s3). *)
Lemma gzgetc_wfast : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (lo have nxt pos err P N : Z) (bt : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  In (P, N) (rt_live RT Σ) -> P <= nxt < P + N ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ 0 err)
  -> (err = 0 \/ err = -5 \/ (err <> 0 /\ err <> -5 /\ - 2 ^ 31 <= err < 2 ^ 31)) -> 0 < have < 2 ^ 31 ->
  rw_cells bsegs m nxt [C1 bt] -> (nxt + 1 <= A \/ A + 248 <= nxt) ->
  - 2 ^ 62 <= pos < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' s8' (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned bt)) a1' a2' (wz 1) a4 a5 a6 a7 s2 (wz A) (wz nxt) s5
              (wz SHB) s7 s8' s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (hd (have - 1) (nxt + 1) (pos + 1) GZ_READ 0 err)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA LOW INA INP HnP GH Herr HH Hb Hd HP MI. ggc_pcs_cases PCS.
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA| lia]).
  assert (LND : Z.land nxt 7 = nxt mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  unfold GZ_READ in GH.
  zstep. br K0.
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA HA8; lia).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [-> | [-> | (He1 & He2 & He3)]].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  3: (br K4; zstep; br K4'; zstep; zstep; zstep; zstep; first [if_lit | br K4a]; zstep; rewrite sx32_wz by lia;
      zstep; first [if_lit | br K4b]; zstep; zstep; zstep; first [if_lit | br K4c]; zstep; rewrite sx32_wz by lia;
      zstep; br K4d).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. br K8.
  zstep. zstep. first [if_lit | br K8'].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. first [if_lit | br K9].
  zstep. zstep. zstep. ubr KOP.
  zstep. zstep. first [if_lit | br K9b].
  ls.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K10].
  zstep. zstep. zstep. zstep. ubr KON.
  zstep. zstep. first [if_lit | br K10b].
  ls.
  zstep. zstep. zstep.
  (* the pending byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ P N HAc KP) (nxt - P) ltac:(lia)) as (b & HB & SB).
  replace (P + (nxt - P)) with nxt in HB, SB by lia.
  unfold shad in HB.
  replace (nxt / 8) with (Z.shiftr nxt 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound nxt 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K11]; zstep
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K11; zstep; rewrite ?LND; zstep; brf K12;
      [ zstep | rewrite !signed_wz in K12 by lia; exfalso; lia ] ].
  apply evt_done; do 4 eexists; split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** Nothing pending: the call of gz_read(state, f + 32, 1), the local byte at 32 in the fake frame. *)
Lemma gzgetc_wtoread : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (f nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> 0 < f -> f + 64 < 2 ^ 47 ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ 0 err) -> (err = 0 \/ err = -5) -> mem_inv bsegs m ->
  evt bsegs (eq (MS (mkR (wz RA2) sp gp tp t0 t1 t2 s0 s1 (wz A) (wz (f + 32)) (wz 1) (wz (-5)) a4 a5 a6 a7 s2 (wz A)
                         (wz (f + 32)) (wz f) (wz SHB) s7 (wz (A ≫ 3 + 2147450880)) s9 s10 s11 t3 t4 t5 t6)
                    F (wz GZ_RD_A) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 (wz f) (wz SHB) s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz D) fc None m (seg_rom bsegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA INA Hf0 Hfh GH Herr MI. ggc_pcs_cases PCS.
  unfold GZ_READ in GH. unfold GZ_RD_A.
  zstep. br K0.
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA HA8; lia).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [-> | ->].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K8].
  do 5 zstep.
  apply evt_done; reflexivity.
Qed.

(** gz_read returned 0 (nothing read): -1, the result already in s3. *)
Lemma gzgetc_wafter : forall (B RA1 D E E2 RA2 STR : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  evt bsegs (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6) F (wz E) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RA2) fc None m (seg_rom bsegs)).
Proof using.
  intros until m. intros PCS. ggc_pcs_cases PCS.
  zstep. zstep. zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

End Body.
