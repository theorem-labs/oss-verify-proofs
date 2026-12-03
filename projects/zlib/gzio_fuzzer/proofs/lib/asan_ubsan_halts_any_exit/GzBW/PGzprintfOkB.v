(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB WalkB KitB GzReadKitB PGzgetcB PGzgetcOkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzprintfB.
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

(** gzprintf's addresses: its entry, the return from __asan_stack_malloc_0, gzvprintf's entry, the return from it,
    and the release's second half. *)
Definition GPF_B : Z := 0x9a65c.
Definition GPF_RA1 : Z := 0x9a6cc.
Definition GPF_V : Z := 0x998c0.
Definition GPF_RAV : Z := 0x9a770.
Definition GPF_E2 : Z := 0x9a7ac.

(** gzprintf's saved registers (s4 .. s0 and ra, from the entry's sp - 96), its va area (a2..a7, from the entry's
    sp - 48), and the fake frame's shadow with the va_list's 8 bytes addressable. *)
Definition gpf_saved (ra s0 s1 s2 s3 s4 : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition gpf_va (a2 a3 a4 a5 a6 a7 : word) : list cell := [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7].
Definition gpf_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** The prologue for a 32-aligned sp: the frame, the GOT reads, the va area, the UAR flag (1), up to the jal to
    __asan_stack_malloc_0 (s2 := the format, s4 := the file). *)
Lemma gzpf_wpro0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 128 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j1 j2 j3 : list byte),
      ms = entry_st (wz GPF_RA1) (wz (usp + -128)) gp tp (wz 859512) (wz 859520) t2 (wz (usp + -48))
             (wz (usp + -128)) (wz 64) a1 a2 a3 a4 a5 (wz 1) a7 a1 (wz SHB) a0 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 128, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -128)
      /\ rw_cells bsegs m1 (usp + -128) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3] ++ gpf_saved ra s0 s1 s2 s3 s4
                                         ++ gpf_va a2 a3 a4 a5 a6 a7))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc GPF_B m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB, GPF_B, GPF_RA1, gpf_saved, gpf_va in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 8 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -128)) by lia.
  replace (32 * ((usp + -128) / 32)) with (usp + -128) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G1. lstep. clear G3. lstep. lstep. lstep. clear G2. lstep. clear G4.
  do 4 lstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the frame then sits 16 above the aligned sp. *)
Lemma gzpf_wpro16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                              s11 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 144 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (jg j1 j2 j3 : list byte),
      ms = entry_st (wz GPF_RA1) (wz (usp + -144)) gp tp (wz 859512) (wz 859520) t2 (wz (usp + -48))
             (wz (usp + -144)) (wz 64) a1 a2 a3 a4 a5 (wz 1) a7 a1 (wz SHB) a0 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 144, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -144)
      /\ rw_cells bsegs m1 (usp + -144) ([CB 16 jg; C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3]
                                         ++ gpf_saved ra s0 s1 s2 s3 s4 ++ gpf_va a2 a3 a4 a5 a6 a7))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc GPF_B m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB, GPF_B, GPF_RA1, gpf_saved, gpf_va in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 8 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -128)) by lia.
  replace (32 * ((usp + -128) / 32)) with (usp + -144) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G1. lstep. clear G3. lstep. lstep. lstep. clear G2. lstep. clear G4.
  do 4 lstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** After __asan_stack_malloc_0 returns the fake frame [f]: the format back in a1 and the file in a0, the frame
    pointer stored at sp1 + 24, the frame descriptor (PGzgetcB's [ggc_hd] at gzprintf's pc and its description
    string [str]; nothing reads it), the va_list's shadow ([gpf_sh]), va := s0 stored at f + 32, the call of
    gzvprintf(file, format, s0). *)
Lemma gzpf_wfr : forall (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 fm fl s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh jv js : list byte),
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 32 <= usp -> usp < 2 ^ 47 ->
  f + 64 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m (sp1 + 24) [CB 8 jx] -> rw_cells bsegs m f [CB 24 jh] -> rw_cells bsegs m (f + 32) [CB 8 jv] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (str : Z),
      ms = entry_st (wz GPF_RAV) (wz sp1) gp tp t0 t1 t2 (wz (usp + -48)) (wz sp1) fl fm (wz (usp + -48))
             (wz str) (wz GPF_B) a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) (wz f) s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc GPF_V m'
      /\ munch [(sp1 + 24, sp1 + 32); (f, f + 24); (f + 32, f + 40);
                (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 24) [C8 (wz f)] /\ rw_cells bsegs m' f (ggc_hd GPF_B str)
      /\ rw_cells bsegs m' (f + 32) [C8 (wz (usp + -48))] /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) gpf_sh)
    (MS (mkR (wz GPF_RA1) (wz sp1) gp tp t0 t1 t2 (wz (usp + -48)) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 fm
             (wz 2147450880) fl s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPF_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr HX HD HV HS MI.
  unfold entry_st, GPF_RA1, GPF_RAV, GPF_V, GPF_B, ggc_hd, gpf_sh in *.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB bsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 24, sp1 + 32); (f, f + 24); (f + 32, f + 40);
                          (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep. br K0.
  do 25 ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|].
  split; [exact WM|]. split; [exact MI|].
  split; [exact HX|]. split; [exact HD|]. split; [exact HV| exact HS].
Qed.

(** The release, first half (from gzvprintf's return, its result in a0): the va_list's shadow F8, the descriptor's
    magic 0x45e0360e, the frame being a fake one, its shadow F5, up to the load of its flag pointer. *)
Lemma gzpf_wep1 : forall (f : Z)
    (v ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m f [CB 8 jh] -> rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v (wz (-11)) a2 a3 a4 a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) (wz f)
                   s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GPF_E2) fc None m' (seg_rom bsegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' f [C8 (wz 0x45e0360e)] /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) ggc_f5)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) (wz f) s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz GPF_RAV) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hfr HD HS MI.
  unfold GPF_RAV, GPF_E2, ggc_f5 in *.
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
  split; [first [exact MU | replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU]|].
  split; [exact WM|]. split; [exact MI|].
  split; [exact HD| exact HS].
Qed.

(** The release, second half: the flag byte cleared through the frame's flag pointer (at f + 56), sp back from s0,
    the saved registers, the return (gzvprintf's result still in a0). *)
Lemma gzpf_wep2 : forall (f fl usp : Z) (v cra cs0 cs1 cs2 cs3 cs4 : word)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (b : byte),
  0 < f -> f + 64 < 2 ^ 47 -> 0 < fl -> fl + 1 <= usp - 144 -> usp < 2 ^ 47 ->
  ro_cells bsegs m (f + 56) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 b] ->
  rw_cells bsegs m (usp + -96) (gpf_saved cra cs0 cs1 cs2 cs3 cs4) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)]
      /\ rw_cells bsegs m' (usp + -96) (gpf_saved cra cs0 cs1 cs2 cs3 cs4))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (usp + -48)) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 (wz f) s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz GPF_E2) fc None m (seg_rom bsegs)).
Proof.
  intros until b. intros Hf0 Hfh Hl0 Hlu Hu47 RF HF HSV MI.
  unfold GPF_E2, gpf_saved in *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. ls. zstep. zstep.
  do 6 zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HF| exact HSV].
Qed.

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(* ------------------------------------------------------------------------- *)
(* The head: from gzprintf's entry to gzvprintf's (PGzputcOkB's [gpc_head] with gzprintf's frame)               *)
(* ------------------------------------------------------------------------- *)

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.  (* B: RT_iface's form by name, as GzB/PGzgetcOkB *)
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 144 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

(** What the head leaves at gzvprintf's entry: the runtime with the fake frame [f] pushed, gzprintf's frame from
    [sp1] (its slot at [sp1 + 24] holding [f], the saved registers at [usp - 96], the va area at [usp - 48]), the
    fake frame's descriptor, its va_list (s0) and shadow, and the client's memory at [Σ] unchanged. *)
Definition GPF_H (Σ1 : rts RT) (sp1 f str : Z) (m3 : mem) (a2 a3 a4 a5 a6 a7 : word) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 128 \/ sp1 = usp - 144) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists j0 jg, rw_cells bsegs m3 sp1 [CB 24 j0; C8 (wz f)]
                   /\ rw_cells bsegs m3 (sp1 + 32) [CB (Z.to_nat (usp + -96 - (sp1 + 32))) jg])
  /\ rw_cells bsegs m3 (usp + -96) (gpf_saved ra s0 s1 s2 s3 s4) /\ rw_cells bsegs m3 (usp + -48) (gpf_va a2 a3 a4 a5 a6 a7)
  /\ rw_cells bsegs m3 f (ggc_hd GPF_B str) /\ rw_cells bsegs m3 (f + 32) [C8 (wz (usp + -48))]
  /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) gpf_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma gpf_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc GPF_B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (str : Z) (t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (entry_st (wz GPF_RAV) (wz sp1) gp tp t0' t1' t2' (wz (usp + -48)) (wz sp1) a0 a1
                                    (wz (usp + -48)) (wz str) (wz GPF_B) a5' a6' a7' (wz f) (wz (f ≫ 3 + 2147450880))
                                    (wz f) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc GPF_V m3)) cf
       /\ GPF_H Σ1 sp1 f str m3 a2 a3 a4 a5 a6 a7).
Proof using AF SM0 FDO MST HA0 MI0 STK0 LOU USPH USP16 LOW FRMAX CRED TPA.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  assert (MID : forall (sp1 : Z) (m1 : mem) (j0 jx jg : list byte),
    (sp1 = usp - 128 \/ sp1 = usp - 144) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo sp1 ->
    rw_cells bsegs m1 sp1 [CB 24 j0; CB 8 jx] ->
    rw_cells bsegs m1 (sp1 + 32) [CB (Z.to_nat (usp + -96 - (sp1 + 32))) jg] ->
    rw_cells bsegs m1 (usp + -96) (gpf_saved ra s0 s1 s2 s3 s4) ->
    rw_cells bsegs m1 (usp + -48) (gpf_va a2 a3 a4 a5 a6 a7) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz GPF_RA1) (wz sp1) gp tp (wz 859512) (wz 859520) t2 (wz (usp + -48))
                                   (wz sp1) (wz 64) a1 a2 a3 a4 a5 (wz 1) a7 a1 (wz SHB) a0 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 F fc (e_stack_malloc 0) m1)) cf ->
    rz bsegs cf T).
  { intros sp1 m1 j0 jx jg HSP SP32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 VA1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside].
      split; [| exact I]. intros R. apply Ha. left. ul. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz GPF_RA1) (wz sp1) gp tp (wz 859512) (wz 859520) t2 (wz (usp + -48)) (wz sp1) (wz 64) a1 a2
                a3 a4 a5 (wz 1) a7 a1 (wz SHB) a0 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2, FUT. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (f, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 0 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 56 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (f + 32) 8 (wr_at_sub m2 f 56 (f + 32) 8 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia))
      as (jv & HVA).
    destruct (wr_at_rw_CB m2 (shad f) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 8) with 8%nat in HVA, SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells bsegs m2 sp1 [CB 24 j0; CB 8 jx]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells bsegs m2 (sp1 + 32) [CB (Z.to_nat (usp + -96 - (sp1 + 32))) jg]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize] in Hy. rewrite Nat.add_0_r, Z2Nat.id in Hy by lia. lia. }
    assert (SAV2 : rw_cells bsegs m2 (usp + -96) (gpf_saved ra s0 s1 s2 s3 s4)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold gpf_saved in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (VA2 : rw_cells bsegs m2 (usp + -48) (gpf_va a2 a3 a4 a5 a6 a7)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ VA1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold gpf_va in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    change [CB 24 j0; CB 8 jx] with ([CB 24 j0] ++ [CB 8 jx]) in SL2.
    apply rw_cells_app in SL2 as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 24) with 24 in SLb.

    eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      replace (ret_pc (wz GPF_RA1)) with (wz GPF_RA1) by (symmetry; apply ret_pc_even; unfold GPF_RA1; lia).
      exact (gzpf_wfr sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 a1 a0 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh jv js8 F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) FPL SLb HDR HVA SHF
               MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & str & -> & MU3 & WM3 & MI3 & SLb3 & HDR3 & HVA3 & SHF3)
                                                 & Hc3').
    clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons;
        [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons;
        [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
      change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3.
      lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 0 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 0) with 64 in N1, N2. rewrite (shad_add f 64) in N2 by lia. change (64 / 8) with 8 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (SLa3 : rw_cells bsegs m3 sp1 [CB 24 j0]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SLa| exact MU3| exact WM3|].
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (GAP3 : rw_cells bsegs m3 (sp1 + 32) [CB (Z.to_nat (usp + -96 - (sp1 + 32))) jg]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. ul. }
    assert (SAV3 : rw_cells bsegs m3 (usp + -96) (gpf_saved ra s0 s1 s2 s3 s4)).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold gpf_saved.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (VA3 : rw_cells bsegs m3 (usp + -48) (gpf_va a2 a3 a4 a5 a6 a7)).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact VA2| exact MU3| exact WM3|]. unfold gpf_va.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk bsegs m3 lo sp1)
      by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    apply Hk. exists Σ1, sp1, f, m3, str, w0, w1, w2, e5, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold GPF_H. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|].
    split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split; [exists j0, jg; split; [| exact GAP3]|].
    { change [CB 24 j0; C8 (wz f)] with ([CB 24 j0] ++ [C8 (wz f)]). apply rw_cells_app. split; [exact SLa3|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 24) with 24. exact SLb3. }
    split; [exact SAV3|]. split; [exact VA3|]. split; [exact HDR3|]. split; [exact HVA3|]. split; [exact SHF3| exact AG03]. }

  destruct A32 as [A32|A32].
  - pose proof (gzpf_wpro0 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                  t6 F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j1 & j2 & j3 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    apply rw_cells_app in FR1 as (FRa & FRb). cbn [cells_size csize Nat.add] in FRb.
    replace (usp + -128 + Z.of_nat 32) with (usp + -96) in FRb by lia.
    apply rw_cells_app in FRb as (SAV1 & VA1). unfold gpf_saved in VA1. cbn [cells_size csize Nat.add] in VA1.
    replace (usp + -96 + Z.of_nat 48) with (usp + -48) in VA1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [C8 (wz 0); CB 8 j1; CB 8 j2] [CB 8 j3]) in FRa.
    cbn [app cells_size csize Nat.add] in FRa.
    replace (usp - 128) with (usp + -128) in MU1 by lia.
    apply (MID (usp + -128) m1 _ j3 [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa);
      [| exact SAV1| exact VA1| exact Hc1'].
    replace (Z.to_nat (usp + -96 - (usp + -128 + 32))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (gzpf_wpro16 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6 F fc m STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & jg0 & j1 & j2 & j3 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    apply rw_cells_app in FR1 as (FRa & FRb). cbn [cells_size csize Nat.add] in FRb.
    replace (usp + -144 + Z.of_nat 48) with (usp + -96) in FRb by lia.
    apply rw_cells_app in FRb as (SAV1 & VA1). unfold gpf_saved in VA1. cbn [cells_size csize Nat.add] in VA1.
    replace (usp + -96 + Z.of_nat 48) with (usp + -48) in VA1 by lia.
    change (rw_cells bsegs m1 (usp + -144) ([CB 16 jg0; C8 (wz 0)] ++ [CB 8 j1] ++ [CB 8 j2; CB 8 j3])) in FRa.
    apply rw_cells_app in FRa as (FRa1 & FRa2). cbn [cells_size csize Nat.add] in FRa2.
    apply rw_cells_app in FRa2 as (FRb1 & GAPx). cbn [cells_size csize Nat.add] in GAPx.
    apply (rw_cells_merge bsegs m1 _ [] [CB 16 jg0; C8 (wz 0)] []) in FRa1. cbn [app cells_size csize Nat.add] in FRa1.
    apply (rw_cells_merge bsegs m1 _ [] [CB 8 j2; CB 8 j3] []) in GAPx. cbn [app cells_size csize Nat.add] in GAPx.
    replace (usp + -144 + Z.of_nat 24 + Z.of_nat 8) with (usp + -144 + 32) in GAPx by lia.
    assert (SL1 : rw_cells bsegs m1 (usp + -144) [CB 24 (cells_bytes [CB 16 jg0; C8 (wz 0)]); CB 8 j1]).
    { change [CB 24 (cells_bytes [CB 16 jg0; C8 (wz 0)]); CB 8 j1]
        with ([CB 24 (cells_bytes [CB 16 jg0; C8 (wz 0)])] ++ [CB 8 j1]).
      apply rw_cells_app. split; [exact FRa1|]. cbn [cells_size csize Nat.add]. exact FRb1. }
    replace (usp - 144) with (usp + -144) in MU1 by lia.
    apply (MID (usp + -144) m1 _ j1 (cells_bytes [CB 8 j2; CB 8 j3]) ltac:(lia)
             ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 SL1); [| exact SAV1| exact VA1| exact Hc1'].
    replace (Z.to_nat (usp + -96 - (usp + -144 + 32))) with 16%nat by lia. exact GAPx.
Qed.

End Head.

(* ------------------------------------------------------------------------- *)
(* The tail: from gzvprintf's return (0x8aa44) to gzprintf's (PGzputcOkB's [gpc_tail] with gzprintf's frame)     *)
(* ------------------------------------------------------------------------- *)

Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 144 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

Lemma gpf_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -96) (gpf_saved cra cs0 cs1 cs2 cs3 cs4) ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz (usp + -48)) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f)
                                         (wz (f ≫ 3 + 2147450880)) (wz f) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz GPF_RAV) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4
                                   s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -96) (gpf_saved cra cs0 cs1 cs2 cs3 cs4)).
Proof using AF MST FRS2 LOW2 LOU USPH F0 F64 FLO FPL.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzpf_wep1 f v ra sp gp tp t0 t1 t2 (wz (usp + -48)) s1 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m4 jh js F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons;
      [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3.
    lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -96) (gpf_saved cra cs0 cs1 cs2 cs3 cs4)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold gpf_saved.
    cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzpf_wep2 f fl usp v cra cs0 cs1 cs2 cs3 cs4 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             (wz (f ≫ 3 + 2147450880)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** A model action's post followed by machine steps with no model action left ([mret]): the action's refinement
    with the later post (a tail call: gzprintf ends with gzvprintf's result). *)
Lemma implMA_tailA : forall {St A : Type} (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (act : @M St A) s (Q1 Q : A -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF act s Q1 c ->
  (forall a s' c', Q1 a s' c' -> implMA bsegs node nstep obsF (mret a) s' Q c') ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros St A nstep act s Q1 Q c H1 H2 Hf. eapply cps_seq; [exact (H1 Hf)|]. apply cps_of_each.
  intros c' (a & s' & mo1 & Hp & Ho & Hq).
  pose proof (H2 a s' c' Hq) as H3. unfold implMA in H3.
  eapply cps_conseq;
    [apply H3; split; [intros tr mo' Hp'; unfold mret in Hp'; cbn in Hp'; destruct Hp' as (E & _); discriminate E
                      | exact I]
    | intros c0 E; exact E|].
  intros c'' (a' & s'' & mo2 & Hp2 & Ho2 & Hq2). unfold mret in Hp2. cbn in Hp2. destruct Hp2 as (E & E2 & _).
  injection E as Ea Es. subst a' s'' mo2.
  exists a, s', mo1. split; [exact Hp|]. split; [exact (obsF_trans' _ _ _ Ho Ho2)| exact Hq2].
Qed.

(** A runtime class range at or above [lo] is on the stack (KitAW's [bs_stack_after] argument). *)
Lemma pf_stack_hi : forall (RT : rt_sig) (AF : art_facts RT) Σ (m : mem) B n lo, ART RT Σ m ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= B -> 0 < n -> rng_class RT Σ B n -> B + n <= USTACK_TOP - 10.
Proof.
  intros RT AF Σ m B n lo HART Hlo HB Hn Hrng.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
  - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
  - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
  - lia.
  - unfold SEGTOP_A, STACK_WIN in *. lia.
Qed.

(** The strings of a va_list lie at or above its [sp] and are not empty (their NUL). *)
Lemma pf_str_bufs : forall (m : mem) sp slots args, GzPrintf.vargs_ok bsegs m sp slots args ->
  Forall (fun '(B, n) => sp <= B /\ 0 < n) (IcptSnB.str_bufs slots args).
Proof.
  intros m sp slots args. revert slots. induction args as [|a args IH]; intros slots Hok.
  - destruct slots; constructor.
  - destruct slots as [|w slots]; [cbn in Hok; contradiction|].
    cbn in Hok. destruct Hok as [Ha Hrest].
    destruct a as [v|b|str]; cbn [IcptSnB.str_bufs]; [exact (IH slots Hrest)| exact (IH slots Hrest)|].
    constructor; [| exact (IH slots Hrest)].
    cbn in Ha. destruct Ha as (slack & _ & _ & _ & Hle). cbv beta iota. split; [exact Hle| unfold zlen; lia].
Qed.

(** Bytes kept where the memory agrees. *)
Lemma pf_bytes_keep : forall (m m' : mem) A bs, bytes_at bsegs m A bs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (length bs) -> m' x = m x) -> bytes_at bsegs m' A bs.
Proof. intros m m' A bs H Hag. exact (GzCall.bytes_at_agree bsegs m m' A bs H Hag). Qed.

(** A va_list's arguments at a lower [sp] and a memory that agrees on the stack above the old one (their strings
    end 16 below the stack's top: [pf_stack_hi]). *)
Lemma pf_vargs_keep : forall (m m' : mem) (sp sp' : Z) (slots : list word) (args : list gz_arg),
  GzPrintf.vargs_ok bsegs m sp slots args -> sp' <= sp ->
  Forall (fun '(B, n) => B + n <= USTACK_TOP - 10) (IcptSnB.str_bufs slots args) ->
  (forall a : word, sp <= bv_unsigned a < USTACK_TOP -> m' a = m a) ->
  GzPrintf.vargs_ok bsegs m' sp' slots args.
Proof.
  intros m m' sp sp' slots args. revert slots.
  induction args as [|a args IH]; intros slots Hok Hsp Hb Hag; [exact I|].
  destruct slots as [|w slots]; [cbn in Hok; contradiction|].
  cbn in Hok |- *. destruct Hok as [Ha Hrest].
  destruct a as [v|b|str]; cbn [IcptSnB.str_bufs] in Hb.
  - split; [exact Ha| exact (IH slots Hrest Hsp Hb Hag)].
  - split; [exact Ha| exact (IH slots Hrest Hsp Hb Hag)].
  - apply Forall_cons_iff in Hb as [Hb1 Hb2]. cbv beta iota in Hb1.
    split; [| exact (IH slots Hrest Hsp Hb2 Hag)].
    cbn [GzPrintf.varg_ok] in Ha |- *.
    destruct Ha as (slack & Hby & Hc & Hsl & Hle).
    remember ((- (bv_unsigned w + zlen str + 1)) mod 8) as k eqn:Ek.
    assert (Hk : 0 <= k < 8) by (rewrite Ek; apply Z.mod_pos_bound; lia).
    exists (firstn (Z.to_nat k) slack).
    assert (Lk : zlen (firstn (Z.to_nat k) slack) = k).
    { unfold zlen in *. rewrite firstn_length_le by lia. lia. }
    assert (Lb : Z.of_nat (length (gz_bytes (str ++ [0]))) = zlen str + 1).
    { unfold gz_bytes, zlen. rewrite map_length, app_length. cbn [length]. lia. }
    split; [| split; [exact Hc| split; [lia| lia]]].
    rewrite <- (firstn_skipn (Z.to_nat k) slack) in Hby. rewrite app_assoc in Hby.
    apply bytes_at_app in Hby as [Hby _].
    apply (pf_bytes_keep m m' _ _ Hby). intros x Hx. apply Hag.
    rewrite app_length, Nat2Z.inj_add, Lb in Hx. unfold zlen in Lk. lia.
Qed.

(** 1.4: errno's cell (musl's TLS word at TP_A - 164) is the client's static memory, so the release's flag
    byte (never the client's) misses it (GzBW/PGzputcOkB's [gpc_errno_static], word for word). *)
Lemma gpf_errno_static : forall x, TP_A - 164 <= x < TP_A - 160 -> client_static x.
Proof.
  intros x Hx. unfold TP_A in Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [cbn [CLIENT_STATIC In]; right; right; right; left; reflexivity| lia].
  - intros (lo' & hi' & Hin & Hr). unfold RT_STATIC in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). exact Hin.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contract: the head, gzvprintf by its contract at sp1, the tail                                           *)
(* ------------------------------------------------------------------------- *)

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis SM0 : stack_malloc_contract RT 0.  (* B: RT_iface's form by name, as GzB/PGzgetcOkB *)

Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The finish: from gzvprintf's return, the tail, then the contract's post, at a credit [cr] with the refund [rf]
    (PGzputcOkB's [gpc_finish] with gzprintf's frame: its va area above the saved registers).  The env comes back by
    [law_A_keep] from the entry ([Σ], [m]) and the current point ([Σ2], [m4]): the fake frame is fresh at [Σ], the
    flag byte is outside the client's memory at [Σ2]. *)
Lemma gpf_finish : forall (cr : Z) (rf : option G * Z -> Z) (lv : nat) (R : option G * Z -> St -> mem -> word -> Prop)
    (f0 : option G) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (va2 va3 va4 va5 va6 va7 : word)
    (F' : bvmap 5 word) (fc' : bv 32) (v : word) (jh js : list byte) (cf4 : config),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 144 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr + rf r <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x ->
     ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  errno_cellA m4 ->
  stk bsegs m4 lo (bv_unsigned sp + -96) ->
  rw_cells bsegs m4 (bv_unsigned sp + -96) (gpf_saved ra s0 s1 s2 s3 s4) ->
  rw_cells bsegs m4 (bv_unsigned sp + -48) (gpf_va va2 va3 va4 va5 va6 va7) ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' -> errno_cellA m' -> R r s' m' v) ->
  frm0 fc' ->
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp + -48)) s1' v a1 a2 a3 a4 a5 a6 a7
                                         (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz fA) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz GPF_RAV) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5
                                s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) R r s'' ms'
                              /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4
    Hec4 STK4 SAV4 VA4 HD4 SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -96) (gpf_saved ra s0 s1 s2 s3 s4)).
  - eapply cps_conseq.
    + exact (gpf_tail RT AF Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (VA6 : rw_cells bsegs m6 (usp + -48) (gpf_va va2 va3 va4 va5 va6 va7)).
    { eapply (rw_cells_transport bsegs _ m4 m6); [exact VA4| exact MU6| exact WM6|]. unfold gpf_va.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -96) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - apply (stk_merge bsegs m6 (usp + -96) (usp + -48) usp); [| | lia].
        + pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. unfold gpf_saved in S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -96 + Z.of_nat 48) with (usp + -48) in S by lia. exact S.
        + pose proof (stk_of_rw_cells bsegs _ _ _ VA6) as S. unfold gpf_va in S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -48 + Z.of_nat 48) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0|
                                                                                        rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        (* 1.4: errno's cell, past the release's writes (the fake frame, its shadow, the flag byte) *)
        assert (Hec6 : errno_cellA m6).
        { refine (errno_munch m4 m6 _ Hec4 MU6 WM6 _). cbn [disjoint_from].
          pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & FR3 & _). change (fs_size 0) with 64 in FR3.
          assert (FLE : fl + 1 <= TP_A - 164 \/ TP_A - 160 <= fl).
          { destruct (Z_lt_le_dec fl (TP_A - 164)) as [L|L]; [left; lia|].
            destruct (Z_lt_le_dec fl (TP_A - 160)) as [L2|L2]; [|right; lia].
            exfalso. apply FLN. right; left. exact (gpf_errno_static fl (conj L L2)). }
          unfold TP_A, SEGTOP_A in *. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
        exact (HR m6 KEEP WM6 Hec6).
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The model, the callee and the instance laws the walk uses. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzprintf = GPF_B.
Hypothesis Hpcv : pc_of FGzvprintf = GPF_V.
Hypothesis Hstk : 144 + RT_STACK <= stack_of FGzprintf /\ 144 + stack_of FGzvprintf <= stack_of FGzprintf.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGzvprintf + 1 <= fk_of FGzprintf)%nat /\ (lv_of FGzvprintf <= lv_of FGzprintf)%nat
                  /\ 0 <= cr_of FGz_init.
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HK : 0 <= K.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
(** 1.4: gz_error's credit row is not negative (the contracts' [+ 2 * cr_of FGz_error]). *)
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
Hypothesis HV : gzvprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.

Local Notation flusho := (cr_flusho C K phi PHI0 (cr_of FGz_init)).
Local Notation backo := (cr_backo C K phi).

Theorem gzprintf_okA : gzprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Proof.
  unfold gzprintf_stmtAr, call_contract_Ar. intros f file Fm fmt args slots out Hgv Hsh Hlen Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Hat & Hfmt & Ha1 & Eslots & Hvok & Hp1 & Hp2 & Hlit & Hwok & Hec).
  subst a1 slots.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  (* sp as the word of its value everywhere, so the post is at [wz usp] *)
  set (usp := bv_unsigned sp) in * |-.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Henv, Hcall, HA |- *.
  assert (USP0 : 0 <= usp) by (clear - RSP; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (LOU : lo + 144 + RT_STACK <= usp) by (destruct Hstk as (Hs1 & _); lia).
  assert (LOWu : rt_sp0 RT Σ - STACK_WIN <= usp) by ul.
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by (destruct Hres as (Hf0 & _); lia).
  pose proof (proj2 (proj2 Hres)) as Hcri.
  assert (HCK : 0 <= (C + K) * zlen out) by (apply Z.mul_nonneg_nonneg; [lia| unfold zlen; lia]).
  assert (Hfl0 : 0 <= flusho f).
  { destruct f as [g|]; [|cbn [cr_flusho]; lia].
    destruct Hat as [[_ Hok] _]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as Hgo. gz_ok_parts Hgo.
    unfold cr_flusho. destruct (g_mode g =? GZ_WRITE); [|lia]. unfold cr_flusha.
    pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as A0.
    pose proof (gz_Phi_nonneg C K phi HC HK Hphi g ltac:(lia) ltac:(lia)) as P0. lia. }
  assert (CRED : 1 <= rt_credit RT Σ) by lia.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  eapply cps_conseq;
    [exact (gpf_head RT AF SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 (wz Fm) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & str & t0' & t1' & t2' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3
                  & (j0 & jg & SL3 & GAP3) & SAV3 & VA3 & HD3 & HV3 & SH3 & AG03).
  assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x ->
                    ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2.
    split; assumption. }
  (* gzprintf's frame from sp1, the stack to usp *)
  assert (STKF3 : stk bsegs m3 sp1 (usp + -96)).
  { apply (stk_merge bsegs m3 sp1 (sp1 + 32) (usp + -96)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 32 + (usp + -96 - (sp1 + 32))) with (usp + -96) in S by lia. exact S. }
  assert (STKs3 : stk bsegs m3 sp1 usp).
  { apply (stk_merge bsegs m3 sp1 (usp + -96) usp); [exact STKF3| | destruct HSP; subst sp1; lia].
    apply (stk_merge bsegs m3 (usp + -96) (usp + -48) usp); [| | lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SAV3) as S. unfold gpf_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -96 + Z.of_nat 48) with (usp + -48) in S by lia. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ VA3) as S. unfold gpf_va in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -48 + Z.of_nat 48) with usp in S by lia. exact S. }
  assert (STKu : stk bsegs m3 lo usp)
    by (apply (stk_merge bsegs m3 lo sp1 usp); [exact STK3| exact STKs3| destruct HSP; subst sp1; ul]).
  (* the env at m3, by law_A_keep from the entry, then at sp1 *)
  assert (AGR3 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   outside (fp_of addr (owned f)) (bv_unsigned a) -> m3 a = m a)
    by (intros a H _ _; rewrite EUSP in H; exact (AG03 a H)).
  destruct (HlawA Σ Σ c s m (owned f) (wz usp) tp lo s m m3 (owned f) (wz usp) Henv HART (Z.le_refl _) Henv HART
              AGR3 WM3 MI3 ltac:(rewrite EUSP; exact STKu)) as [Henv3 Hfr3].
  (* 1.4: errno's cell, kept by the head (the client's static memory) *)
  assert (Hec3 : errno_cellA m3).
  { destruct Hec as [ve Hve]. exists ve. apply (GzCall.rw_cells_agree bsegs m m3 _ _ Hve). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. apply AG03. right; left. apply gpf_errno_static. lia. }
  pose proof (Lmono _ _ _ _ _ (wz usp) (wz usp) [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)) as Hfr3E.
  assert (HenvS : env c s m3 (owned f) (wz sp1) tp lo).
  { apply (Lpush c s m3 m3 (owned f) (wz usp) (wz sp1) tp lo Henv3);
      [rewrite ESP1, EUSP; destruct HSP; subst sp1; ul| apply munch_refl| apply wmono_refl| exact MI3]. }
  assert (HenvSA : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned f) (wz sp1) tp lo).
  { split; [exact HenvS| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  (* the handle, the format and the va_list at m3 *)
  assert (AGS : forall x : word, usp <= bv_unsigned x < USTACK_TOP -> m3 x = m x).
  { intros x Hx. apply AG03. left. exact Hx. }
  assert (Hat3 : at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m3 a0).
  { destruct Hat as [Hf Ha0]. split; [| exact Ha0].
    destruct f as [g|]; [| exact Hf].
    assert (KEEP03 : keeps bsegs (fp_of addr (owned (Some g))) m m3).
    { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
      apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
      split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
             (proj1 (Hapi g eq_refl)) KEEP03). }
  pose proof (Forall_inv HBs) as HBf. cbv beta iota in HBf.
  pose proof (pf_str_bufs m usp _ _ Hvok) as Hsb.
  assert (Hstr : Forall (fun '(B, _) => usp <= B) (IcptSnB.str_bufs [a2; a3; a4; a5; a6; a7] args))
    by (refine (Forall_impl _ _ Hsb); intros [B n] [H _]; exact H).
  assert (Hshi : Forall (fun '(B, n) => B + n <= USTACK_TOP - 10) (IcptSnB.str_bufs [a2; a3; a4; a5; a6; a7] args)).
  { pose proof (Forall_inv_tail HBs) as HBt. rewrite Forall_forall in Hsb, HBt |- *. intros [B n] Hin.
    specialize (Hsb (B, n) Hin). specialize (HBt (B, n) Hin). cbv beta iota in Hsb, HBt |- *.
    destruct Hsb as [HB Hn]. destruct (HBt Hn) as [_ Hrng].
    exact (pf_stack_hi RT AF Σ m B n usp HART LOWu HB Hn Hrng). }
  assert (Hfmt3 : IcptSnB.fmt_inA bsegs m3 Fm (usp + -48) fmt).
  { destruct Hfmt as [Hst | (Hb & Hc & Hlo' & Hvf & Hhi & Hps)]; [left; exact Hst| right].
    assert (Lb : Z.of_nat (length (gz_bytes (fmt ++ [0]))) = zlen fmt + 1).
    { unfold gz_bytes, zlen. rewrite map_length, app_length. cbn [length]. lia. }
    destruct (HBf ltac:(unfold zlen; lia)) as [_ Hrng].
    pose proof (pf_stack_hi RT AF Σ m Fm (zlen fmt + 1) usp HART LOWu Hvf ltac:(unfold zlen; lia) Hrng) as Htop.
    split; [| split; [exact Hc| split; [exact Hlo'| split; [lia| split; [exact Hhi| exact Hps]]]]].
    apply (pf_bytes_keep m m3 _ _ Hb). intros x Hx. apply AGS. rewrite Lb in Hx. lia. }
  assert (Hva3 : GzPrintf.vargs bsegs m3 sp1 (usp + -48) [a2; a3; a4; a5; a6; a7] args).
  { split; [| split; [destruct HSP; subst sp1; lia| ]].
    - pose proof (rw_cells_bytes_at bsegs _ _ _ VA3) as Hb. unfold gpf_va in Hb. exact Hb.
    - exact (pf_vargs_keep m m3 usp sp1 _ _ Hvok ltac:(destruct HSP; subst sp1; lia) Hshi AGS). }
  assert (Hplace : IcptSnB.vsn_placeA Fm (usp + -48) fmt [a2; a3; a4; a5; a6; a7] args).
  { split; [exact Hp1|]. split; [unfold zlen; cbn [length Z.of_nat]; ul|].
    intros str' w ws E1 E2. pose proof (Hp2 str' w ws E1 E2). lia. }
  (* gzvprintf's caller buffers at m3 *)
  assert (HBs3 : Forall (fun '(B, n) => 0 < n -> acc bsegs m3 B n /\ rng_class RT Σ1 B n)
                   ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs [a2; a3; a4; a5; a6; a7] args)).
  { destruct Hfmt as [Hat0 | (Hb & Hc & Hlo' & Hvf & Hhi & Hps)].
    - destruct (Hlit Hat0) as (L & k & HinL & HL1 & HL2). pose proof Hat0 as (_ & _ & HF1 & HF2 & _).
      constructor.
      + intros Hn. split.
        * pose proof (af_acc_lits RT AF Σ1 m3 ART3) as HL. rewrite Forall_forall in HL.
          specialize (HL _ HinL). cbn [fst snd] in HL.
          intros i Hi. destruct (HL (Fm - L + i) ltac:(lia)) as (b & Hb & Hok').
          exists b. replace (L + (Fm - L + i)) with (Fm + i) in Hb, Hok' by lia. split; assumption.
        * right; right; right. unfold GzPrintf.FMT_LO, GzPrintf.FMT_HI in *. unfold SEGTOP_A. lia.
      + exact (bs_stack_after RT AF Σ Σ1 m m3 usp _ HART ART3 SP1 VS1 LOWu Hstr (Forall_inv_tail HBs)).
    - apply (bs_stack_after RT AF Σ Σ1 m m3 usp _ HART ART3 SP1 VS1 LOWu);
        [constructor; [cbn; lia| exact Hstr]| exact HBs]. }
  (* gzvprintf(file, format, s0) at sp1, by its contract; then the tail *)
  pose proof (HV f file Fm (usp + -48) fmt args [a2; a3; a4; a5; a6; a7] out Hgv Hsh Hlen Hroom Hapi) as HCv.
  rewrite Hpcv in HCv.
  change (gzprintf gops gfuel f fmt args) with (gzvprintf gops gfuel f fmt args).
  eapply implMA_tailA.
  { apply (HCv (wz GPF_RAV) (wz sp1) gp tp t0' t1' t2' (wz (usp + -48)) (wz sp1) a0 (wz Fm) (wz (usp + -48)) (wz str)
             (wz GPF_B) a5' a6' a7' (wz fA) (wz (fA ≫ 3 + 2147450880)) (wz fA) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
             F' fc m3 c s lo Σ1 (pin PMc mo0) c3).
    - exact HenvSA.
    - cbv beta. split; [exact Hat3|]. split; [exact Hfmt3|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite ESP1; exact Hva3|]. split; [exact Hplace|]. split; [exact Hlit| split; [exact Hwok| exact Hec3]].
    - exact HBs3.
    - rewrite ESP1. destruct Hstk as (_ & HSv). destruct HSP; subst sp1; lia.
    - rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART3.
    - unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [rewrite SP1; exact LOW|].
      split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|].
      clear - SP32. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia.
    - rewrite FRS1. cbn [length]. destruct Hres as (Hfv & _). lia.
    - rewrite CR1. lia.
    - rewrite LV1. destruct Hres as (_ & Hlv & _). lia.
    - exact HA3. }
  intros [fr rr] s' cf' (Σ2 & HA4 & Hfr4' & Hcr4 & Hsp04 & Hvsh4 & Hlv4 & Hlk4).
  destruct (asta_eq RT Σ2 _ _ cf' HA4) as (ms4 & (Hpost & Haft) & HA4e). clear HA4.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F4 & fc4 & m4 &
                     -> & Hfc4 & HenvA4 & Hfr4 & Hkp4 & HR4).
  pose proof HenvA4 as (Henv4 & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
  destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4. cbn [ms_mem fst snd] in *.
  replace (ret_pc (wz GPF_RAV)) with (wz GPF_RAV) in HA4e by (symmetry; apply ret_pc_even; unfold GPF_RAV; lia).
  (* back in gzprintf: its frame from sp1 kept (law_frame_above); the env at the entry's sp *)
  assert (AGF : forall q cs, rw_cells bsegs m3 q cs -> sp1 <= q -> rw_cells bsegs m4 q cs).
  { intros q cs Hc Hq. apply (rw_cells_agree_nw bsegs m3 m4 _ _ Hc). intros y1 Hy1.
    apply (Labove c s s' m3 m4 (wz sp1) ERRNO_IV y1 Hfr4); [rewrite ESP1; lia|].
    unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct HSP; subst sp1; unfold TP_A; ul. }
  pose proof (AGF _ _ SL3 ltac:(lia)) as SL4.
  pose proof (AGF _ _ GAP3 ltac:(destruct HSP; subst sp1; lia)) as GAP4.
  pose proof (AGF _ _ SAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
  pose proof (AGF _ _ VA3 ltac:(destruct HSP; subst sp1; lia)) as VA4.
  assert (STKF4 : stk bsegs m4 sp1 (usp + -96)).
  { apply (stk_merge bsegs m4 sp1 (sp1 + 32) (usp + -96)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 32 + (usp + -96 - (sp1 + 32))) with (usp + -96) in S by lia. exact S. }
  assert (STK4' : stk bsegs m4 lo (usp + -96))
    by (apply (stk_merge bsegs m4 lo sp1 (usp + -96)); [exact STK4| exact STKF4| destruct HSP; subst sp1; ul]).
  assert (STK4s : stk bsegs m4 sp1 usp).
  { apply (stk_merge bsegs m4 sp1 (usp + -96) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
    apply (stk_merge bsegs m4 (usp + -96) (usp + -48) usp); [| | lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SAV4) as S. unfold gpf_saved in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -96 + Z.of_nat 48) with (usp + -48) in S by lia. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ VA4) as S. unfold gpf_va in S. cbn [cells_size csize Nat.add] in S.
      replace (usp + -48 + Z.of_nat 48) with usp in S by lia. exact S. }
  pose proof (Lpop c s' m4 (owned fr) (wz usp) (wz sp1) tp lo s m (owned f) Henv4 (proj1 Henv)
                ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1, EUSP; exact STK4s)) as Henv5.
  assert (Henv5A : env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned fr) (wz usp) tp lo).
  { split; [exact Henv5| split; [exact Htp4| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]]. }
  assert (Hfr5 : frame c s s' m m4 (wz usp) ERRNO_IV).
  { apply (Ltrans _ _ _ _ _ _ _ _ _ Hfr3E).
    exact (Lmono _ _ _ _ _ (wz usp) _ ERRNO_IV ERRNO_IV Hfr4 ltac:(rewrite ESP1, EUSP; destruct HSP; subst sp1; lia) (fun x H => H)). }
  (* the fake frame and its shadow, writable for the release *)
  assert (INF4 : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite Hfr4', FRS1; left; reflexivity).
  destruct (af_frames_wr RT AF Σ2 m4 fA 0 ART4 INF4) as [Wf4 Ws4]. change (fs_size 0) with 64 in Wf4, Ws4.
  change (64 - 8) with 56 in Wf4. change (64 / 8) with 8 in Ws4.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in Ws4. rewrite <- E3 in Ws4.
  destruct (wr_at_rw_CB m4 fA 8 (wr_at_sub m4 fA 56 fA 8 Wf4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh4 & HD4).
  destruct (wr_at_rw_CB m4 (fA ≫ 3 + 2147450880) 8 Ws4 ltac:(lia)) as (js4 & SH4).
  change (Z.to_nat 8) with 8%nat in HD4, SH4.
  eapply (gpf_finish (flusho f + (C + K) * zlen out + 1 + 2 * cr_of FGz_error) (fun r => backo (fst r))
            (lv_of FGzprintf)
            (fun r0 q0 n0 w0 => res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f
                                  GzPrintf.SN_TEXT_MAX file r0 q0 n0 w0 /\ sz_keep f (fst r0) /\ errno_cellA n0)
            f (fr, rr) s s' c Σ Σ2 (fun _ => True) (cfg_model cf') m m4 fA lo)
    with (v := b0).
  + exact fdfs_only_true.
  + exact mat_stable_true.
  + exact Henv.
  + exact HART.
  + exact Hcall.
  + rewrite EUSP. exact LOU.
  + rewrite Hfr4', FRS1. reflexivity.
  + rewrite Hsp04. exact SP1.
  + rewrite Hvsh4. exact VS1.
  + cbv beta. cbn [fst] in Hcr4 |- *. lia.
  + rewrite LV1 in Hlv4. destruct Hres as (_ & Hlv & _). lia.
  + rewrite LV1 in Hlk4. exact Hlk4.
  + exact F0.
  + exact F64.
  + exact FLO.
  + exact FPL.
  + rewrite EUSP. exact FRESH.
  + exact ART4.
  + exact MI4.
  + exact Henv5A.
  + exact Hfr5.
  + exact (proj2 (proj2 HR4)).
  + rewrite EUSP. exact STK4'.
  + rewrite EUSP. exact SAV4.
  + rewrite EUSP. exact VA4.
  + exact HD4.
  + exact SH4.
  + intros m' K' WM' Hec'. cbn [fst snd] in *. destruct HR4 as (((Ea0 & Hrf) & Hrng & Hstep & Hapir) & Hszk & _).
    split; [| split; [exact Hszk| exact Hec']]. split; [split; [exact Ea0|]| split; [exact Hrng| split; [exact Hstep| exact Hapir]]].
    destruct fr as [g'|]; [| exact I].
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m4 m' file g' Hrf
             (proj1 (Hapir g' eq_refl)) K').
  + exact Hfc4.
  + rewrite EUSP. exact (asta_pin RT Σ2 _ _ cf' HA4e).
Qed.

End Main.
