(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/B/X_atexit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 290 of its 324 lines of code are new or changed and 375 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface I_lift X_atexit Zlib_iface Zh_kit Zc_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Local Notation wz := (Z_to_bv 64).

Definition fz_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma fz_wA0 : forall (usp lo D n : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 192 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jw : list byte),
      ms = entry_st (wz 0x84e80) (wz (usp + -192)) gp tp t0 t1 t2 (wz usp) (wz (usp + -192))
             (wz 128) a1' a2' a3 a4 a5 a6 a7 s2 (wz n) (wz D) s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 192, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -192)
      /\ rw_cells bsegs m1 (usp + -192) (C8 (wz 0) :: CB 80 jw :: fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_fuzz m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_fuzz, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, fz_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 192 _ [] [8; 80; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -192)) by lia. replace (32 * ((usp + -192) / 32)) with (usp + -192) by (Z.div_mod_to_equations; lia).
  do 7 xstep.
  clear G1 G3 G4.
  xsteps_to 0x412a0%Z.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma fz_wA16 : forall (usp lo D n : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 208 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jg jw : list byte),
      ms = entry_st (wz 0x84e80) (wz (usp + -208)) gp tp t0 t1 t2 (wz usp) (wz (usp + -208))
             (wz 128) a1' a2' a3 a4 a5 a6 a7 s2 (wz n) (wz D) s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 208, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -208)
      /\ rw_cells bsegs m1 (usp + -208) (CB 16 jg :: C8 (wz 0) :: CB 80 jw :: fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_fuzz m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_fuzz, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, fz_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 208, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 208%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 208 _ [] [16; 8; 80; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -192)) by lia. replace (32 * ((usp + -192) / 32)) with (usp + -208) by (Z.div_mod_to_equations; lia).
  do 7 xstep.
  clear G1 G3 G4.
  xsteps_to 0x412a0%Z.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Definition fz_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma fz_wB : forall (usp spa Fr D n : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s9 s10 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61c000 <= Fr -> Fr mod 64 = 0 -> (Fr + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 128 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 128 <= spa -> 0 <= n < 2^26 ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 16 js] -> rw_cells bsegs m (spa + 80) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = MS (mkR (wz 0x84e80) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX))
                   (wz 0x84e0c) (wz (-14)) (wz (-8)) (wz (-15)) a6 a7
                   (wz Fr) (wz n) (wz D) s5 s6 s7 s8 (wz (shad Fr)) (wz Fr) (wz SHB) t3 t4 t5 t6)
              F (wz 0x84f40) fc None m' (seg_rom bsegs)
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 16); (spa + 80, spa + 88)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 (wz 0x41b58ab3); C8 (wz 0x113b4); C8 (wz 0x84e0c)] /\ rw_cells bsegs m' (shad Fr) fz_sh0
      /\ rw_cells bsegs m' (spa + 80) [C8 (wz Fr)])
    (MS (mkR (wz 0x84e80) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 (wz n) (wz D) s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) F (ret_pc (wz 0x84e80)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS N0 HDR SHF SLOT MI.
  unfold fz_sh0 in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 16); (spa + 80, spa + 88)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84e80)) with (wz 0x84e80) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 128 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 16 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 16 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6263560 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  lstep. lstep. lstep. lstep. if_true.
  lstep.
  lstep. lstep. lstep.
  lstep. rewrite E3.
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  ls. ls. ls. ls.
  lstep.
  ls. ls. ls. ls.
  lstep. lstep.
  ls. ls. ls. ls.
  lstep.
  ls. ls. ls. ls.
  unfold ZC_MAX. apply evt_done. eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450896) with (Fr / 8 + 2147450880 + 16) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.

Lemma byte_range_check : forall (f : Z -> bool) (n : nat),
  List.forallb f (List.map Z.of_nat (List.seq 0 n)) = true -> forall c, 0 <= c < Z.of_nat n -> f c = true.
Proof.
  intros f n H c Hc. rewrite List.forallb_forall in H. apply H. apply List.in_map_iff. exists (Z.to_nat c). split; [lia|].
  apply List.in_seq. lia.
Qed.

Lemma mulhu_div5 : forall c, 0 <= c < 256 -> (c * 3689348814741910324) ≫ 64 = c / 5.
Proof.
  intros c Hc.
  pose proof (byte_range_check (fun c => Z.eqb ((c * 3689348814741910324) ≫ 64) (c / 5)) 256 ltac:(vm_compute; reflexivity) c Hc) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Section Mid.
Variables (usp spa Fr : Z) (gp tp : word).
Hypothesis F0 : 0x61c000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 128 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 128 <= spa.
Hypothesis SPU : spa + 208 <= usp + 16.

Notation FZST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           s2v s3v s4v s5v s6v s7v s8v (wz (shad Fr)) (wz Fr) s11v t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

Lemma fz_wE2 : forall (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -104) (fz_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m ms)
    (FZST (wz 0x85270) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros FR MI. unfold fz_saved in FR.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_st. do 16 eexists.
  replace (usp + -192 + 192) with usp by lia. reflexivity.
Qed.

Lemma size_test_gen10 : forall k n, 0 <= n < 2^30 -> - 2^30 < k < -16 ->
  ((n + k) mod 18446744073709551616 < 18446744073709551616 + k + 10 <-> n < 10 \/ - k - 1 < n).
Proof.
  intros k n Hn Hk. destruct (Z.le_gt_cases (- k) n) as [G|G].
  - rewrite Z.mod_small by lia. lia.
  - replace ((n + k) mod 18446744073709551616) with (n + k + 2^64) by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
Qed.

Lemma fz_wBr : forall (n : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= n < 2^26 ->
  evt bsegs (fun ms =>
      ((n < ZC_MIN \/ ZC_MAX < n) /\ ms = FZST (wz 0x851d0) (wz 0x84e80) t0 t1 t2 (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m)
   \/ ((ZC_MIN <= n <= ZC_MAX) /\ ms = FZST (wz 0x84f44) (wz 0x84e80) t0 t1 t2 (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m))
    (FZST (wz 0x84f40) (wz 0x84e80) t0 t1 t2 (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros Hn. unfold ZC_MAX, ZC_MIN.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep.
  if_cases K; zify_cond K;
    (lazymatch type of K with context [Z.modulo (n + ?k) ?M] =>
       pose proof (size_test_gen10 k n ltac:(lia) ltac:(lia)) as TEST end).
  - apply evt_done. left. split; [apply TEST; exact K| reflexivity].
  - apply evt_done. right. split; [| reflexivity].
    assert (X : ~ (n < 10 \/ - (- (ZC_MAX + 1)) - 1 < n)) by (unfold ZC_MAX; intros C; apply TEST in C; lia). unfold ZC_MAX in X. lia.
Qed.

Lemma fz_wC1 : forall (D : Z) (b : byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D < 2^47 -> ro_cells bsegs m (shad D) [C1 b] -> sh_ok b D -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = FZST (wz 0x84f58) (wz 0x84e80) t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x84f44) (wz 0x84e80) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD SHC SHOK MI. unfold shad, SHB in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (E3 : D ≫ 3 = D / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).

  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false. apply evt_done. do 2 eexists. reflexivity.
  - ifT. zstep. zstep.
    assert (EL : Z.land D 7 = D mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound D 8 ltac:(lia)) as RB8. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fz_wC2 : forall (D c0 : Z) (b : byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 1 < 2^47 -> 0 <= c0 < 256 -> bytes_at bsegs m D [Z_to_bv 8 c0] ->
  ro_cells bsegs m (shad (D + 1)) [C1 b] -> sh_ok b (D + 1) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists a1' a2' : word,
      ms = FZST (wz 0x84f78) (wz 0x84e80) t0 t1 t2 (wz (D + 1)) a1' a2' a3 (wz c0) a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x84f58) (wz 0x84e80) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD HD1 HC BY SHC SHOK MI. unfold shad, SHB in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (E3 : (D + 1) ≫ 3 = (D + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  pose proof (u8ro_read bsegs m _ _ 0 (Z_to_bv 8 c0) (wa (D + 0)) BY eq_refl ltac:(lia) eq_refl) as R0.
  assert (ZX : bv_unsigned (Z_to_bv 8 c0) = c0) by (rewrite Z_to_bv_unsigned, bv_wrap8_mod; apply Z.mod_small; lia).

  zstep. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; try rewrite Z_to_bv_unsigned in K; cbn in K; lia|].
  zstep. zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia.
  zstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]). zstep. try (unfold zxb; rewrite ZX); try rewrite ZX.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false. apply evt_done. do 2 eexists. reflexivity.
  - ifT. zstep. zstep.
    assert (EL : Z.land (D + 1) 7 = (D + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound (D + 1) 8 ltac:(lia)) as RB8. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fz_wC3a : forall (D c0 c1 : Z) (t0 t1 t2 a1 a2 a3 a5 a6 a7 s2v s3v s5v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 2 < 2^47 -> 0 <= c1 < 256 -> bytes_at bsegs m (D + 1) [Z_to_bv 8 c1] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (a1' a2' a3' : word),
      ms = FZST (wz 0x84fa0) (wz 0x84e80) t0 t1 t2 (wz (D + 1)) a1' a2' a3' (wz c0) a5 a6 a7 s2v s3v (wz D) s5v s6v s7v (wz (if c1 mod 5 =? 4 then 8 else c1 mod 5))
             (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x84f78) (wz 0x84e80) t0 t1 t2 (wz (D + 1)) a1 a2 a3 (wz c0) a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD HD2 HC1 BY MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (EUD1 : bv_unsigned (wz (D + 1)) = D + 1) by (apply unsigned_lit; lia).
  assert (ZX : bv_unsigned (Z_to_bv 8 c1) = c1) by (rewrite Z_to_bv_unsigned, bv_wrap8_mod; apply Z.mod_small; lia).
  pose proof (u8ro_read bsegs m _ _ 0 (Z_to_bv 8 c1) (wa (D + 1 + 0)) BY eq_refl ltac:(lia) eq_refl) as R1.
  pose proof (Z.mod_pos_bound c1 5 ltac:(lia)) as M5. pose proof (Z.div_pos c1 5 ltac:(lia) ltac:(lia)) as D5.
  assert (D5b : c1 / 5 < 52) by (apply Z.div_lt_upper_bound; lia).
  assert (EM : c1 + - (c1 / 5) + - ((c1 / 5) ≪ 2 mod 18446744073709551616) = c1 mod 5).
  { rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. pose proof (Z.div_mod c1 5 ltac:(lia)). lia. }
  zstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]).
  lstep. lstep.
  zstep. try (unfold zxb; rewrite ZX); try rewrite ZX. rewrite (mulhu_div5 c1) by lia.
  zstep. zstep. zstep. rewrite EM.
  zstep. zstep.
  if_cases K; zify_cond K.
  -
    apply evt_done. do 3 eexists.
    replace (c1 mod 5 =? 4) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. rewrite ?unsigned_lit in K by lia. lia.
  - zstep. apply evt_done. do 3 eexists.
    replace (c1 mod 5 =? 4) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. rewrite ?unsigned_lit in K by lia. lia.
Qed.

Lemma fz_wC3b : forall (D c0 : Z) (b : byte) (t0 t1 t2 a1 a2 a3 a5 a6 a7 s2v s3v s5v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 2 < 2^47 -> 0 <= c0 < 256 ->
  ro_cells bsegs m (shad (D + 2)) [C1 b] -> sh_ok b (D + 2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (a1' a2' : word),
      ms = FZST (wz 0x84fbc) (wz 0x84e80) t0 t1 t2 (wz (D + 2)) a1' a2' a3 (wz c0) a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x84fa0) (wz 0x84e80) t0 t1 t2 (wz (D + 1)) a1 a2 a3 (wz c0) a5 a6 a7 s2v s3v (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD HD2 HC0 SHC SHOK MI. unfold shad, SHB in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (EUD1 : bv_unsigned (wz (D + 1)) = D + 1) by (apply unsigned_lit; lia).
  assert (E3 : (D + 2) ≫ 3 = (D + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  zhide.

  zstep. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; try rewrite Z_to_bv_unsigned in K; cbn in K; lia|].
  zstep. zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false. apply evt_done. do 2 eexists. reflexivity.
  - ifT. zstep. zstep.
    assert (EL : Z.land (D + 2) 7 = (D + 2) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound (D + 2) 8 ltac:(lia)) as RB8. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fz_wC4 : forall (D n c0 c2 : Z) (v48 v56 : word) (t0 t1 t2 a1 a2 a3 a5 a6 a7 s2v s5v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 3 < 2^47 -> 0 <= n < 2^26 -> 0 <= c0 < 256 -> 0 <= c2 < 256 -> bytes_at bsegs m (D + 2) [Z_to_bv 8 c2] ->
  rw_cells bsegs m (spa + 48) [C8 v48; C8 v56] -> (D + 3 <= spa \/ spa + 208 <= D) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_compressBound) (wz 0x84fe0) t0 t1 t2 (wz (n + -3)) (wz (-1)) a2 a3 (wz c0) a5 a6 a7 s2v (wz n) (wz D) s5v (wz (D + 3)) (wz (n + -3)) s8v (wz SHB)
             t3 t4 t5 t6 F fc m'
      /\ munch [(spa + 48, spa + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' (spa + 48) [C8 (wz c2); C8 (wz c0)])
    (FZST (wz 0x84fbc) (wz 0x84e80) t0 t1 t2 (wz (D + 2)) a1 a2 a3 (wz c0) a5 a6 a7 s2v (wz n) (wz D) s5v s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD HD3 HN HC0 HC2 BY SLOT SEP MI. unfold e_compressBound.
  pose proof (munch_refl [(spa + 48, spa + 64)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (EUD2 : bv_unsigned (wz (D + 2)) = D + 2) by (apply unsigned_lit; lia).
  assert (ZX : bv_unsigned (Z_to_bv 8 c2) = c2) by (rewrite Z_to_bv_unsigned, bv_wrap8_mod; apply Z.mod_small; lia).
  zhide.

  zstep. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; try rewrite Z_to_bv_unsigned in K; cbn in K; lia|].
  lstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    pose proof (u8ro_read bsegs mx _ _ 0 (Z_to_bv 8 c2) (wa (D + 2 + 0)) BY eq_refl ltac:(lia) eq_refl) as R2 end.
  zstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]).
  lstep. try (unfold zxb in *; rewrite ?ZX in *).
  zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

End Mid.
