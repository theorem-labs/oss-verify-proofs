(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 472 of its 516 lines of code are new or changed and 11383 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface I_lift X_atexit Zlib_iface Zh_kit Zc_iface Zc_h_fwalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition ZHC_DATA_HI : Z := ZHC_DATA_A + 1700.
Definition ZHC_DATALEN_HI : Z := ZHC_DATALEN_A + 1676.

Definition fz_sh1 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].
Definition fz_sh2 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma level_sel : forall c, 0 <= c < 256 ->
  Z.land (bv_swrap 32 (c - ((c * 205) ≫ 11 * 10) mod 18446744073709551616) mod 18446744073709551616) 255 = c mod 10.
Proof.
  intros c Hc.
  pose proof (byte_range_check (fun c => Z.eqb (Z.land (bv_swrap 32 (c - ((c * 205) ≫ 11 * 10) mod 18446744073709551616) mod 18446744073709551616) 255) (c mod 10))
                256 ltac:(vm_compute; reflexivity) c Hc) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Definition hword_m (cm c2 : Z) : Z :=
  Z.lor (Z.lor (Z.land c2 32 ≪ 12 mod 18446744073709551616) 2048) (cm ≪ 6 mod 18446744073709551616).
Definition hq0_m (cm c2 : Z) : Z := ((((((hword_m cm c2) ≪ 32) mod 18446744073709551616) * 595056264183021568) ≫ 64) mod 18446744073709551616) ≫ 32.
Definition hq_m (cm c2 : Z) : Z :=
  (((bv_swrap 32 ((bv_wrap 32 ((bv_swrap 32 ((hword_m cm c2) - (hq0_m cm c2))) mod 18446744073709551616)) ≫ 1)) + (hq0_m cm c2)) mod 18446744073709551616) ≫ 4.
Definition hb1_m (cm c2 : Z) : Z :=
  Z.lxor (Z.lor ((bv_swrap 32 ((((hword_m cm c2) + (hq_m cm c2)) mod 18446744073709551616) - (((hq_m cm c2) ≪ 5) mod 18446744073709551616))) mod 18446744073709551616)
                ((cm ≪ 6) mod 18446744073709551616)) 31.
Definition hb0_m (cm c2 : Z) : Z := bv_swrap 32 ((bv_wrap 32 (hword_m cm c2)) ≫ 8).

Lemma land32_cases : forall c, 0 <= c < 256 -> Z.land c 32 = 0 \/ Z.land c 32 = 32.
Proof.
  intros c Hc.
  pose proof (byte_range_check (fun c => Z.eqb (Z.land c 32) 0 || Z.eqb (Z.land c 32) 32) 256 ltac:(vm_compute; reflexivity) c Hc) as E.
  apply orb_prop in E. destruct E as [E|E]; apply Z.eqb_eq in E; [left| right]; exact E.
Qed.

Lemma hdr_bytes_ok : forall c1 c2, 0 <= c1 < 256 -> 0 <= c2 < 256 ->
  [Z_to_bv 8 (hb0_m (if c1 mod 5 =? 4 then 8 else c1 mod 5) c2); Z_to_bv 8 (hb1_m (if c1 mod 5 =? 4 then 8 else c1 mod 5) c2)]
  = to_bytes (zhdr_bytes (if c1 mod 5 =? 4 then 8 else c1 mod 5) (Z.land c2 32)).
Proof.
  intros c1 c2 H1 H2.
  pose proof (land32_cases c2 H2) as FL.
  assert (CM : c1 mod 5 = 0 \/ c1 mod 5 = 1 \/ c1 mod 5 = 2 \/ c1 mod 5 = 3 \/ c1 mod 5 = 4) by (pose proof (Z.mod_pos_bound c1 5 ltac:(lia)); lia).
  unfold to_bytes, zhdr_bytes, hb0_m, hb1_m, hq_m, hq0_m, hword_m. cbn [map].
  destruct FL as [FL|FL]; rewrite FL; destruct CM as [CM|[CM|[CM|[CM|CM]]]]; rewrite CM; cbn [Z.eqb Pos.eqb];
    (apply (f_equal2 cons); [apply Z_to_bv8_mod; vm_compute; reflexivity|];
     apply (f_equal2 cons); [apply Z_to_bv8_mod; vm_compute; reflexivity| reflexivity]).
Qed.

Section Mid2.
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

Lemma fz_wD : forall (D n cl : Z) (v1 v2 : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= cl < 2^32 -> 0 < D -> D + 3 < 2^47 -> 0 <= n < 2^26 ->
  rw_cells bsegs m ZHC_DATA_A [C8 v1] -> rw_cells bsegs m ZHC_DATALEN_A [C8 v2] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_calloc_zc) (wz 0x85000) t0 t1 t2 (wz 1) (wz cl) a2 a3 a4 a5 a6 a7 (wz Fr) (wz n) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3)) s8v (wz SHB)
             t3 t4 t5 t6 F fc m'
      /\ munch [(ZHC_DATA_A, ZHC_DATA_A + 8); (ZHC_DATALEN_A, ZHC_DATALEN_A + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ zhc_statics m' (D + 3) (n + -3))
    (FZST (ret_pc (wz 0x84fe0)) (wz 0x84fe0) t0 t1 t2 (wz cl) a1 a2 a3 a4 a5 a6 a7 (wz Fr) (wz n) (wz D) s5v (wz (D + 3)) (wz (n + -3)) s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros CL HD HD3 HN DA DL MI. unfold e_calloc_zc, ZHC_DATA_HI, ZHC_DATALEN_HI, zhc_statics, ZHC_DATA_A, ZHC_DATALEN_A in *.
  pose proof (munch_refl [(0x5f9940, 0x5f9940 + 8); (0x5f9960, 0x5f9960 + 8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x84fe0)) with (wz 0x84fe0) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  lstep. xstep. lstep. xstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

Lemma fz_wE : forall (n p1 cl : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s3v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p1 < 2^64 -> 0 <= n < 2^26 -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ms = FZST (wz e_calloc_zc) (wz 0x85014) t0 t1 t2 (wz 1) (wz (n + -3)) a2 a3 a4 a5 a6 a7 s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3)) s8v (wz SHB)
             t3 t4 t5 t6 F fc m)
    (FZST (ret_pc (wz 0x85000)) (wz 0x85000) t0 t1 t2 (wz p1) a1 a2 a3 a4 a5 a6 a7 s2v s3v (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3)) s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP HN MI. unfold e_calloc_zc in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85000)) with (wz 0x85000) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  zstep. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  lstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma fz_wF : forall (D n cl cm p1 p2 c0 : Z) (j24 j32 j40 j64 j96 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p1 < 2^64 -> 0 < p2 < 2^64 -> 0 <= c0 < 256 -> 0 <= cl < 2^32 -> 0 < D -> D + 3 < 2^47 -> 0 <= n < 2^26 ->
  rw_cells bsegs m (spa + 24) [CB 8 j24] -> rw_cells bsegs m (spa + 40) [CB 8 j40] -> ro_cells bsegs m (spa + 56) [C8 (wz c0)] ->
  rw_cells bsegs m (shad Fr) fz_sh0 -> rw_cells bsegs m (Fr + 64) [CB 8 j64] -> rw_cells bsegs m (spa + 32) [CB 8 j32] -> rw_cells bsegs m (Fr + 96) [CB 8 j96] ->
  zhc_statics m (D + 3) (n + -3) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_compress2) (wz 0x85070) t0 t1 t2 (wz p1) (wz (Fr + 64)) (wz (D + 3)) (wz (n + -3)) (wz (c0 mod 10)) a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m'
      /\ munch [(spa + 24, spa + 32); (spa + 40, spa + 48); (shad Fr, shad Fr + 16); (Fr + 64, Fr + 72); (spa + 32, spa + 40); (Fr + 96, Fr + 104)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (spa + 24) [C8 (wz cm)] /\ rw_cells bsegs m' (spa + 40) [C8 (wz p2)] /\ rw_cells bsegs m' (shad Fr) fz_sh1
      /\ rw_cells bsegs m' (Fr + 64) [C8 (wz cl)] /\ rw_cells bsegs m' (spa + 32) [C8 (wz (Fr + 96))] /\ rw_cells bsegs m' (Fr + 96) [C8 (wz (n + -3))]
      /\ zhc_statics m' (D + 3) (n + -3))
    (FZST (ret_pc (wz 0x85014)) (wz 0x85014) t0 t1 t2 (wz p2) a1 a2 a3 a4 a5 a6 a7 s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3)) (wz cm) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP1 HP2 HC0 HCL HD HD3 HN SL24 SL40 SL56 SHF F64C SL32 F96C (DA & DL) MI.
  unfold e_compress2, ZHC_DATA_HI, ZHC_DATALEN_HI, zhc_statics, ZHC_DATA_A, ZHC_DATALEN_A, fz_sh0, fz_sh1 in *. unfold shad, SHB in *.
  pose proof (munch_refl [(spa + 24, spa + 32); (spa + 40, spa + 48); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 16); (Fr + 64, Fr + 72); (spa + 32, spa + 40); (Fr + 96, Fr + 104)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85014)) with (wz 0x85014) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (SEPH : Fr + 128 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 16 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 16 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6263560 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  zhide.
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  lstep. lstep. lstep. lstep. lstep. lstep.
  ls. ls.
  lstep. zstep.
  lstep. lstep. lstep.
  xstep. zstep. xstep. zstep. zstep. zstep. rewrite (level_sel c0) by lia.
  lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450896) with (Fr / 8 + 2147450880 + 16) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|].
  Ltac shw := tryif assumption then idtac else (lazymatch goal with |- ?G => fail 100 G end).
  split; [shw|]. split; [shw|]. split; [shw|]. split; [shw|]. split; [shw|]. split; [shw|]. split; shw.
Qed.

Lemma fz_wint_m4 : forall rc, - 2^31 <= rc < 2^31 ->
  (bv_unsigned (wint rc) = bv_unsigned (wz (-4)) <-> rc = -4).
Proof.
  intros rc R. unfold wint.
  assert (M : rc mod 2^64 = if rc <? 0 then rc + 2^64 else rc).
  { destruct (Z.ltb_spec rc 0).
    - symmetry. apply (Z.mod_unique_pos _ _ (-1)); lia.
    - apply Z.mod_small. lia. }
  rewrite (unsigned_lit (rc mod 2^64)) by (pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)); lia).
  change (bv_unsigned (wz (-4))) with 18446744073709551612.
  rewrite M. destruct (Z.ltb_spec rc 0); split; intros HH; lia.
Qed.

Local Ltac fz_m4_yes WM4 K :=
  apply WM4; first [ exact K | exact (eq_sym K) | (rewrite K; vm_compute; reflexivity) | (rewrite <- K; vm_compute; reflexivity) ].
Local Ltac fz_m4_no WM4 K :=
  let CE := fresh "CE" in intros CE; pose proof (proj2 WM4 CE) as CW; apply K;
  first [ exact CW | exact (eq_sym CW) | (rewrite CW; vm_compute; reflexivity) | (rewrite <- CW; vm_compute; reflexivity) ].

Lemma fz_wG : forall (n cl p1 p2 rc tout : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> 0 <= tout < 2^64 ->
  ro_cells bsegs m (Fr + 64) [C8 (wz tout)] -> ro_cells bsegs m (spa + 32) [C8 (wz (Fr + 96)); C8 (wz p2)] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (rc = -4 /\ ms = FZST (wz 0x850b0) (wz 0x85070) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (rc <> -4 /\ ms = FZST (wz e_uncompress) (wz 0x8508c) t0 t1 t2 (wz p2) (wz (Fr + 96)) (wz p1) (wz tout) a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m))
    (FZST (ret_pc (wz 0x85070)) (wz 0x85070) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) s7v (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros RCR HT F64C SL32 MI. unfold e_uncompress in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85070)) with (wz 0x85070) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 64)) = Fr + 64) by (apply unsigned_lit; lia).
  pose proof (fz_wint_m4 rc RCR) as WM4.
  zhide.
  zstep. zstep. if_cases K; zify_cond K.
  - assert (RC : rc = -4) by fz_m4_yes WM4 K.
    apply evt_done. left. split; [exact RC | reflexivity].
  - assert (RN : rc <> -4) by fz_m4_no WM4 K.
    lstep. lstep. lstep. lstep. lstep.
    apply evt_done. right. split; [exact RN | reflexivity].
Qed.

Lemma fz_wH : forall (D n cl p1 urc ulen : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= urc < 2^31 -> 0 <= ulen < 2^64 -> 3 <= n < 2^26 ->
  zhc_statics m (D + 3) (n + -3) -> ro_cells bsegs m (spa + 32) [C8 (wz (Fr + 96))] -> ro_cells bsegs m (Fr + 96) [C8 (wz ulen)] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (urc = -4 /\ ms = FZST (wz 0x850b0) (wz 0x8508c) t0 t1 t2 (wint urc) a1 a2 a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (urc <> -4 /\ n + -3 <> ulen /\ ms = FZST (wz 0x852fc) (wz 0x8508c) t0 t1 t2 (wz ulen) a1 (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (urc <> -4 /\ n + -3 = ulen /\ ms = FZST (wz 0x850a0) (wz 0x8508c) t0 t1 t2 (wz ulen) a1 (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m))
    (FZST (ret_pc (wz 0x8508c)) (wz 0x8508c) t0 t1 t2 (wint urc) a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros RCR HU HN (DA & DL) SL32 F96C MI. unfold ZHC_DATA_HI, ZHC_DATALEN_HI, ZHC_DATA_A, ZHC_DATALEN_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x8508c)) with (wz 0x8508c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 96)) = Fr + 96) by (apply unsigned_lit; lia).
  pose proof (fz_wint_m4 urc RCR) as WM4.
  zhide.
  zstep. if_cases K; zify_cond K.
  - assert (RC : urc = -4) by fz_m4_yes WM4 K.
    apply evt_done. left. split; [exact RC | reflexivity].
  - assert (RN : urc <> -4) by fz_m4_no WM4 K.
    xstep. lstep. zstep. zstep.
    if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + apply evt_done. right. left. split; [exact RN|]. split; [lia | reflexivity].
    + apply evt_done. right. right. split; [exact RN|]. split; [lia | reflexivity].
Qed.

(* Word-level forms of fz_wG / fz_wH: they take no int range on rc / urc and split on the binary's own word test
   (a0 against s7 = wz (-4)): bv_unsigned (wint rc) = bv_unsigned (wz (-4)) or its negation. fz_wG / fz_wH above
   are unchanged. *)
Local Ltac fz_rc_wm K :=
  lazymatch type of K with
  | bv_unsigned (wint ?rc) = ?r => first [ exact K | (rewrite K; vm_compute; reflexivity) ]
  | ?r = bv_unsigned (wint ?rc) => first [ exact (eq_sym K) | (rewrite <- K; vm_compute; reflexivity) ]
  end.
Local Ltac fz_rc_wn K :=
  let CE := fresh "CE" in intros CE;
  first [ (rewrite CE in K; vm_compute in K; first [ exact (K eq_refl) | discriminate K | (apply K; reflexivity) ])
        | (apply K; rewrite CE; vm_compute; reflexivity) ].

Lemma fz_wGw : forall (n cl p1 p2 rc tout : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= tout < 2^64 ->
  ro_cells bsegs m (Fr + 64) [C8 (wz tout)] -> ro_cells bsegs m (spa + 32) [C8 (wz (Fr + 96)); C8 (wz p2)] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (bv_unsigned (wint rc) = bv_unsigned (wz (-4)) /\ ms = FZST (wz 0x850b0) (wz 0x85070) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (bv_unsigned (wint rc) <> bv_unsigned (wz (-4)) /\ ms = FZST (wz e_uncompress) (wz 0x8508c) t0 t1 t2 (wz p2) (wz (Fr + 96)) (wz p1) (wz tout) a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m))
    (FZST (ret_pc (wz 0x85070)) (wz 0x85070) t0 t1 t2 (wint rc) a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) s7v (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HT F64C SL32 MI. unfold e_uncompress in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85070)) with (wz 0x85070) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 64)) = Fr + 64) by (apply unsigned_lit; lia).
  zhide.
  zstep. zstep. if_cases K; zify_cond K.
  - apply evt_done. left. split; [fz_rc_wm K | reflexivity].
  - assert (RN : bv_unsigned (wint rc) <> bv_unsigned (wz (-4))) by fz_rc_wn K.
    lstep. lstep. lstep. lstep. lstep.
    apply evt_done. right. split; [exact RN | reflexivity].
Qed.

Lemma fz_wHw : forall (D n cl p1 urc ulen : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= ulen < 2^64 -> 3 <= n < 2^26 ->
  zhc_statics m (D + 3) (n + -3) -> ro_cells bsegs m (spa + 32) [C8 (wz (Fr + 96))] -> ro_cells bsegs m (Fr + 96) [C8 (wz ulen)] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (bv_unsigned (wint urc) = bv_unsigned (wz (-4)) /\ ms = FZST (wz 0x850b0) (wz 0x8508c) t0 t1 t2 (wint urc) a1 a2 a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (bv_unsigned (wint urc) <> bv_unsigned (wz (-4)) /\ n + -3 <> ulen /\ ms = FZST (wz 0x852fc) (wz 0x8508c) t0 t1 t2 (wz ulen) a1 (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
   \/ (bv_unsigned (wint urc) <> bv_unsigned (wz (-4)) /\ n + -3 = ulen /\ ms = FZST (wz 0x850a0) (wz 0x8508c) t0 t1 t2 (wz ulen) a1 (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m))
    (FZST (ret_pc (wz 0x8508c)) (wz 0x8508c) t0 t1 t2 (wint urc) a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HU HN (DA & DL) SL32 F96C MI. unfold ZHC_DATA_HI, ZHC_DATALEN_HI, ZHC_DATA_A, ZHC_DATALEN_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x8508c)) with (wz 0x8508c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 96)) = Fr + 96) by (apply unsigned_lit; lia).
  zhide.
  zstep. if_cases K; zify_cond K.
  - apply evt_done. left. split; [fz_rc_wm K | reflexivity].
  - assert (RN : bv_unsigned (wint urc) <> bv_unsigned (wz (-4))) by fz_rc_wn K.
    xstep. lstep. zstep. zstep.
    if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + apply evt_done. right. left. split; [exact RN|]. split; [lia | reflexivity].
    + apply evt_done. right. right. split; [exact RN|]. split; [lia | reflexivity].
Qed.

Lemma fz_wI : forall (D n cl p1 p2 : Z) (t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 3 < 2^47 ->
  zhc_statics m (D + 3) (n + -3) -> ro_cells bsegs m (spa + 40) [C8 (wz p2)] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ms = FZST (wz e_bcmp_zc) (wz 0x850ac) t0 t1 t2 (wz (D + 3)) (wz p2) (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x850a0) (wz 0x8508c) t0 t1 t2 a0 a1 (wz (n + -3)) a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HD HD3 (DA & DL) SL40 MI. unfold e_bcmp_zc, ZHC_DATA_HI, ZHC_DATALEN_HI, ZHC_DATA_A, ZHC_DATALEN_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zhide.
  xstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma fz_wJ : forall (v : word) (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms =>
      (bv_unsigned v <> 0 /\ ms = FZST (wz 0x8530c) x1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m)
   \/ (bv_unsigned v = 0 /\ ms = FZST (wz 0x850b0) x1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m))
    (FZST (ret_pc (wz 0x850ac)) x1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x850ac)) with (wz 0x850ac) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep.
  if_cases K; zify_cond K.
  - apply evt_done. left. split; [lia| reflexivity].
  - apply evt_done. right. split; [lia| reflexivity].
Qed.

Lemma fz_wL : forall (D n cl p1 : Z) (j32 : list byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= n < 2^26 ->
  rw_cells bsegs m (shad Fr) fz_sh1 -> rw_cells bsegs m (Fr + 32) [CB 8 j32] -> zhc_statics m (D + 3) (n + -3) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_malloc_zc) (wz 0x850d8) t0 t1 t2 (wz (n + -3 + 2)) a1 a2 a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3 + 2)) (wz (Fr + 32)) (wz SHB) t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 16); (Fr + 32, Fr + 40)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (shad Fr) fz_sh2 /\ rw_cells bsegs m' (Fr + 32) [C8 (wz cl)] /\ zhc_statics m' (D + 3) (n + -3))
    (FZST (wz 0x850b0) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HN SHF F32C (DA & DL) MI.
  unfold e_malloc_zc, fz_sh1, fz_sh2, ZHC_DATA_HI, ZHC_DATALEN_HI, zhc_statics, ZHC_DATA_A, ZHC_DATALEN_A in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 16); (Fr + 32, Fr + 40)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (SEPH : Fr + 128 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 16 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 16 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6263560 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  zhide.
  lstep. lstep.
  ls. ls. ls.
  lstep. xstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450896) with (Fr / 8 + 2147450880 + 16) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|].
  Ltac shw2 := tryif assumption then idtac else (lazymatch goal with |- ?G => fail 100 G end).
  split; [shw2|]. split; [shw2|]. split; shw2.
Qed.

Lemma fz_wM : forall (D n cl p1 p3 : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p3 -> p3 + 2 < 2^47 -> 0 < D -> D + 3 < 2^47 ->
  zhc_statics m (D + 3) (n + -3) -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ms = FZST (wz e_asan_memcpy_zc) (wz 0x850f8) t0 t1 t2 (wz (p3 + 2)) (wz (D + 3)) (wz (n + -3)) a3 a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz p3) (wz ZHC_DATALEN_HI) (wz (n + -3 + 2)) (wz (Fr + 32)) (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (ret_pc (wz 0x850d8)) (wz 0x850d8) t0 t1 t2 (wz p3) a1 a2 a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz cl) (wz ZHC_DATALEN_HI) (wz (n + -3 + 2)) (wz (Fr + 32)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP3 HP3b HD HD3 (DA & DL) MI. unfold e_asan_memcpy_zc, ZHC_DATA_HI, ZHC_DATALEN_HI, ZHC_DATA_A, ZHC_DATALEN_A in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x850d8)) with (wz 0x850d8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  lstep. lstep.
  zstep. if_cases K2; zify_cond K2; [exfalso; rewrite ?unsigned_lit in K2 by lia; try rewrite Z_to_bv_unsigned in K2; cbn in K2; lia|].
  xstep. xstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma fz_wN : forall (p3 : Z) (b : byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p3 < 2^47 -> ro_cells bsegs m (shad p3) [C1 b] -> sh_ok b p3 -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = FZST (wz 0x85108) (wz 0x850f8) t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (ret_pc (wz 0x850f8)) (wz 0x850f8) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP SHC SHOK MI. unfold shad, SHB in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x850f8)) with (wz 0x850f8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUP : bv_unsigned (wz p3) = p3) by (apply unsigned_lit; lia).
  assert (E3 : p3 ≫ 3 = p3 / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false. apply evt_done. do 2 eexists. reflexivity.
  - ifT. zstep. zstep.
    assert (EL : Z.land p3 7 = p3 mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound p3 8 ltac:(lia)) as RB8. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fz_wO : forall (p3 c2 cm : Z) (j0 : byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p3 < 2^47 -> 0 <= c2 < 256 -> 0 <= cm <= 8 -> (p3 + 2 <= spa \/ spa + 208 <= p3) -> (p3 + 2 <= Fr \/ Fr + 128 <= p3) -> (p3 + 2 <= shad Fr \/ shad Fr + 16 <= p3) ->
  ro_cells bsegs m (spa + 24) [C8 (wz cm)] -> ro_cells bsegs m (spa + 48) [C8 (wz c2)] -> rw_cells bsegs m p3 [C1 j0] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz 0x85138) (wz 0x850f8) t0 t1 t2 (wz (hb0_m cm c2)) (wz (cm ≪ 6)) (wz (hword_m cm c2)) (wz (-1)) a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(p3, p3 + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' p3 [C1 (Z_to_bv 8 (hb0_m cm c2))])
    (FZST (wz 0x85108) (wz 0x850f8) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP HC2 HCM SEP1 SEP2 SEP3 SL24 SL48 CP0 MI. unfold shad, SHB in *.
  pose proof (munch_refl [(p3, p3 + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUP : bv_unsigned (wz p3) = p3) by (apply unsigned_lit; lia).
  zhide.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

Lemma fz_wP : forall (p3 : Z) (b : byte) (x1 t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p3 -> p3 + 1 < 2^47 -> ro_cells bsegs m (shad (p3 + 1)) [C1 b] -> sh_ok b (p3 + 1) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists a3' a4' : word,
      ms = FZST (wz 0x85150) x1 t0 t1 t2 (wz (p3 + 1)) a1 a2 a3' a4' a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)
    (FZST (wz 0x85138) x1 t0 t1 t2 a0 a1 a2 (wz (-1)) a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP HP1 SHC SHOK MI. unfold shad, SHB in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUP0 : bv_unsigned (wz p3) = p3) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz (p3 + 1)) = p3 + 1) by (apply unsigned_lit; lia).
  assert (E3 : (p3 + 1) ≫ 3 = (p3 + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; try rewrite Z_to_bv_unsigned in K; cbn in K; lia|].
  zstep. zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)].
  - rewrite H0. if_false. apply evt_done. do 2 eexists. reflexivity.
  - ifT. zstep. zstep.
    assert (EL : Z.land (p3 + 1) 7 = (p3 + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound (p3 + 1) 8 ltac:(lia)) as RB8. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fz_wQ : forall (n p1 p3 c2 cm : Z) (j1 : byte) (t0 t1 t2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < p3 -> p3 + 2 < 2^47 -> 0 <= c2 < 256 -> 0 <= cm <= 8 -> (p3 + 2 <= spa \/ spa + 208 <= p3) -> (p3 + 2 <= Fr \/ Fr + 128 <= p3) -> (p3 + 2 <= shad Fr \/ shad Fr + 16 <= p3) ->
  rw_cells bsegs m (p3 + 1) [C1 j1] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_uncompress) (wz 0x851a4) t0 t1 t2 (wz p1) (wz (Fr + 32)) (wz p3) (wz (n + -3 + 2)) a4 a5 a6 a7
             s2v (wz p1) (wz ZHC_DATA_HI) (wz p3) (wz ZHC_DATALEN_HI) (wz (n + -3 + 2)) (wz (Fr + 32)) (wz SHB) t3 t4 t5 t6 F fc m'
      /\ munch [(p3 + 1, p3 + 2)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' (p3 + 1) [C1 (Z_to_bv 8 (hb1_m cm c2))])
    (FZST (wz 0x85150) (wz 0x850f8) t0 t1 t2 (wz (p3 + 1)) (wz (cm ≪ 6)) (wz (hword_m cm c2)) a3 a4 a5 a6 a7
          s2v (wz p1) (wz ZHC_DATA_HI) (wz p3) (wz ZHC_DATALEN_HI) (wz (n + -3 + 2)) (wz (Fr + 32)) (wz SHB) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros HP HP2 HC2 HCM SEP1 SEP2 SEP3 CP1 MI. unfold e_uncompress, hb1_m, hq_m, hq0_m, hword_m in *. unfold shad, SHB in *.
  pose proof (munch_refl [(p3 + 1, p3 + 2)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUP : bv_unsigned (wz p3) = p3) by (apply unsigned_lit; lia).
  zhide.
  zstep. lstep. lstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep.
  ls.
  lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

Lemma fz_wS : forall (p3 : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms =>
      ms = FZST (wz e_free_zc) (wz 0x851ac) t0 t1 t2 (wz p3) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v s11v t3 t4 t5 t6 F fc m)
    (FZST (ret_pc (wz 0x851a4)) (wz 0x851a4) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v (wz p3) s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros. unfold e_free_zc.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x851a4)) with (wz 0x851a4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  lstep. lstep. apply evt_done. reflexivity.
Qed.

Lemma fz_wT : forall (p1 p2 : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (shad Fr) fz_sh2 -> ro_cells bsegs m (spa + 40) [C8 (wz p2)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz e_free_zc) (wz 0x851c8) t0 t1 t2 (wz p1) a1 a2 a3 a4 a5 a6 a7 s2v (wz p1) (wz p2) s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 16)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' (shad Fr) fz_sh0)
    (FZST (ret_pc (wz 0x851ac)) (wz 0x851ac) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz p1) s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros SHF SL40 MI. unfold e_free_zc, fz_sh2, fz_sh0 in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 16)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x851ac)) with (wz 0x851ac) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (SEPH : Fr + 128 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 16 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 16 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6263560 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  zhide.
  lstep. ls. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450896) with (Fr / 8 + 2147450880 + 16) by lia; exact MU|].
  split; [exact WM|]. split; assumption.
Qed.

Lemma fz_wU : forall (p2 : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms =>
      ms = FZST (wz e_free_zc) (wz 0x851d0) t0 t1 t2 (wz p2) a1 a2 a3 a4 a5 a6 a7 s2v s3v (wz p2) s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m)
    (FZST (ret_pc (wz 0x851c8)) (wz 0x851c8) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v (wz p2) s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros. unfold e_free_zc.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x851c8)) with (wz 0x851c8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  lstep. lstep. apply evt_done. reflexivity.
Qed.

Definition fz_shf5 : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11));
   C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].
Lemma fz_wE1a : forall (h0 : word)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (shad Fr) fz_sh0 -> rw_cells bsegs m Fr [C8 h0] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz 0x85224) x1 t0 t1 t2 (wz (-11)) a1 a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 16); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (shad Fr) fz_shf5 /\ rw_cells bsegs m' Fr [C8 (wz 0x45e0360e)])
    (FZST (wz 0x851d0) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros SHF HDR MI.
  unfold fz_sh0, fz_shf5, shad, SHB in *.
  assert (SEPH : Fr + 128 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 16 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6263560 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 16); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450896) with (Fr / 8 + 2147450880 + 16) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

Lemma fz_wE1b : forall (fl : Z) (x : byte)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 120) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = FZST (wz 0x85270) x1 t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (FZST (wz 0x85224) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS SPU.
  intros until m. intros FL0 FLP FLC MI.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

End Mid2.
