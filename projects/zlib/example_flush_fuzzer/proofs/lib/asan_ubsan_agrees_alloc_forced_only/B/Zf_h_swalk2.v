(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA StoreFast Mem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_h_skit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Mid.
Variables (usp spa Fr C U UL : Z) (gp tp s11 : word).
Hypothesis F0 : 0x61c000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis C0 : 0 <= C < 2^64.
Hypothesis U0 : 0 <= U < 2^64.
Hypothesis UL0 : 0 <= UL < 2^32.

(* test_sync's registers from memset's return on: s0 = usp, s1 = spa, s2 = Fr (the fake frame), s3 = comprLen (CL, then
   CL - 2), s4 = uncomprLen, s5 = uncompr, s6 = &stream = Fr + 32, s7 = compr, s8 = shad Fr, s9 = Fr, s10 = SHB *)
Notation TSY pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           (wz Fr) s3v (wz UL) (wz U) (wz (Fr + 32)) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

(* memset's return: next_in := compr; avail_in := 2; inflateInit_(&stream, "1.4", 112) *)
Lemma tsy_wC : forall (ni ai ti no ao to : Z) (p1 p2 : list byte) (rest : list cell)
    (s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (Fr + 32) (zs_pubF ni ai ti no ao to p1 p2 ++ rest) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TSY (wz F_INFLATEINIT_) (wz F_RA_II) t0 t1 t2 (wz (Fr + 32)) (wz F_ZVERSION) (wz F_ZS_SIZEOF) a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pubF C 2 ti no ao to p1 p2 ++ rest))
    (TSY (ret_pc (wz F_RA_MS)) (wz F_RA_MS) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros PUB MI. unfold zs_pubF in *. cbn [app] in *.
  unfold F_INFLATEINIT_, F_RA_II, F_ZVERSION, F_ZS_SIZEOF, F_RA_MS.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x8528c)) with (wz 0x8528c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  (* li a0,2; sd s7,32(s9); sw a0,40(s9) *)
  lstep. lstep. lstep.
  (* auipc a0; add a1 = "1.4"; li a2,112; mv a0,s6; jal inflateInit_ *)
  tsy_xsteps_to 0x9d644%Z.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.

(* inflateInit_ returned Z_OK: bnez a0 (not taken) *)
Lemma tsy_wD : forall (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TSY (wz F_PC_L) (wz F_RA_II) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_II)) (wz F_RA_II) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros. unfold F_PC_L, F_RA_II.
  replace (ret_pc (wz 0x852ac)) with (wz 0x852ac) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  lstep. if_false.
  apply evt_done. reflexivity.
Qed.

(* a failed call's rc test, then the print block: mv a3,a0; a0 = &stderr (GOT); its shadow byte (0); a0 = stderr;
   a1 = "%s error: %d\n"; a2 = the call's name; fprintf (returns to the cleanup 0x851e0) *)
Lemma tsy_wDr_err : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 -> tsy_errenv m -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TSY (wz F_FPRINTF) (wz F_PC_CL) t0 t1 t2 (wz F_STDERR_FILE) (wz F_FMT_ERR) (wz F_N_IINIT) (wz rc)
                               a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_II)) (wz F_RA_II) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RC R0 EE MI. destruct EE as (E1 & E2 & E3).
  unfold F_FPRINTF, F_PC_CL, F_STDERR_FILE, F_FMT_ERR, F_N_IINIT, F_RA_II, F_GOT_STDERR, F_STDERR_VAR, F_STDERR_SH in *.
  replace (ret_pc (wz 0x852ac)) with (wz 0x852ac) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (tsy_unsigned_wz rc) as WU. pose proof (tsy_int_nz rc RC R0) as NZ.
  unfold SHB in *.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; rewrite ?WU in KR; lia).
  tsy_xsteps_to 0x4624c%Z.
  apply evt_done. reflexivity.
Qed.

(* next_out := uncompr; avail_out := uncomprLen; inflate(&stream, Z_NO_FLUSH) *)
Lemma tsy_wL : forall (ni ai ti no ao to : Z) (p1 p2 : list byte) (x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (Fr + 32) (zs_pubF ni ai ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = TSY (wz F_INFLATE) (wz F_RA_I1) t0 t1 t2 (wz (Fr + 32)) (wz 0) a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pubF ni ai ti U UL to p1 p2))
    (TSY (wz F_PC_L) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros PUB MI. unfold zs_pubF in *.
  unfold F_INFLATE, F_RA_I1, F_PC_L.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz (Fr + 32)) = Fr + 32) by (apply unsigned_lit; lia).
  (* sd s5,24(s6); sw s4,32(s6) *)
  lstep. lstep.
  (* mv a0,s6; li a1,0; jal inflate *)
  tsy_xsteps_to 0x9d900%Z.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.

(* inflate(Z_NO_FLUSH) returned Z_OK: bnez a0 (not taken); s3 := comprLen - 2; avail_in := s3; inflateSync(&stream) *)
Lemma tsy_wLr_ok : forall (CL ni ai ti no ao to : Z) (p1 p2 : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (Fr + 32) (zs_pubF ni ai ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = TSY (wz F_INFLATESYNC) (wz F_RA_IS) t0 t1 t2 (wz (Fr + 32)) a1 a2 a3 a4 a5 a6 a7 (wz (CL + -2)) t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pubF ni (CL + -2) ti no ao to p1 p2))
    (TSY (ret_pc (wz F_RA_I1)) (wz F_RA_I1) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz CL) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros PUB MI. unfold zs_pubF in *.
  unfold F_INFLATESYNC, F_RA_IS, F_RA_I1.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x852c4)) with (wz 0x852c4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 32)) = Fr + 32) by (apply unsigned_lit; lia).
  (* bnez a0 *)
  lstep. if_false.
  (* add s3,s3,-2; sw s3,8(s6) *)
  lstep. lstep.
  (* mv a0,s6; jal inflateSync *)
  tsy_xsteps_to 0xa4830%Z.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.

Lemma tsy_wLr_err : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 -> tsy_errenv m -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TSY (wz F_FPRINTF) (wz F_PC_CL) t0 t1 t2 (wz F_STDERR_FILE) (wz F_FMT_ERR) (wz F_N_INFLATE) (wz rc)
                               a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_I1)) (wz F_RA_I1) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RC R0 EE MI. destruct EE as (E1 & E2 & E3).
  unfold F_FPRINTF, F_PC_CL, F_STDERR_FILE, F_FMT_ERR, F_N_INFLATE, F_RA_I1, F_GOT_STDERR, F_STDERR_VAR, F_STDERR_SH in *.
  replace (ret_pc (wz 0x852c4)) with (wz 0x852c4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (tsy_unsigned_wz rc) as WU. pose proof (tsy_int_nz rc RC R0) as NZ.
  unfold SHB in *.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; rewrite ?WU in KR; lia).
  tsy_xsteps_to 0x4624c%Z.
  apply evt_done. reflexivity.
Qed.

(* inflateSync returned Z_OK: bnez a0 (not taken); li a1,4; mv a0,s6; inflate(&stream, Z_FINISH) *)
Lemma tsy_wSr_ok : forall (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TSY (wz F_INFLATE) (wz F_RA_I2) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_IS)) (wz F_RA_IS) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros. unfold F_INFLATE, F_RA_I2, F_RA_IS.
  replace (ret_pc (wz 0x852d8)) with (wz 0x852d8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 32)) = Fr + 32) by (apply unsigned_lit; lia).
  lstep. if_false.
  tsy_xsteps_to 0x9d900%Z.
  apply evt_done. reflexivity.
Qed.

Lemma tsy_wSr_err : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 -> tsy_errenv m -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TSY (wz F_FPRINTF) (wz F_PC_CL) t0 t1 t2 (wz F_STDERR_FILE) (wz F_FMT_ERR) (wz F_N_ISYNC) (wz rc)
                               a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_IS)) (wz F_RA_IS) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RC R0 EE MI. destruct EE as (E1 & E2 & E3).
  unfold F_FPRINTF, F_PC_CL, F_STDERR_FILE, F_FMT_ERR, F_N_ISYNC, F_RA_IS, F_GOT_STDERR, F_STDERR_VAR, F_STDERR_SH in *.
  replace (ret_pc (wz 0x852d8)) with (wz 0x852d8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (tsy_unsigned_wz rc) as WU. pose proof (tsy_int_nz rc RC R0) as NZ.
  unfold SHB in *.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; rewrite ?WU in KR; lia).
  tsy_xsteps_to 0x4624c%Z.
  apply evt_done. reflexivity.
Qed.

(* inflate(Z_FINISH) returned Z_DATA_ERROR (-3) or Z_STREAM_END (1): to inflateEnd(&stream) *)
Lemma tsy_wFr_ok : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  rc = -3 \/ rc = 1 ->
  evt bsegs (fun ms => exists a1' : word,
      ms = TSY (wz F_INFLATEEND) (wz F_RA_IE) t0 t1 t2 (wz (Fr + 32)) a1' a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_I2)) (wz F_RA_I2) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RCs. unfold F_INFLATEEND, F_RA_IE, F_RA_I2.
  replace (ret_pc (wz 0x852e8)) with (wz 0x852e8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz (Fr + 32)) = Fr + 32) by (apply unsigned_lit; lia).
  destruct RCs as [-> | ->].
  - (* li a1,-3; beq a0,a1 (taken) *)
    lstep. lstep. if_true.
    tsy_xsteps_to 0xa4618%Z.
    apply evt_done. eexists. reflexivity.
  - (* li a1,-3; beq (not taken); li a1,1; bne a0,a1 (not taken) *)
    lstep. lstep. if_false. lstep. lstep. if_false.
    tsy_xsteps_to 0xa4618%Z.
    apply evt_done. eexists. reflexivity.
Qed.

(* any other rc: fwrite("inflate should report DATA_ERROR or Z_STREAM_END\n", 49, 1, stderr) *)
Lemma tsy_wFr_bad : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> -3 -> rc <> 1 -> tsy_errenv m -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TSY (wz F_FWRITE) (wz F_RA_FW) t0 t1 t2 (wz F_MSG_BAD) (wz 49) (wz 1) (wz F_STDERR_FILE)
                               a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_I2)) (wz F_RA_I2) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RC R3 R1 EE MI. destruct EE as (E1 & E2 & E3).
  unfold F_FWRITE, F_RA_FW, F_MSG_BAD, F_STDERR_FILE, F_RA_I2, F_GOT_STDERR, F_STDERR_VAR, F_STDERR_SH in *.
  replace (ret_pc (wz 0x852e8)) with (wz 0x852e8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (tsy_unsigned_wz rc) as WU.
  assert (N3 : rc mod 2^64 <> 18446744073709551613)
    by (clear - RC R3; intros E; apply R3; change (2^31) with 2147483648 in RC; change (2^64) with 18446744073709551616 in E;
        Z.div_mod_to_equations; lia).
  assert (N1 : rc mod 2^64 <> 1)
    by (clear - RC R1; intros E; apply R1; change (2^31) with 2147483648 in RC; change (2^64) with 18446744073709551616 in E;
        Z.div_mod_to_equations; lia).
  unfold SHB in *.
  (* li a1,-3; beq a0,a1 (not taken) *)
  lstep. lstep. if_cases K3; zify_cond K3; try (exfalso; clear - K3 N3 WU; rewrite ?WU in K3; lia).
  (* li a1,1; bne a0,a1 (taken) *)
  lstep. lstep. if_cases K1; zify_cond K1; try (exfalso; clear - K1 N1 WU; rewrite ?WU in K1; lia).
  tsy_xsteps_to 0x46234%Z.
  apply evt_done. reflexivity.
Qed.

(* inflateEnd returned Z_OK: beqz a0 (taken) to the cleanup *)
Lemma tsy_wEr_ok : forall (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TSY (wz F_PC_CL) (wz F_RA_IE) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_IE)) (wz F_RA_IE) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros. unfold F_PC_CL, F_RA_IE.
  replace (ret_pc (wz 0x85300)) with (wz 0x85300) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  lstep. if_true.
  apply evt_done. reflexivity.
Qed.

Lemma tsy_wEr_err : forall (rc : Z) (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2^31 <= rc < 2^31 -> rc <> 0 -> tsy_errenv m -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TSY (wz F_FPRINTF) (wz F_PC_CL) t0 t1 t2 (wz F_STDERR_FILE) (wz F_FMT_ERR) (wz F_N_IEND) (wz rc)
                               a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_IE)) (wz F_RA_IE) t0 t1 t2 (wz rc) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros until m. intros RC R0 EE MI. destruct EE as (E1 & E2 & E3).
  unfold F_FPRINTF, F_PC_CL, F_STDERR_FILE, F_FMT_ERR, F_N_IEND, F_RA_IE, F_GOT_STDERR, F_STDERR_VAR, F_STDERR_SH in *.
  replace (ret_pc (wz 0x85300)) with (wz 0x85300) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (tsy_unsigned_wz rc) as WU. pose proof (tsy_int_nz rc RC R0) as NZ.
  unfold SHB in *.
  lstep. if_cases KR; zify_cond KR; try (exfalso; clear - KR NZ WU; rewrite ?WU in KR; lia).
  tsy_xsteps_to 0x4624c%Z.
  apply evt_done. reflexivity.
Qed.

(* fprintf returns straight to the cleanup *)
Lemma tsy_wJ1 : forall (s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TSY (wz F_PC_CL) (wz F_PC_CL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_PC_CL)) (wz F_PC_CL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros. unfold F_PC_CL.
  replace (ret_pc (wz 0x853d4)) with (wz 0x853d4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  apply evt_done. reflexivity.
Qed.

(* fwrite returns to 0x8538c: j 0x851e0 *)
Lemma tsy_wJ2 : forall (s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TSY (wz F_PC_CL) (wz F_RA_FW) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)
    (TSY (ret_pc (wz F_RA_FW)) (wz F_RA_FW) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS C0 U0 UL0.
  intros. unfold F_PC_CL, F_RA_FW.
  replace (ret_pc (wz 0x85580)) with (wz 0x85580) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  lstep.
  apply evt_done. reflexivity.
Qed.

End Mid.
