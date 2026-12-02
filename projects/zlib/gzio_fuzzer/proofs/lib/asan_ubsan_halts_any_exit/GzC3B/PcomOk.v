(* SPDX-License-Identifier: MIT *)
(* IWalk.pcom_ok for gzio_fuzzer's formats.  pcom_ok lo A VA q W m asks printf_common to be
   silent at stack pointer q after any write of its caller inside W; each lemma here gives it from the format's (and
   the "%s" argument's) facts at m, when W misses them, the shadow and printf_common's cells (in_PCR). *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcdint I_pcdstr I_pcfmt I_pcmsg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk PcomSil.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

(** W misses the shadow and printf_common's cells *)
Definition pc_apart (W : list (Z * Z)) : Prop :=
  (forall x, 0x7fff8000 <= x < 0x10007fff8007 -> outside W x) /\ (forall x, in_PCR x -> outside W x).

(** W misses [a, a + n) *)
Definition apart (W : list (Z * Z)) (a n : Z) : Prop := forall x, a <= x < a + n -> outside W x.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Local Ltac pc_sides :=
  first [ reflexivity | assumption | lia | (unfold kHighShadowEnd in *; lia)
        | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); first [assumption | lia | (unfold kHighShadowEnd in *; lia)]) ].

(* the facts printf_common reads, carried from m to a memory its caller wrote only inside W *)
Lemma cstr_keep : forall W m m1 A s, munch W m m1 -> cstr_at m A s -> apart W A (Z.of_nat (length s) + 1) -> cstr_at m1 A s.
Proof.
  intros W m m1 A s MU CS AP. apply (cstr_agree m m1 A s CS). apply (agree_of_munch _ _ _ _ MU).
  intros x Hx. apply AP. lia.
Qed.
Lemma chk_keep : forall W m m1 A n, munch W m m1 -> chk_ok m A n -> 0 <= A -> A + n <= 2^47 -> pc_apart W -> chk_ok m1 A n.
Proof.
  intros W m m1 A n MU CK A0 AH (SH & _). eapply chk_ok_agree; [exact CK | exact A0 | exact AH |].
  apply (agree_of_munch _ _ _ _ MU). exact SH.
Qed.
Lemma pctx_keep : forall W m m1, munch W m m1 -> wmono bsegs m m1 -> pctx m -> pc_apart W -> pctx m1.
Proof. intros W m m1 MU WM PX (_ & PC). exact (pctx_munch W m m1 PX MU WM PC). Qed.

(** a format of one directive dl ("%d", "%f", "%c"), static (below lo) *)
Lemma pcom_ok_dlast : forall lo A VA q W m dl,
  dlast_stmt dl -> (1 <= length dl)%nat ->
  cstr_at m A (zb8 dl) -> A + Z.of_nat (length dl) + 1 <= lo -> chk_ok m A (Z.of_nat (length dl) + 1) -> pctx m ->
  apart W A (Z.of_nat (length dl) + 1) -> pc_apart W ->
  lo <= q - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> q <= 2^47 -> q mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA q W m.
Proof using RIP.
  intros lo A VA q W m dl SEG DL CS AB CK PX APW PCW LO HS Q47 Q16 VA0.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  unfold pcom_ok. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc MU WM MI ST.
  apply (pcom_last_spec RIP A [] dl VA lo); cbn [app length Z.of_nat txt_ok] in *;
    first [ exact SEG | exact DL | reflexivity | exact MI
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (cstr_keep W m m1 A _ MU CS); rewrite length_zb8; exact APW)
          | (apply (chk_keep W m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep W m m1 MU WM PX PCW)
          | pc_sides ].
Qed.

(** "%s" of a C string at S, through the va slot at VA; the format static *)
Lemma pcom_ok_s : forall lo A VA q W m S (str : list byte),
  cstr_at m A (zb8 [37; 115]) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  ro_cells bsegs m VA [C8 (Z_to_bv 64 S)] -> q <= VA -> VA + 8 < 2^63 ->
  cstr_at m S str -> 0 < S -> (S + Z.of_nat (length str) + 1 <= lo \/ q <= S) -> S + Z.of_nat (length str) + 1 < 2^47 ->
  chk_ok m S (Z.of_nat (length str) + 1) ->
  apart W A 3 -> apart W VA 8 -> apart W S (Z.of_nat (length str) + 1) -> pc_apart W ->
  lo <= q - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> q <= 2^47 -> q mod 16 = 0 ->
  pcom_ok lo A VA q W m.
Proof using RIP.
  intros lo A VA q W m S str CS AB CK PX SL QV VH CSS S0 SSEP SH CKS APA APV APS PCW LO HS Q47 Q16.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _). cbn [length zb8 map] in *.
  unfold pcom_ok. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc MU WM MI ST.
  assert (SL1 : ro_cells bsegs m1 VA [C8 (Z_to_bv 64 S)]).
  { apply (ro_cells_agree bsegs m m1 _ _ SL). apply (agree_of_munch _ _ _ _ MU). intros x Hx. apply APV.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
  apply (pcom_lasts_spec RIP A [] VA S str lo); cbn [app length Z.of_nat txt_ok] in *;
    first [ reflexivity | exact MI | exact SL1 | exact S0 | exact SH
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (cstr_keep W m m1 A _ MU CS); cbn [length zb8 map Z.of_nat]; exact APA)
          | (apply (cstr_keep W m m1 S _ MU CSS); exact APS)
          | (apply (chk_keep W m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | (apply (chk_keep W m m1 _ _ MU CKS); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep W m m1 MU WM PX PCW)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); first [lia | destruct SSEP; [left | right]; lia])
          | pc_sides ].
Qed.

(** a format of literal text only (no '%', at least one byte), static or above q (the fuzzer's stack) *)
Lemma pcom_ok_txt : forall lo A VA q W m (l1 : list Z),
  (1 <= length l1)%nat -> txt_ok l1 = true ->
  cstr_at m A (zb8 l1) -> (A + Z.of_nat (length l1) + 1 <= lo \/ q <= A) -> A + Z.of_nat (length l1) + 1 <= 2^47 ->
  chk_ok m A (Z.of_nat (length l1) + 1) -> pctx m ->
  apart W A (Z.of_nat (length l1) + 1) -> pc_apart W ->
  lo <= q - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> q <= 2^47 -> q mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA q W m.
Proof using RIP.
  intros lo A VA q W m l1 L1 OK CS AB AH CK PX APW PCW LO HS Q47 Q16 VA0.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  unfold pcom_ok. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc MU WM MI ST.
  apply (pcom_txt_spec RIP A l1 VA lo);
    first [ exact L1 | exact OK | reflexivity | exact MI
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (cstr_keep W m m1 A _ MU CS); rewrite length_zb8; exact APW)
          | (apply (chk_keep W m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep W m m1 MU WM PX PCW)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); destruct AB; [left | right]; lia)
          | pc_sides ].
Qed.

(** the empty format, static or above q *)
Lemma pcom_ok_empty : forall lo A VA q W m,
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ q <= A) -> A + 1 <= 2^47 -> chk_ok m A 1 -> pctx m ->
  apart W A 1 -> pc_apart W ->
  lo <= q - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> q <= 2^47 -> q mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA q W m.
Proof using RIP.
  intros lo A VA q W m BY A0 AB AH CK PX APW PCW LO HS Q47 Q16 VA0.
  unfold pcom_ok. intros m1 ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc MU WM MI ST.
  apply (pcom_empty_spec RIP A VA lo);
    first [ reflexivity | exact MI | exact A0 | exact AH
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); exact ST)
          | (apply (bytes_at_agree bsegs m m1 _ _ BY); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; apply APW;
             cbn [length Z.of_nat Pos.of_succ_nat] in Hx; lia)
          | (apply (chk_keep W m m1 _ _ MU CK); first [lia | unfold kHighShadowEnd in *; lia | exact PCW])
          | exact (pctx_keep W m m1 MU WM PX PCW)
          | (rewrite unsigned_lit by (unfold kHighShadowEnd in *; lia); destruct AB; [left | right]; lia)
          | pc_sides ].
Qed.
End WithRIP.
