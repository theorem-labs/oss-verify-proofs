(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_pcfmt.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 339 of its 457 lines of code are new or changed and 388 lines of the source are left out. *)
(* printf_common (gzio ASan 0x49ec4) returns without a report on gzio_fuzzer's static
   formats "%d", "%f" and "%s" (the generic part of libiec61850's A/I_snpf, at gzio's addresses, with
   gzio's last directives).
   - dlast_stmt dl: printf_common's directive loop, entered at 0x4a004 on the last directive dl (and its NUL), comes
     back to the loop's exit (I_pcmsg.pcl_post).
   - dlast_d, dlast_f: "%d" and "%f" (I_snpd's walks; "%d" is the case of pcom_dintl_spec).
   - pcom_last_spec: a format of literal text l1 and one last directive dl (dlast_stmt) walks printf_common to its
     return; pcom_lasts_spec: the same for "%s" over a C string. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcdint I_pcdstr I_pcfmt I_pcmsg I_pcmsg2 I_snpd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

(** printf_common's loop on its last directive dl, from 0x4a004 to the loop's exit *)
Definition dlast_stmt (dl : list Z) : Prop :=
  forall (q p ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 (q + -2240) -> s0 = Z_to_bv 64 q -> s2 = Z_to_bv 64 10 -> s3 = Z_to_bv 64 p -> s4 = Z_to_bv 64 86697 ->
  s5 = Z_to_bv 64 ap -> s7 = Z_to_bv 64 9 -> s8 = Z_to_bv 64 (q + -2184) -> s10 = Z_to_bv 64 (-1) -> s11 = Z_to_bv 64 37 ->
  bytes_at bsegs m p (zb8 (dl ++ [0])) -> rw_cells bsegs m (q + -2216) DIR0 ->
  stk bsegs m lo (q + -2240) -> lo <= q + -2320 -> p + Z.of_nat (length dl) + 1 <= lo -> q <= 2^47 -> 0 <= ap < 2^63 ->
  mem_inv bsegs m ->
  evt bsegs (pcl_post q (p + Z.of_nat (length dl)) (ap + 8) gp tp s0 s2 s4 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a2e4) fc None m (seg_rom bsegs)).

Lemma dlast_d : dlast_stmt [37; 100].
Proof.
  unfold dlast_stmt. intros until m. intros E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 BY DIR ST LO PLO QH AP MI.
  cbn [length Z.of_nat Pos.of_succ_nat Pos.succ app] in *.
  exact (pcom_dintl_spec q p ap 100 lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 (or_introl eq_refl) BY DIR ST LO ltac:(lia) QH AP MI).
Qed.
Lemma dlast_f : dlast_stmt [37; 102].
Proof.
  unfold dlast_stmt. intros until m. intros E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 BY DIR ST LO PLO QH AP MI.
  cbn [length Z.of_nat Pos.of_succ_nat Pos.succ app] in *.
  exact (pcom_dfltl_spec q p ap lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 BY DIR ST LO ltac:(lia) QH AP MI).
Qed.

(** "%c": printf_parse_next, printf_get_value_size's char-size path ("cCsS", then format_get_char_size's
    "CS" / "cs[" and no length modifier: one byte), "sS" not matched, and SKIP_SCALAR_ARG's integer path (the slot
    is skipped, not read); then the loop's exit.  The walk is pcom_dintl_spec's, with the steps found by stepping. *)
Lemma pcom_dcharl_spec : forall (q p ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 (q + -2240) -> s0 = Z_to_bv 64 q -> s2 = Z_to_bv 64 10 -> s3 = Z_to_bv 64 p -> s4 = Z_to_bv 64 86697 ->
  s5 = Z_to_bv 64 ap -> s7 = Z_to_bv 64 9 -> s8 = Z_to_bv 64 (q + -2184) -> s10 = Z_to_bv 64 (-1) -> s11 = Z_to_bv 64 37 ->
  bytes_at bsegs m p (zb8 [37; 99; 0]) -> rw_cells bsegs m (q + -2216) DIR0 ->
  stk bsegs m lo (q + -2240) -> lo <= q + -2320 -> p + 3 <= lo -> q <= 2^47 -> 0 <= ap < 2^63 ->
  mem_inv bsegs m ->
  evt bsegs (pcl_post q (p + 2) (ap + 8) gp tp s0 s2 s4 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a2e4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros -> -> -> -> -> -> -> -> -> -> BY DIR ST LO PLO QH AP MI.
  apply dir0_split in DIR. unfold DIRS in DIR. cbn [repeat] in DIR.
  pose proof (bytes_at_bound _ _ _ _ BY) as PB. cbn [length zb8 map] in PB.
  unfold zb8 in BY. cbn [map] in BY.
  pose proof (bytes_at_nth1 bsegs m p _ 0 _ BY eq_refl) as B0. pose proof (bytes_at_nth1 bsegs m p _ 1 _ BY eq_refl) as B1.
  pose proof (bytes_at_nth1 bsegs m p _ 2 _ BY eq_refl) as B2. clear BY.
  change (Z.of_nat 0) with 0 in B0. change (Z.of_nat 1) with 1 in B1. change (Z.of_nat 2) with 2 in B2. rewrite Z.add_0_r in B0.
  apply ro_C1_of_bytes in B0. apply ro_C1_of_bytes in B1. apply ro_C1_of_bytes in B2.
  pose proof (munch_refl [(q + -2320, q + -2240); (q + -2216, q + -2176)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUp : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2184)) = q + -2184) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 8 0) = 0) by reflexivity.
  repeat (tryif at_pc 0x4aa90%Z then fail else first [ (at_pc 0x69b5c%Z; strchr_call) | xstep ]).
  apply rw_forget in DIR; cbn [cells_size csize Nat.add] in DIR.
  apply evt_done; unfold pcl_post; do 19 eexists; split; [reflexivity|].
  split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [rewrite ?EUs in *; eassumption| eexists; exact DIR].
Qed.

Lemma dlast_c : dlast_stmt [37; 99].
Proof.
  unfold dlast_stmt. intros until m. intros E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 BY DIR ST LO PLO QH AP MI.
  cbn [length Z.of_nat Pos.of_succ_nat Pos.succ app] in *.
  exact (pcom_dcharl_spec q p ap lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 BY DIR ST LO ltac:(lia) QH AP MI).
Qed.

(** the directive loop at a NUL (a format of literal text only): from 0x4a004 straight to the loop's exit *)
Definition pnil_post (q : Z) (gp tp s0 : word) (F : bvmap 5 word) (fc : fcsr0) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 (q + -2240)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 0x4aa90) fc None m' (seg_rom bsegs)
    /\ munch [(q + -2320, q + -2240); (q + -2216, q + -2176)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (q + -2240)
    /\ (exists junk, rw_cells bsegs m' (q + -2216) [CB 40 junk]).

Lemma pcom_dnil_spec : forall (q p ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 (q + -2240) -> s0 = Z_to_bv 64 q -> s2 = Z_to_bv 64 10 -> s3 = Z_to_bv 64 p -> s4 = Z_to_bv 64 86697 ->
  s5 = Z_to_bv 64 ap -> s7 = Z_to_bv 64 9 -> s8 = Z_to_bv 64 (q + -2184) -> s10 = Z_to_bv 64 (-1) -> s11 = Z_to_bv 64 37 ->
  bytes_at bsegs m p [z8] -> rw_cells bsegs m (q + -2216) DIR0 ->
  stk bsegs m lo (q + -2240) -> lo <= q + -2320 -> (p + 1 <= lo \/ q <= p) -> 0 <= p -> p + 1 < 2^63 -> q <= 2^47 ->
  0 <= ap < 2^63 -> mem_inv bsegs m ->
  evt bsegs (pnil_post q gp tp s0 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a2e4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros -> -> -> -> -> -> -> -> -> -> BY DIR ST LO PLO P0 PH QH AP MI.
  apply dir0_split in DIR. unfold DIRS in DIR. cbn [repeat] in DIR.
  apply ro_C1_of_bytes in BY.
  pose proof ST as (LO0 & _ & _).
  pose proof (munch_refl [(q + -2320, q + -2240); (q + -2216, q + -2176)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUp : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2184)) = q + -2184) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 8 0) = 0) by reflexivity.
  repeat (tryif at_pc 0x4aa90%Z then fail else first [ (at_pc 0x69b5c%Z; strchr_call) | xstep ]).
  apply rw_forget in DIR; cbn [cells_size csize Nat.add] in DIR.
  apply evt_done; unfold pnil_post; do 28 eexists; split; [reflexivity|].
  split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [rewrite ?EUs in *; eassumption| eexists; exact DIR].
Qed.

(* a format of literal text l1 then dl: l1's bytes, then dl and the NUL *)
Lemma fmt_last_pieces : forall m A l1 dl, cstr_at m A (zb8 (l1 ++ dl)) ->
  bytes_at bsegs m A (zb8 l1) /\ bytes_at bsegs m (A + Z.of_nat (length l1)) (zb8 (dl ++ [0])).
Proof.
  intros m A l1 dl (BY & _).
  change [z8] with (zb8 [0]) in BY. rewrite <- zb8_app, <- app_assoc, zb8_app in BY.
  apply (proj1 (bytes_at_app bsegs m A _ _)) in BY. destruct BY as [B1 B2]. rewrite length_zb8 in B2. split; assumption.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Ltac tr_below B MU := apply (bytes_at_agree bsegs _ _ _ _ B); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
  cbn [outside]; rewrite ?length_zb8, ?length_app in Hx; cbn [length zb8 map] in Hx; lia.

(** printf_common on literal text l1 and one last directive dl *)
Lemma pcom_last_spec : forall (A : Z) (l1 dl : list Z) (ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dlast_stmt dl -> (1 <= length dl)%nat ->
  a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  txt_ok l1 = true ->
  cstr_at m A (zb8 (l1 ++ dl)) -> A + Z.of_nat (length l1) + Z.of_nat (length dl) + 1 <= lo ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> 0 <= ap < 2^63 ->
  chk_ok m A (Z.of_nat (length l1) + Z.of_nat (length dl) + 1) -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros SEG DL1 -> -> OK1 CS AB ST LO LOLO SPH S16 AP0 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  unfold kHighShadowEnd in LOLO.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  pose proof (fmt_last_pieces m A l1 dl CS) as PP.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (LF : Z.of_nat (length (zb8 (l1 ++ dl))) = Z.of_nat (length l1) + Z.of_nat (length dl)).
  { rewrite length_zb8, !length_app. lia. }
  call (pcom_head_spec RIP q A ap (zb8 (l1 ++ dl)) lo);
    [ reflexivity | reflexivity | reflexivity | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | exact S16
    | exact CS | rewrite length_zb8, !length_app; lia | rewrite LF; lia | rewrite LF; exact CHK
    | exact PCX | exact MI | ].
  destruct PC1 as (jb & FRb). destruct PC2 as (jd & DIR). destruct POST as (ja & FRa). rename PC into ST, PC0 into FRh.
  call (pcom_setup_spec q jd); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR | exact S16 | lia | assumption | ].
  eapply evt_cut; [eapply (pcom_scan_spec l1 A); [reflexivity | reflexivity | exact OK1 | tr_below (proj1 PP) MU | assumption] |].
  intros ms' (a0' & ->).
  call (SEG q (A + Z.of_nat (length l1)) ap lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | tr_below (proj2 PP) MU | assumption | exact ST | lia | lia | lia | lia | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd2 & DIR2) end.
  call (pcom_end2_spec q ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
    [ reflexivity | exact FRh | lia | assumption | ].
  release_frame FRa PC (q + -2216). release_frame DIR2 PC (q + -2176). release_frame FRb PC (q + -104).
  unfold pcom_saved in FRh. release_frame FRh PC q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact PC].
Qed.

(** printf_common on literal text l1 and "%s" of a C string *)
Lemma pcom_lasts_spec : forall (A : Z) (l1 : list Z) (ap S : Z) (str : list byte) (lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  txt_ok l1 = true ->
  cstr_at m A (zb8 (l1 ++ [37; 115])) -> A + Z.of_nat (length l1) + 3 <= lo ->
  ro_cells bsegs m ap [C8 (Z_to_bv 64 S)] -> bv_unsigned sp <= ap -> ap + 8 < 2^63 ->
  cstr_at m S str -> 0 < S -> (S + Z.of_nat (length str) + 1 <= lo \/ bv_unsigned sp <= S) -> S + Z.of_nat (length str) + 1 < 2^47 ->
  chk_ok m S (Z.of_nat (length str) + 1) ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  chk_ok m A (Z.of_nat (length l1) + 3) -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros -> -> OK1 CS AB SLOT QAP APH CSS S0 SSEP SH CHKS ST LO LOLO SPH S16 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  unfold kHighShadowEnd in LOLO.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  pose proof (fmt_last_pieces m A l1 [37; 115] CS) as PP.
  pose proof (conj SLOT I) as SLOTb. clear SLOT.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (LF : Z.of_nat (length (zb8 (l1 ++ [37; 115]))) = Z.of_nat (length l1) + 2).
  { rewrite length_zb8, !length_app. cbn [length]. lia. }
  call (pcom_head_spec RIP q A ap (zb8 (l1 ++ [37; 115])) lo);
    [ reflexivity | reflexivity | reflexivity | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | exact S16
    | exact CS | rewrite length_zb8, !length_app; cbn [length]; lia | rewrite LF; lia
    | rewrite LF; replace (Z.of_nat (length l1) + 2 + 1) with (Z.of_nat (length l1) + 3) by lia; exact CHK
    | exact PCX | exact MI | ].
  destruct PC1 as (jb & FRb). destruct PC2 as (jd & DIR). destruct POST as (ja & FRa). rename PC into ST, PC0 into FRh.
  call (pcom_setup_spec q jd); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR | exact S16 | lia | assumption | ].
  eapply evt_cut; [eapply (pcom_scan_spec l1 A); [reflexivity | reflexivity | exact OK1 | tr_below (proj1 PP) MU | assumption] |].
  intros ms' (a0' & ->).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SLOT1 : ro_cells bsegs mm ap [C8 (Z_to_bv 64 S)]) by
      (apply (ro_cells_agree bsegs m mm _ _ (proj1 SLOTb)); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside cells_size csize Nat.add] in *; lia);
    assert (CS1 : cstr_at mm S str) by
      (apply (cstr_agree m mm S str CSS); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; lia);
    assert (CHK1 : chk_ok mm S (Z.of_nat (length str) + 1)) by
      (eapply chk_ok_agree; [exact CHKS | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]);
    assert (PCX1 : pctx mm) by
      (apply (pctx_munch _ m mm PCX MU); [assumption| intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; lia]) end.
  call (pcom_dstr_last_spec RIP q (A + Z.of_nat (length l1)) ap S str lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | tr_below (proj2 PP) MU | assumption | exact SLOT1 | lia | lia
    | exact CS1 | exact S0 | lia | exact SH | exact CHK1 | exact PCX1 | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd2 & DIR2) end.
  call (pcom_end2_spec q ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
    [ reflexivity | exact FRh | lia | assumption | ].
  release_frame FRa PC (q + -2216). release_frame DIR2 PC (q + -2176). release_frame FRb PC (q + -104).
  unfold pcom_saved in FRh. release_frame FRh PC q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact PC].
Qed.

(* a string argument's facts, carried to the current memory (as in I_pcmsg2) *)
Local Ltac str_facts m MU SLOT CSS CHKS PCX SLOT1 CS1 CHK1 PCX1 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SLOT1 : ro_cells bsegs mm _ _) by
      (apply (ro_cells_agree bsegs m mm _ _ SLOT); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside cells_size csize Nat.add] in *; lia);
    assert (CS1 : cstr_at mm _ _) by
      (apply (cstr_agree m mm _ _ CSS); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; lia);
    assert (CHK1 : chk_ok mm _ _) by
      (eapply chk_ok_agree; [exact CHKS | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]);
    assert (PCX1 : pctx mm) by
      (apply (pctx_munch _ m mm PCX MU); [assumption| intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; lia]) end.

Lemma sss_pieces : forall m A, cstr_at m A (zb8 [37; 115; 37; 115; 37; 115]) ->
  bytes_at bsegs m A (zb8 [37; 115; 37]) /\ bytes_at bsegs m (A + 2) (zb8 [37; 115; 37])
  /\ bytes_at bsegs m (A + 4) (zb8 [37; 115; 0]).
Proof.
  intros m A (BY & _).
  split; [pose proof (bytes_at_sub m A _ 0 3 BY ltac:(cbn; lia)) as B; cbn [firstn skipn zb8 map app Z.of_nat] in B |- *;
          rewrite Z.add_0_r in B; exact B|].
  split; [pose proof (bytes_at_sub m A _ 2 3 BY ltac:(cbn; lia)) as B; cbn [firstn skipn zb8 map app Z.of_nat] in B |- *; exact B|].
  pose proof (bytes_at_sub m A _ 4 3 BY ltac:(cbn; lia)) as B; cbn [firstn skipn zb8 map app Z.of_nat] in B |- *; exact B.
Qed.

(** printf_common on "%s%s%s" (gz_error's message: path, ": ", msg), static, over three consecutive va slots *)
Lemma pcom_sss_spec : forall (A ap S1 S2 S3 : Z) (str1 str2 str3 : list byte) (lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  cstr_at m A (zb8 [37; 115; 37; 115; 37; 115]) -> A + 7 <= lo ->
  ro_cells bsegs m ap [C8 (Z_to_bv 64 S1)] -> ro_cells bsegs m (ap + 8) [C8 (Z_to_bv 64 S2)] ->
  ro_cells bsegs m (ap + 16) [C8 (Z_to_bv 64 S3)] ->
  bv_unsigned sp <= ap -> ap + 24 < 2^63 ->
  cstr_at m S1 str1 -> 0 < S1 -> (S1 + Z.of_nat (length str1) + 1 <= lo \/ bv_unsigned sp <= S1) ->
  S1 + Z.of_nat (length str1) + 1 < 2^47 -> chk_ok m S1 (Z.of_nat (length str1) + 1) ->
  cstr_at m S2 str2 -> 0 < S2 -> (S2 + Z.of_nat (length str2) + 1 <= lo \/ bv_unsigned sp <= S2) ->
  S2 + Z.of_nat (length str2) + 1 < 2^47 -> chk_ok m S2 (Z.of_nat (length str2) + 1) ->
  cstr_at m S3 str3 -> 0 < S3 -> (S3 + Z.of_nat (length str3) + 1 <= lo \/ bv_unsigned sp <= S3) ->
  S3 + Z.of_nat (length str3) + 1 < 2^47 -> chk_ok m S3 (Z.of_nat (length str3) + 1) ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  chk_ok m A 7 -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros -> -> CS AB SL1 SL2 SL3 QAP APH CSS1 S10 SSEP1 SH1 CHKS1 CSS2 S20 SSEP2 SH2 CHKS2
    CSS3 S30 SSEP3 SH3 CHKS3 ST LO LOLO SPH S16 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  unfold kHighShadowEnd in LOLO.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  pose proof (sss_pieces m A CS) as PP.
  pose proof (conj SL1 I) as SL1b. pose proof (conj SL2 I) as SL2b. pose proof (conj SL3 I) as SL3b. clear SL1 SL2 SL3.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  call (pcom_head_spec RIP q A ap (zb8 [37; 115; 37; 115; 37; 115]) lo);
    [ reflexivity | reflexivity | reflexivity | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | exact S16
    | exact CS | cbn; lia | cbn [zb8 map length Z.of_nat Pos.of_succ_nat Pos.succ]; lia
    | cbn [zb8 map length Z.of_nat Pos.of_succ_nat Pos.succ]; exact CHK
    | exact PCX | exact MI | ].
  destruct PC1 as (jb & FRb). destruct PC2 as (jd & DIR). destruct POST as (ja & FRa). rename PC into ST, PC0 into FRh.
  call (pcom_setup_spec q jd); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR | exact S16 | lia | assumption | ].
  str_facts m MU (proj1 SL1b) CSS1 CHKS1 PCX SLa CSa CHKa PCXa.
  call (pcom_dstr_spec RIP q A ap 37 S1 str1 lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | lia | tr_below (proj1 PP) MU | assumption | exact SLa | lia | lia
    | exact CSa | exact S10 | lia | exact SH1 | exact CHKa | exact PCXa | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd2 & DIR2) end.
  call (pcom_setup_spec q jd2); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR2 | exact S16 | lia | assumption | ].
  str_facts m MU (proj1 SL2b) CSS2 CHKS2 PCX SLb CSb CHKb PCXb.
  call (pcom_dstr_spec RIP q (A + 2) (ap + 8) 37 S2 str2 lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | lia | tr_below (proj1 (proj2 PP)) MU | assumption | exact SLb | lia | lia
    | exact CSb | exact S20 | lia | exact SH2 | exact CHKb | exact PCXb | assumption | lia | (unfold kHighShadowEnd; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd3 & DIR3) end.
  call (pcom_setup_spec q jd3); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR3 | exact S16 | lia | assumption | ].
  replace (A + 2 + 2) with (A + 4) by lia. replace (ap + 8 + 8) with (ap + 16) by lia.
  str_facts m MU (proj1 SL3b) CSS3 CHKS3 PCX SLc CSc CHKc PCXc.
  call (pcom_dstr_last_spec RIP q (A + 4) (ap + 16) S3 str3 lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | tr_below (proj2 (proj2 PP)) MU | assumption | exact SLc | lia | lia
    | exact CSc | exact S30 | lia | exact SH3 | exact CHKc | exact PCXc | assumption | lia | (unfold kHighShadowEnd; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd4 & DIR4) end.
  call (pcom_end2_spec q ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11); [ reflexivity | exact FRh | lia | assumption | ].
  release_frame FRa PC (q + -2216). release_frame DIR4 PC (q + -2176). release_frame FRb PC (q + -104).
  unfold pcom_saved in FRh. release_frame FRh PC q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact PC].
Qed.

(** I_pchead.pcom_head_spec with the format above the stack pointer too (a caller's stack, as gzio_fuzzer's
    gzprintf(file, input)); the proof is pcom_head_spec's *)
Lemma pcom_head_spec' : forall (q A ap : Z) (fmt : list byte) (lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 q -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  stk bsegs m lo q -> lo <= q - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> q <= 2^47 -> q mod 16 = 0 ->
  cstr_at m A fmt -> (1 <= length fmt)%nat -> (A + Z.of_nat (length fmt) + 1 <= lo \/ q <= A) ->
  A + Z.of_nat (length fmt) + 1 <= 2^47 ->
  chk_ok m A (Z.of_nat (length fmt) + 1) -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pch_post q A ap ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros -> -> -> ST LO LOLO SPH S16 CS L1 AB AH CHK PCX MI.
  pose proof (cstr_bound m A fmt CS) as (A0 & AB').
  unfold kHighShadowEnd in LOLO.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  carve_frame 104%nat ST. rename FR into FRh.
  carve_frame 2072%nat ST. rename FR into FRb.
  carve_frame 40%nat ST. rename FR into DIR.
  carve_frame 24%nat ST. rename FR into FRa.
  apply (rw_cells_split_CB bsegs _ _ [] 104 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRh; [| reflexivity].
  cbn [mk_CB_cells app] in FRh.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in FRa; [| reflexivity]. cbn [mk_CB_cells app] in FRa.
  xsteps_to 0x69bfc%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (CS1 : cstr_at mm A fmt) by
    (apply (cstr_agree m mm A fmt CS); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside] in *; lia) end.
  call internal_strlen_spec; [reflexivity| exact CS1| assumption|].
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CHK1 : chk_ok mm A (Z.of_nat (length fmt) + 1)) by
      (eapply chk_ok_agree; [exact CHK | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]);
    assert (PCX1 : pctx mm) by
      (apply (pctx_munch _ m mm PCX MU); [assumption| intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; lia]);
    destruct PCX1 as (M2S1 & PC1) end.
  call (pcf_check RIP (q + -2240) A (Z.of_nat (length fmt))).
  all: first [ exact ST | exact CHK1 | exact M2S1 | exact PC1 | assumption | lia | idtac ].
  destruct (cstr_byte _ A fmt 0 CS ltac:(lia)) as (b0 & Hb0 & Bnz0 & _). rewrite Z.add_0_r in Hb0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Hb0' : bytes_at bsegs mm A [b0]) by
    (apply (bytes_at_agree bsegs m mm _ _ Hb0); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside length] in *; lia) end.
  pose proof (ro_C1_of_bytes _ _ _ Hb0') as CB0. clear Hb0 Hb0'.
  pose proof (z8_neq b0 Bnz0) as BNZ.
  xsteps_to 0x4a2b8%Z.
  replace (q - 4096) with (q + -4096) by lia.
  xsteps_to 0x4a2b8%Z.
  pose proof (bv_unsigned_in_range 8 b0) as BR0. unfold bv_modulus in BR0. change (2 ^ Z.of_N 8) with 256 in BR0.
  brF K0.
  xsteps_to 0x4a2b8%Z.
  replace (q - 4096) with (q + -4096) by lia.
  xsteps_to 0x4a2b8%Z.
  rewrite EUq in POST.
  apply rw_forget in FRa. cbn [cells_size csize Nat.add] in FRa.
  apply evt_done. unfold pch_post. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact POST|]. split; [exact FRh|].
  split; [eexists; exact FRb|]. split; [eexists; exact DIR| eexists; exact FRa].
Qed.

(** printf_common on the empty format (the default branch of gzio_fuzzer's case 11 when the copied input starts with a
    NUL): the read-range check of its one byte, then straight to the exit; static or on a caller's stack *)
Lemma pcom_empty_spec : forall (A ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ bv_unsigned sp <= A) -> A + 1 <= 2^47 ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> 0 <= ap < 2^63 ->
  chk_ok m A 1 -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros -> -> BY A0 AB AH ST LO LOLO SPH S16 AP0 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (CS : cstr_at m A []) by (split; [exact BY | intros []]).
  unfold kHighShadowEnd in LOLO.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  carve_frame 104%nat ST. rename FR into FRh.
  carve_frame 2072%nat ST. rename FR into FRb.
  carve_frame 40%nat ST. rename FR into DIR.
  carve_frame 24%nat ST. rename FR into FRa.
  apply (rw_cells_split_CB bsegs _ _ [] 104 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRh; [| reflexivity].
  cbn [mk_CB_cells app] in FRh.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in FRa; [| reflexivity]. cbn [mk_CB_cells app] in FRa.
  xsteps_to 0x69bfc%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (CS1 : cstr_at mm A []) by
    (apply (cstr_agree m mm A [] CS); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside length] in *; lia) end.
  call internal_strlen_spec; [reflexivity| exact CS1| assumption|].
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CHK1 : chk_ok mm A (Z.of_nat (length (@nil byte)) + 1)) by
      (cbn [length Z.of_nat]; eapply chk_ok_agree; [exact CHK | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]);
    assert (PCX1 : pctx mm) by
      (apply (pctx_munch _ m mm PCX MU); [assumption| intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; lia]);
    destruct PCX1 as (M2S1 & PC1) end.
  call (pcf_check RIP (q + -2240) A (Z.of_nat (length (@nil byte)))).
  all: first [ exact ST | exact CHK1 | exact M2S1 | exact PC1 | assumption | (cbn [length Z.of_nat]; lia) | lia | idtac ].
  (* the format's NUL, carried to the current memory by the step tactics *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : bytes_at bsegs mm A [z8] |- _ => pose proof (ro_C1_of_bytes _ _ _ H) as CB0 end end.
  rewrite EUq in POST. rename POST into STp.
  (* as in pcom_head_spec: the stack probe's address in the frame's form *)
  repeat (tryif at_pc 0x4aa90%Z then fail else
          first [ (at_pc 0x69b5c%Z; strchr_call) | xstep
                | lazymatch goal with |- context [q - 4096] => replace (q - 4096) with (q + -4096) by lia end ]).
  call (pcom_end2_spec q ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
    [ reflexivity | exact FRh | lia | assumption | ].
  lazymatch goal with H : stk bsegs _ lo (q + -2240) |- _ => rename H into STe end.
  release_frame FRa STe (q + -2216). release_frame DIR STe (q + -2176). release_frame FRb STe (q + -104).
  unfold pcom_saved in FRh. release_frame FRh STe q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact STe].
Qed.

(** printf_common on a format of literal text only (no '%'), static or on a caller's stack: the default branch of
    gzio_fuzzer's case 11, gzprintf(file, input) with every '%' made '!' *)
Lemma pcom_txt_spec : forall (A : Z) (l1 : list Z) (ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  (1 <= length l1)%nat -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  txt_ok l1 = true ->
  cstr_at m A (zb8 l1) -> (A + Z.of_nat (length l1) + 1 <= lo \/ bv_unsigned sp <= A) -> A + Z.of_nat (length l1) + 1 <= 2^47 ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> 0 <= ap < 2^63 ->
  chk_ok m A (Z.of_nat (length l1) + 1) -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a1a4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros L1 -> -> OK1 CS AB AH ST LO LOLO SPH S16 AP0 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  unfold kHighShadowEnd in LOLO.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  pose proof CS as (BYc & NZ).
  assert (PP : bytes_at bsegs m A (zb8 l1) /\ bytes_at bsegs m (A + Z.of_nat (length l1)) [z8]).
  { apply (proj1 (bytes_at_app bsegs m A _ _)) in BYc. destruct BYc as [B1 B2]. rewrite length_zb8 in B2. split; assumption. }
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  call (pcom_head_spec' q A ap (zb8 l1) lo);
    [ reflexivity | reflexivity | reflexivity | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | exact S16
    | exact CS | rewrite length_zb8; lia | rewrite length_zb8; lia | rewrite length_zb8; lia | rewrite length_zb8; exact CHK
    | exact PCX | exact MI | ].
  destruct PC1 as (jb & FRb). destruct PC2 as (jd & DIR). destruct POST as (ja & FRa). rename PC into ST, PC0 into FRh.
  call (pcom_setup_spec q jd); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR | exact S16 | lia | assumption | ].
  eapply evt_cut.
  { eapply (pcom_scan_spec l1 A); [reflexivity | reflexivity | exact OK1 | | assumption].
    apply (bytes_at_agree bsegs _ _ _ _ (proj1 PP)); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
      cbn [outside]; rewrite ?length_zb8 in Hx; lia. }
  intros ms' (a0' & ->).
  call (pcom_dnil_spec q (A + Z.of_nat (length l1)) ap lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity
    | apply (bytes_at_agree bsegs _ _ _ _ (proj2 PP)); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside length] in *; lia
    | assumption | exact ST | lia | lia | lia | lia | lia | lia | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd2 & DIR2) end.
  call (pcom_end2_spec q ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
    [ reflexivity | exact FRh | lia | assumption | ].
  release_frame FRa PC (q + -2216). release_frame DIR2 PC (q + -2176). release_frame FRb PC (q + -104).
  unfold pcom_saved in FRh. release_frame FRh PC q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact PC].
Qed.
End WithRIP.
