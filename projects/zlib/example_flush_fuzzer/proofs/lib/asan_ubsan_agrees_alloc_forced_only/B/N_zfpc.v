(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/Lib/TacDiet2.v, lines 7-9, 12-15, 99-532, 632-635, 657-661, 693-763, 885-912, 1050-1151, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/Tac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcdint I_pcdstr I_pcfmt.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Lemma fmt_pieces2 : forall m A l1 n1 l2 c n2 l3,
  cstr_at m A (zb8 (l1 ++ [37; 115] ++ (n1 :: l2) ++ [37; c] ++ n2 :: l3)) ->
  bytes_at bsegs m A (zb8 l1) /\ bytes_at bsegs m (A + Z.of_nat (length l1)) (zb8 [37; 115; n1])
  /\ bytes_at bsegs m (A + Z.of_nat (length l1) + 2) (zb8 (n1 :: l2))
  /\ bytes_at bsegs m (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2))) (zb8 [37; c; n2])
  /\ bytes_at bsegs m (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2)) + 2) (zb8 (n2 :: l3))
  /\ bytes_at bsegs m (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2)) + 2 + Z.of_nat (length (n2 :: l3))) [z8].
Proof.
  intros m A l1 n1 l2 c n2 l3 CS.
  assert (CS1 : cstr_at m A (zb8 (l1 ++ [37; 115] ++ n1 :: (l2 ++ [37; c] ++ n2 :: l3)))) by exact CS.
  destruct (fmt_pieces m A l1 115 n1 (l2 ++ [37; c] ++ n2 :: l3) CS1) as (B1 & B2 & B3 & B4).
  assert (CS2 : cstr_at m (A + Z.of_nat (length l1) + 2) (zb8 ((n1 :: l2) ++ [37; c] ++ n2 :: l3))).
  { split.
    - apply (proj2 (bytes_at_app bsegs m _ _ _)). split; [exact B3|]. rewrite length_zb8. exact B4.
    - intros HIN. apply (proj2 CS). unfold zb8 in *. rewrite (map_app (Z_to_bv 8) l1). apply in_or_app. right.
      rewrite (map_app (Z_to_bv 8) [37; 115]). apply in_or_app. right. exact HIN. }
  destruct (fmt_pieces m (A + Z.of_nat (length l1) + 2) (n1 :: l2) c n2 l3 CS2) as (C1 & C2 & C3 & C4).
  exact (conj B1 (conj B2 (conj C1 (conj C2 (conj C3 C4))))).
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Ltac tr_below B MU := apply (bytes_at_agree bsegs _ _ _ _ B); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
  cbn [outside]; rewrite ?length_zb8 in Hx; cbn [length zb8 map] in Hx; lia.

Lemma pcom_fstrint_spec : forall (A : Z) (l1 : list Z) (n1 : Z) (l2 : list Z) (c n2 : Z) (l3 : list Z) (ap S : Z) (str : list byte) (lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem),
  a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 ap ->
  txt_ok l1 = true -> txt_ok (n1 :: l2) = true -> txt_ok (n2 :: l3) = true -> (c = 100 \/ c = 117) ->
  cstr_at m A (zb8 (l1 ++ [37; 115] ++ (n1 :: l2) ++ [37; c] ++ n2 :: l3)) ->
  A + Z.of_nat (length l1) + Z.of_nat (length l2) + Z.of_nat (length l3) + 8 <= lo ->
  ro_cells bsegs m ap [C8 (Z_to_bv 64 S)] -> bv_unsigned sp <= ap -> ap + 16 < 2^63 ->
  cstr_at m S str -> 0 < S -> (S + Z.of_nat (length str) + 1 <= lo \/ bv_unsigned sp <= S) -> S + Z.of_nat (length str) + 1 < 2^47 ->
  chk_ok m S (Z.of_nat (length str) + 1) ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  chk_ok m A (Z.of_nat (length l1) + Z.of_nat (length l2) + Z.of_nat (length l3) + 7) -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x48adc) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros -> -> OK1 OK2 OK3 CC CS AB SLOT QAP APH CSS S0 SSEP SH CHKS ST LO LOLO SPH S16 CHK PCX MI.
  set (q := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  unfold kHighShadowEnd in LOLO.
  pose proof (cstr_bound _ _ _ CS) as (A0 & _).
  pose proof (fmt_pieces2 m A l1 n1 l2 c n2 l3 CS) as PP.
  pose proof (conj SLOT I) as SLOTb. clear SLOT.
  pose proof (munch_refl [(q - PCOM_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (NX1 : 0 < n1 < 256).
  { cbn [txt_ok forallb] in OK2. apply andb_prop in OK2. destruct OK2 as [H _]. apply andb_prop in H. destruct H as [H _].
    apply andb_prop in H. destruct H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia. }
  assert (NX2 : 0 < n2 < 256).
  { cbn [txt_ok forallb] in OK3. apply andb_prop in OK3. destruct OK3 as [H _]. apply andb_prop in H. destruct H as [H _].
    apply andb_prop in H. destruct H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia. }
  assert (LF : Z.of_nat (length (zb8 (l1 ++ [37; 115] ++ (n1 :: l2) ++ [37; c] ++ n2 :: l3)))
               = Z.of_nat (length l1) + Z.of_nat (length l2) + Z.of_nat (length l3) + 6).
  { rewrite length_zb8, !length_app. cbn [length]. lia. }
  call (pcom_head_spec RIP q A ap (zb8 (l1 ++ [37; 115] ++ (n1 :: l2) ++ [37; c] ++ n2 :: l3)) lo);
    [ reflexivity | reflexivity | reflexivity | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | exact S16
    | exact CS | rewrite length_zb8, !length_app; cbn [length]; lia | rewrite LF; lia
    | rewrite LF; replace (Z.of_nat (length l1) + Z.of_nat (length l2) + Z.of_nat (length l3) + 6 + 1)
                    with (Z.of_nat (length l1) + Z.of_nat (length l2) + Z.of_nat (length l3) + 7) by lia; exact CHK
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
  call (pcom_dstr_spec RIP q (A + Z.of_nat (length l1)) ap n1 S str lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | exact NX1 | tr_below (proj1 (proj2 PP)) MU | assumption | exact SLOT1 | lia | lia
    | exact CS1 | exact S0 | lia | exact SH | exact CHK1 | exact PCX1 | exact ST | lia | (unfold kHighShadowEnd; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd2 & DIR2) end.
  call (pcom_setup_spec q jd2); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR2 | exact S16 | lia | assumption | ].
  eapply evt_cut; [eapply (pcom_scan_spec (n1 :: l2) (A + Z.of_nat (length l1) + 2)); [reflexivity | reflexivity | exact OK2 | tr_below (proj1 (proj2 (proj2 PP))) MU | assumption] |].
  intros ms' (a0'' & ->).
  call (pcom_dint_spec q (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2))) (ap + 8) c n2 lo);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | exact CC | exact NX2 | tr_below (proj1 (proj2 (proj2 (proj2 PP)))) MU | assumption | assumption | lia | (cbn [length]; lia) | lia | lia
    | assumption | ].
  lazymatch goal with H : exists junk, rw_cells bsegs _ (q + -2216) [CB 40 junk] |- _ => destruct H as (jd3 & DIR4) end.
  call (pcom_setup_spec q jd3); [reflexivity | reflexivity | reflexivity | reflexivity | exact DIR4 | exact S16 | lia | assumption | ].
  eapply evt_cut; [eapply (pcom_scan_spec (n2 :: l3) (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2)) + 2));
                     [reflexivity | reflexivity | exact OK3 | tr_below (proj1 (proj2 (proj2 (proj2 (proj2 PP))))) MU | assumption] |].
  intros ms' (a0''' & ->).
  lazymatch goal with H : rw_cells bsegs _ (q + -2216) DIR0 |- _ => rename H into DIR3 end.
  call (pcom_end_spec q (A + Z.of_nat (length l1) + 2 + Z.of_nat (length (n1 :: l2)) + 2 + Z.of_nat (length (n2 :: l3)))
          ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
    [ reflexivity | reflexivity | reflexivity | reflexivity | tr_below (proj2 (proj2 (proj2 (proj2 (proj2 PP))))) MU
    | eapply (cells_byte _ _ _ 36%nat z8); [exact DIR3 | reflexivity | lia] | exact FRh | lia | assumption | ].
  release_frame FRa PC (q + -2216). unfold DIR0 in DIR3. release_frame DIR3 PC (q + -2176). release_frame FRb PC (q + -104).
  unfold pcom_saved in FRh. release_frame FRh PC q.
  apply evt_done. unfold pcom_post. rewrite (unsigned_lit q) by lia. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact PC].
Qed.
End WithRIP.
