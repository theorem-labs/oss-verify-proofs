(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/I_lift2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 48 of its 85 lines of code are new or changed and 165 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_strrchrL.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck I_lkit RT_iface D_defs D_kit I_strnlenw I_strlen C3_MuslStr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz I_strrchr I_memmoveL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section Contract.
Variable RT : rt_sig.

Definition strrchr_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s : Z) (str slack : list byte) (c : byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> Z.land (bv_unsigned a1) 255 = bv_unsigned c ->
  bytes_at bsegs m s (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str -> Z.of_nat (length str) < 2^40 ->
  (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
  0 < s <= 2^47 -> (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= s) ->
  checked_src RT Σ m sp lo s (Z.of_nat (length str) + 1) ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_strrchr m)))
    (fun cf => exists r, memrchr_resA s (str ++ [Z_to_bv 8 0]) c r
       /\ icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r fc lo 0 0 m (fun _ => True) cf).

(* a pure fact and its witness, out of an ASTA state predicate *)
Lemma asta_ex_pure : forall Σ PMc (phi : word -> Prop) (P : word -> machine_state -> Prop) cf,
  ASTA RT Σ PMc (fun ms => exists r, phi r /\ P r ms) cf -> exists r, phi r /\ ASTA RT Σ PMc (P r) cf.
Proof.
  intros Σ PMc phi P cf. unfold ASTA, AST. intros (A & (r & H1 & H2) & C & D).
  exists r. split; [exact H1|]. split; [exact A| split; [exact H2| split; [exact C| exact D]]].
Qed.

End Contract.

Section Lift.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_SR : forall Σ m, ART RT Σ m -> icells_sn m /\ icells_sl m /\ srr_cells m /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Theorem strrchr_lift : strrchr_icontract RT.
Proof using AF RIP AF_SR AF_SHW.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s str slack c lo
    FDO MST -> HC BUF NZ L40 PAD S0 SEPB CSRC ART0 MI0 CALL.
  intros T cf Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_SR Σ m ART0) as (ICS & ISL & SRC & M2S).
  destruct CSRC as (CS & SEPS).
  assert (CHS : chk_ok m s (Z.of_nat (length str) + 1)) by (apply (chk_ok_of_h RT AF_SHW Σ m s _ ART0); [lia| exact CS]).
  assert (RS : s + Z.of_nat (length str) + 1 <= 2^47).
  { destruct CHS as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (W1 : evt bsegs (istrrchr_post ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo s str c m)
                 (entry_st ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_strrchr m)).
  { unfold entry_st, e_strrchr. rewrite ESP.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    step.
    apply (istrrchr_spec RIP) with (s := s) (slack := slack); try reflexivity; try assumption; rewrite ?(unsigned_lit usp) by ul;
      try ul; try assumption. }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (asta_evt_h RT AF Σ PMc _ _ MST W1') Hc). intros c1 Hc1. apply Hk.
  apply (asta_ex_pure RT Σ PMc (fun r => memrchr_resA s (str ++ [Z_to_bv 8 0]) c r)
           (fun r ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r fc m' ms
                    /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                    /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) 0 0 m m' /\ True)).
  eapply ASTA_conseq; [exact Hc1|]. intros ms PO.
  unfold istrrchr_post in PO.
  destruct PO as (r & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI & ST' & RES).
  exists r. split; [exact RES|].
  rewrite (unsigned_lit usp) in MU, ST' by ul.
  destruct (icpt_after_h RT AF Σ m m' usp lo _ 0 0 ART0 LOW ltac:(ul) ltac:(ul) MU WM) as (ART' & PRES).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[]]; injection E as <- <-. right; ul. }
  { intros i Hi. lia. }
  exists m'. split; [rewrite ESP; do 15 eexists; reflexivity|].
  split; [split; [exact ART'| split; [exact MI| split; [exact WM| exact ST']]]|].
  split; [exact PRES| exact I].
Qed.

End Lift.
