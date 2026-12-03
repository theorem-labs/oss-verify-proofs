(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_defl_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 56 of its 68 lines of code are new or changed and 135 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_pass.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.

Section PASS.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.

Lemma fine_passiveD : forall W (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch W m m' -> disjoint_from W (dl_S L) 112 -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) ->
  rw_cells bsegs m (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) -> dout bsegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells bsegs m' (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) /\ dout bsegs m' L rest0 c.
Proof using SPH LAY BEL IO.
  intros W m m' c zp1 zp2 zp3 zresv MU D1 D2 ZS OUT ROOM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (io_no _ _ _ _ _ _ IO) as Q3.
  assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L c zp1 zp2 zp3 zresv)) = 112).
  { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
  split.
  - apply (rw_cells_agree bsegs m m' _ _ ZS). rewrite EZ. eapply agree_iv_munch; [exact MU| lia| lia|]. replace (dl_S L + 112 - dl_S L) with 112 by lia. exact D1.
  - eapply dout_agree; [exact OUT| exact (unbox _ ROOM)|]. eapply agree_iv_munch; [exact MU| lia| lia|].
    replace (dl_NO L + Z.of_nat (length rest0) - dl_NO L) with (Z.of_nat (length rest0)) by lia. exact D2.
Qed.

Lemma fine_passiveA : forall (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch [(lo, sp); (dl_As L, dl_As L + 212)] m m' ->
  rw_cells bsegs m (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) -> dout bsegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells bsegs m' (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) /\ dout bsegs m' L rest0 c.
Proof using SPH LAY BEL IO.
  intros m m' c zp1 zp2 zp3 zresv MU ZS OUT ROOM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as Q1. pose proof (io_os _ _ _ _ _ _ IO) as Q2. pose proof (io_no _ _ _ _ _ _ IO) as Q3. unfold apart in Q1, Q2.
  apply (fine_passiveD [(lo, sp); (dl_As L, dl_As L + 212)] m m'); [exact MU| | | exact ZS| exact OUT| exact ROOM]; cbn [disjoint_from]; lia.
Qed.
End PASS.

Ltac fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2 :=
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    destruct (fine_passiveD L inp rest0 lo sp SPH LAY BEL IO W ma mb _ _ _ _ _ MUf
                ltac:(let Q1 := fresh in let Q2 := fresh in let Q3 := fresh in let Q4 := fresh in let B := fresh in
                      pose proof (la_Ss _ _ LAY) as Q1; pose proof (la_Sb _ _ LAY) as Q2; pose proof (la_Sp _ _ LAY) as Q3; pose proof (la_Sh _ _ LAY) as Q4;
                      pose proof BEL as B; unfold dlay_below in B; unfold apart in Q1, Q2, Q3, Q4; cbn [disjoint_from]; lia)
                ltac:(let Q1 := fresh in let Q2 := fresh in let Q3 := fresh in let Q4 := fresh in let Q5 := fresh in
                      pose proof (io_os _ _ _ _ _ _ IO) as Q1; pose proof (io_ob _ _ _ _ _ _ IO) as Q2; pose proof (io_op _ _ _ _ _ _ IO) as Q3; pose proof (io_oh _ _ _ _ _ _ IO) as Q4;
                      pose proof (io_no _ _ _ _ _ _ IO) as Q5; unfold apart in Q1, Q2, Q3, Q4; cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2] end.
