(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7AdlerA.v, SHA-256
   ab3f53a315c6df89cc6369ca92c0ae3141c4170ae0d3d06a3a5afc213ed14beb and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7AdlerB.v, SHA-256
   dc4c4a1769a4a1b6411f8b36fc7398f630d772c69e6069c15ee1e8e2abbcf472 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7Adler.v, SHA-256
   a8f71c763ee8c33b7f9e87223d013852428d7dde5fd1ad25edab92cbb6e727d5; 3 files joined in one, each a module with its old
   name; stated over the image's own segments in place of one run's; names of files that are joined now; a comment names
   no class that the library does not have (RunCtx.v was in the older one; BA takes no class argument here); one lemma
   stands in another file, stated for every list of registers; lemmas name the section variables that they use. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7AdlerAAnd2More_2.v, SHA-256
   c2935ddf735f6df1f3a4389882bc0225009229e5179226ff3bb466d70abad8a9; 3 modules of that file joined in this one; one
   definition that nothing uses left out; one repeated short name left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7AdlerAAnd2More.v, SHA-256
   4f27d4fc506fb6e7d09c2454941645d0c5f184c8192950f6fda30e03b62f0f3a; with the module paths, addresses and sizes of this
   target. *)
(* 3 modules, each named after the file that it was; other files name them S7AdlerAAnd2More.<module>: S7AdlerA,
   S7AdlerB, S7Adler. *)
From LinuxProcessSemantics Require LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World Require
  SrcO_zlib_zlib_uncompress3_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec WalkBasicsAndTraceLemmas_StepTac StoreOkAnd2More WalkBasicsAndChecksumLemmas
  WalkBasics TraceLemmas_Files FuzzZAnd2More FuzzMem LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW Require S7AdlerBase
  S7_code_20000_20a30AndS7Adler_code S7AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  CkMathAdler CkWalk CkMathCrc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require U7Adler_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module S7AdlerA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.
Import StoreOkAnd2More.Hoare.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.WalkTac.
Import StoreOkAnd2More.StoreOk.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.Frame.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.RefMemcpyLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.AgentLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.SumWalkTac.
Import FuzzZAnd2More.FuzzLib.
Import FuzzZAnd2More.FuzzZ.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FuzzMem. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7AdlerBase.
Import S7_code_20000_20a30AndS7Adler_code.S7Adler_code. Import FuzzZAnd2More.FuzzAdlerLib.
Import LiaFast.
Import CkTables.
Import CkModel.
Import CkMathAdler.
Import CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 byte_at.

Definition LD : list reg := [1; 2; 3; 4; 7; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 12; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
Definition LB : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 12; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29]%bv.

Definition AMREF : Z := 66540.
Definition AMREF2 : Z := 66440.

Import U7Adler_general.S7AdlerA.
Section ADL.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].


  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG, AMREF, AMREF2; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Lemma a1_run : forall regs (retw : word) (a : Z),
    ret_ok retw -> getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 ->
    exists r, msteps RSEGS (mkst regs (0x172e0 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ keeps_cs regs r.
  Proof.
    intros regs retw a Hret R1 R10 R11 R12 Ha Hl.
    destruct (rd1 adr0 ltac:(lia)) as (b0 & Hb0 & Eb0).
    pose proof (BA_range adr0) as Hb. pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split; [|split].
    - stepz F_1712c D_1712c. rewrite (hi16_machine a) by lia.
      stepz F_17130 D_17130.
      stepz F_17134 D_17134.
      stepi F_17138 D_17138; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_ft F_1713c D_1713c ltac:(condZ).
      lbu_pl F_17140 D_17140 Hb0 Eb0.
      stepz F_17144 D_17144. stepz F_17148 D_17148. stepz F_1714c D_1714c. stepz F_17150 D_17150.
      stepz F_17154 D_17154.
      stepi F_17158 D_17158; znorm. rewrite (zv_sltu 65520 (lo16 a + BA adr0)) by lia.
      stepz F_1715c D_1715c.
      stepz F_17160 D_17160. rewrite land_negflag.
      stepz F_17164 D_17164.
      stepz F_17168 D_17168. rewrite (csub_machine (lo16 a + BA adr0)) by (lia || reflexivity).
      stepz F_1716c D_1716c.
      (* [lia] proves the premise in a step of its own, after the statement about BA is complete *)
      pose proof (csub_nonneg (lo16 a + BA adr0)) as Hc1. specialize (Hc1 ltac:(lia)).
      stepi F_17170 D_17170; znorm. rewrite (zv_sltu 65520 (csub (lo16 a + BA adr0) + hi16 a)) by lia.
      stepz F_17174 D_17174.
      stepz F_17178 D_17178.
      stepz F_1717c D_1717c.
      stepz F_17180 D_17180. rewrite land_negflag.
      stepz F_17184 D_17184. rewrite (csub16_machine (csub (lo16 a + BA adr0) + hi16 a)) by (lia || reflexivity).
      stepz F_17188 D_17188.
      stepret F_1718c D_1718c retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - gres. rewrite <- (adler_len1_path a (BA adr0)) by lia. cbv zeta.
      rewrite <- !csub_sltu, <- csub_sltu_shift16. reflexivity.
    - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
  Qed.

  Lemma d16_seg0 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17558 : word) m rom) (mkst r (0x17598 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_173a4 D_173a4 Hb0 Eb0.
      lbu_pl F_173a8 D_173a8 Hb1 Eb1.
      lbu_pl F_173ac D_173ac Hb2 Eb2.
      lbu_pl F_173b0 D_173b0 Hb3 Eb3.
      stepz F_173b4 D_173b4.
      stepz F_173b8 D_173b8.
      stepz F_173bc D_173bc.
      stepz F_173c0 D_173c0.
      stepz F_173c4 D_173c4.
      stepz F_173c8 D_173c8.
      stepz F_173cc D_173cc.
      lbu_pl F_173d0 D_173d0 Hb4 Eb4.
      lbu_pl F_173d4 D_173d4 Hb5 Eb5.
      lbu_pl F_173d8 D_173d8 Hb6 Eb6.
      lbu_pl F_173dc D_173dc Hb7 Eb7.
      stepz F_173e0 D_173e0.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg1 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17598 : word) m rom) (mkst r (0x175c8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_173e4 D_173e4.
      stepz F_173e8 D_173e8.
      stepz F_173ec D_173ec.
      stepz F_173f0 D_173f0.
      stepz F_173f4 D_173f4.
      stepz F_173f8 D_173f8.
      stepz F_173fc D_173fc.
      lbu_pl F_17400 D_17400 Hb8 Eb8.
      lbu_pl F_17404 D_17404 Hb9 Eb9.
      lbu_pl F_17408 D_17408 Hb10 Eb10.
      lbu_pl F_1740c D_1740c Hb11 Eb11.
      stepz F_17410 D_17410.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg2 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x175c8 : word) m rom) (mkst r (0x175f8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_17414 D_17414.
      stepz F_17418 D_17418.
      stepz F_1741c D_1741c.
      stepz F_17420 D_17420.
      stepz F_17424 D_17424.
      stepz F_17428 D_17428.
      stepz F_1742c D_1742c.
      lbu_pl F_17430 D_17430 Hb12 Eb12.
      lbu_pl F_17434 D_17434 Hb13 Eb13.
      lbu_pl F_17438 D_17438 Hb14 Eb14.
      lbu_pl F_1743c D_1743c Hb15 Eb15.
      stepz F_17440 D_17440.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg3 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x175f8 : word) m rom) (mkst r (0x17620 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    eexists. split.
    - stepz F_17444 D_17444.
      stepz F_17448 D_17448.
      stepz F_1744c D_1744c.
      stepz F_17450 D_17450.
      stepz F_17454 D_17454.
      stepz F_17458 D_17458.
      stepz F_1745c D_1745c.
      stepz F_17460 D_17460.
      stepz F_17464 D_17464.
      stepz F_17468 D_17468.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg0 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17430 : word) m rom) (mkst r (0x17470 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_1727c D_1727c Hb0 Eb0.
      lbu_pl F_17280 D_17280 Hb1 Eb1.
      lbu_pl F_17284 D_17284 Hb2 Eb2.
      lbu_pl F_17288 D_17288 Hb3 Eb3.
      stepz F_1728c D_1728c.
      stepz F_17290 D_17290.
      stepz F_17294 D_17294.
      stepz F_17298 D_17298.
      stepz F_1729c D_1729c.
      stepz F_172a0 D_172a0.
      stepz F_172a4 D_172a4.
      lbu_pl F_172a8 D_172a8 Hb4 Eb4.
      lbu_pl F_172ac D_172ac Hb5 Eb5.
      lbu_pl F_172b0 D_172b0 Hb6 Eb6.
      lbu_pl F_172b4 D_172b4 Hb7 Eb7.
      stepz F_172b8 D_172b8.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg1 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 7)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17470 : word) m rom) (mkst r (0x174a0 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_172bc D_172bc.
      stepz F_172c0 D_172c0.
      stepz F_172c4 D_172c4.
      stepz F_172c8 D_172c8.
      stepz F_172cc D_172cc.
      stepz F_172d0 D_172d0.
      stepz F_172d4 D_172d4.
      lbu_pl F_172d8 D_172d8 Hb8 Eb8.
      lbu_pl F_172dc D_172dc Hb9 Eb9.
      lbu_pl F_172e0 D_172e0 Hb10 Eb10.
      lbu_pl F_172e4 D_172e4 Hb11 Eb11.
      stepz F_172e8 D_172e8.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg2 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 11)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x174a0 : word) m rom) (mkst r (0x174d0 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_172ec D_172ec.
      stepz F_172f0 D_172f0.
      stepz F_172f4 D_172f4.
      stepz F_172f8 D_172f8.
      stepz F_172fc D_172fc.
      stepz F_17300 D_17300.
      stepz F_17304 D_17304.
      lbu_pl F_17308 D_17308 Hb12 Eb12.
      lbu_pl F_1730c D_1730c Hb13 Eb13.
      lbu_pl F_17310 D_17310 Hb14 Eb14.
      lbu_pl F_17314 D_17314 Hb15 Eb15.
      stepz F_17318 D_17318.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg3 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 15)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x174d0 : word) m rom) (mkst r (0x174f4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    eexists. split.
    - stepz F_1731c D_1731c.
      stepz F_17320 D_17320.
      stepz F_17324 D_17324.
      stepz F_17328 D_17328.
      stepz F_1732c D_1732c.
      stepz F_17330 D_17330.
      stepz F_17334 D_17334.
      stepz F_17338 D_17338.
      stepz F_1733c D_1733c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  Lemma d16_body : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17558 : word) m rom) (mkst r (0x17620 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (d16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (d16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (d16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (d16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma b16_body : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17430 : word) m rom) (mkst r (0x174f4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (b16_seg0 regs A B p RC R14 R13 Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & K1).
    destruct (b16_seg1 r1 _ _ p C1 A1 B1 T1 T2 T3 T4 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & K2).
    destruct (b16_seg2 r2 _ _ p C2 A2 B2 U1 U2 U3 U4 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & K3).
    destruct (b16_seg3 r3 _ _ p C3 A3 B3 V1 V2 V3 V4 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma d16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 11 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17558 : word) m rom) (mkst r (0x17624 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 11 = Z_to_bv 64 15
      /\ lkeeps LD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest RC R14 R13 RN R11 Hrest Hq Hfit.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R11).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1746c D_1746c ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E11.
      + solve_ka.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R11).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest C1 A1 B1 N1 E11 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1746c D_1746c ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma b16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 30 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k)) ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17430 : word) m rom) (mkst r (0x174f8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 30 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps LB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n RC R14 R13 RE Hq Hfit.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat 1)) by (rewrite (K1 29%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact RE).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_17340 D_17340 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S (S k)))) by (rewrite (K1 29%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact RE).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (q + Z.of_nat n + 16 * Z.of_nat (S (S k))) with (q + Z.of_nat (n + 16) + 16 * Z.of_nat (S k)) in E29 by lia.
      destruct (IH r1 ab q (n + 16)%nat C1 A1 B1 E29 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_17340 D_17340 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma sb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x17368 : word) m rom) (mkst r (0x17380 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R11 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_171b4 D_171b4 Hb0 Eb0.
        stepz F_171b8 D_171b8. stepz F_171bc D_171bc. stepz F_171c0 D_171c0. stepz F_171c4 D_171c4.
        stepb_ft F_171c8 D_171c8 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17368 : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LS regs r)).
      { eexists. split.
        - lbu_pl F_171b4 D_171b4 Hb0 Eb0.
          stepz F_171b8 D_171b8. stepz F_171bc D_171bc. stepz F_171c0 D_171c0. stepz F_171c4 D_171c4.
          stepb_tk F_171c8 D_171c8 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma tb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x1762c : word) m rom) (mkst r (0x17644 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R15 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_17478 D_17478 Hb0 Eb0.
        stepz F_1747c D_1747c. stepz F_17480 D_17480. stepz F_17484 D_17484. stepz F_17488 D_17488.
        stepb_ft F_1748c D_1748c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x1762c : word) m rom)
               (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LT regs r)).
      { eexists. split.
        - lbu_pl F_17478 D_17478 Hb0 Eb0.
          stepz F_1747c D_1747c. stepz F_17480 D_17480. stepz F_17484 D_17484. stepz F_17488 D_17488.
          stepb_tk F_1748c D_1748c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S15 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S15 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  Lemma smod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs (0x17380 : word) m rom) (mkst r (0x173d0 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps LM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_171cc D_171cc. stepz F_171d0 D_171d0. step_auipc F_171d4 D_171d4. stepz F_171d8 D_171d8.
      stepz F_171dc D_171dc.
      ld_amag F_171e0 D_171e0.
      stepi F_171e4 D_171e4; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_171e8 D_171e8.
      stepz F_171ec D_171ec. rewrite land_negflag.
      stepz F_171f0 D_171f0. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_171f4 D_171f4 B.
      stepz F_171f8 D_171f8.
      srli_z F_171fc D_171fc (B - amag_t B).
      stepz F_17200 D_17200.
      srli_z F_17204 D_17204 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_17208 D_17208.
      stepz F_1720c D_1720c.
      stepz F_17210 D_17210. rewrite (amag_mod B HB).
      stepz F_17214 D_17214.
      stepz F_17218 D_17218.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma tmod_run : forall regs (A B : Z),
    getr regs 10 = Z_to_bv 64 AMREF -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs (0x17644 : word) m rom) (mkst r (0x17688 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R10 R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - ld_amag F_17490 D_17490.
      mulhu_z F_17494 D_17494 A.
      mulhu_z F_17498 D_17498 B.
      stepz F_1749c D_1749c.
      srli_z F_174a0 D_174a0 (A - amag_t A).
      stepz F_174a4 D_174a4.
      stepz F_174a8 D_174a8.
      srli_z F_174ac D_174ac (B - amag_t B).
      stepz F_174b0 D_174b0.
      stepz F_174b4 D_174b4. stepz F_174b8 D_174b8.
      srli_z F_174bc D_174bc (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_174c0 D_174c0 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_174c4 D_174c4. stepz F_174c8 D_174c8.
      stepz F_174cc D_174cc. rewrite (amag_mod A HA).
      stepz F_174d0 D_174d0. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma comb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps RSEGS (mkst regs (0x17688 : word) m rom) (mkst r (0x17690 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_174d4 D_174d4. stepz F_174d8 D_174d8. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma bmod_run : forall regs (A B bp rem i : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 17 = Z_to_bv 64 4223091239536077 -> getr regs 7 = Z_to_bv 64 65521 ->
    getr regs 15 = Z_to_bv 64 bp -> getr regs 5 = Z_to_bv 64 5552 ->
    getr regs 12 = Z_to_bv 64 rem -> getr regs 16 = Z_to_bv 64 i ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps RSEGS (mkst regs (0x174f8 : word) m rom) (mkst r (0x1753c : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 15 = Z_to_bv 64 (bp + 5552)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 16 = Z_to_bv 64 (i + 1)
      /\ lkeeps LE regs r.
  Proof.
    intros regs A B bp rem i R14 R13 R17 R7 R15 R5 R12 R16 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
    - mulhu_z F_17344 D_17344 A.
      mulhu_z F_17348 D_17348 B.
      stepz F_1734c D_1734c.
      srli_z F_17350 D_17350 (A - amag_t A).
      stepz F_17354 D_17354.
      stepz F_17358 D_17358.
      srli_z F_1735c D_1735c (B - amag_t B).
      stepz F_17360 D_17360.
      stepz F_17364 D_17364.
      srli_z F_17368 D_17368 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_1736c D_1736c.
      stepz F_17370 D_17370. rewrite (amag_mod A HA).
      srli_z F_17374 D_17374 rem.
      srli_z F_17378 D_17378 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_1737c D_1737c.
      stepz F_17380 D_17380. rewrite (amag_mod B HB).
      stepz F_17384 D_17384.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End ADL.
End S7AdlerA.

Module S7AdlerB.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.
Import StoreOkAnd2More.Hoare.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.WalkTac.
Import StoreOkAnd2More.StoreOk.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.Frame.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.RefMemcpyLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.AgentLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.SumWalkTac.
Import FuzzZAnd2More.FuzzLib.
Import FuzzZAnd2More.FuzzZ.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FuzzMem. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7AdlerBase.
Import S7_code_20000_20a30AndS7Adler_code.S7Adler_code. Import FuzzZAnd2More.FuzzAdlerLib. Import
  S7AdlerAAnd2More.S7AdlerA.
Import LiaFast.
Import CkTables.
Import CkModel.
Import CkMathCrc.
Import CkMathAdler.
Import CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold adler_blocks csub lo16 hi16 byte_at.

Definition KP : list reg := [1; 2; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition LK : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
Definition AMAGICv : Z := 4223091239536077.
Definition NEG5552 : Z := 18446744073709546064.

Section ADLB.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BS := (bytes_at RSEGS m).
  #[local] Abbreviation PL := (bytes_at RSEGS m adr0 (Z.to_nat len0)).

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        apply rd_amag; exact Himg
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Ltac kept K H r := rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H.

  Lemma blk_loop : forall (c : nat) regs (i : nat) (ab : Z * Z) (rem : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 5 = Z_to_bv 64 5552 -> getr regs 6 = Z_to_bv 64 NEG5552 ->
    getr regs 17 = Z_to_bv 64 AMAGICv -> getr regs 7 = Z_to_bv 64 65521 -> getr regs 28 = Z_to_bv 64 346 ->
    getr regs 16 = Z_to_bv 64 (Z.of_nat i) -> getr regs 15 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat i) ->
    getr regs 12 = Z_to_bv 64 rem ->
    getr regs 14 = Z_to_bv 64 (fst (adler_blocks i ab PL)) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_blocks i ab PL)) ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 ->
    rem = len0 - 5552 * Z.of_nat i -> 5552 * Z.of_nat (S c) <= rem < 5552 * Z.of_nat (S c) + 5552 ->
    exists r, msteps RSEGS (mkst regs (0x1741c : word) m rom) (mkst r (0x17540 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks (i + S c) ab PL))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks (i + S c) ab PL))
      /\ getr r 15 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (i + S c))
      /\ getr r 12 = Z_to_bv 64 (rem - 5552 * Z.of_nat (S c))
      /\ getr r 16 = Z_to_bv 64 (Z.of_nat (i + S c))
      /\ lkeeps LK regs r.
  Proof.
    induction c as [|c IH]; intros regs i ab rem R11 R5 R6 R17 R7 R28 R16 R15 R12 R14 R13 Hab1 Hab2 Hrem Hc.
    -
      set (q := adr0 + 5552 * Z.of_nat i) in *.
      set (ab1 := adler_blocks i ab PL) in *.
      pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
      rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17430 : word) m rom)
               (fun r => getr r 30 = Z_to_bv 64 (q + Z.of_nat 0)
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                         /\ getr r 29 = Z_to_bv 64 (q + Z.of_nat 0 + 16 * Z.of_nat 347)
                         /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                         /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 5 = Z_to_bv 64 5552 /\ getr r 6 = Z_to_bv 64 NEG5552
                         /\ getr r 17 = Z_to_bv 64 AMAGICv /\ getr r 7 = Z_to_bv 64 65521 /\ getr r 28 = Z_to_bv 64 346
                         /\ getr r 16 = Z_to_bv 64 (Z.of_nat i) /\ getr r 15 = Z_to_bv 64 q
                         /\ lkeeps LK regs r)).
      { eexists. split.
        - stepz F_17268 D_17268. stepz F_1726c D_1726c. stepz F_17270 D_17270.
          stepz F_17274 D_17274.
          match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
            replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
              by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
          stepz F_17278 D_17278.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. post. }
      cbv beta. intros r1 (S30 & S14 & S13 & S29 & S12 & S11 & S5 & S6 & S17 & S7 & S28 & S16 & S15 & K1).
      destruct (b16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 S30 S14 S13 S29 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & K2).
      change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
      pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
      destruct (bmod_run m rom r2 _ _ q (rem - 5552) (Z.of_nat i) A2 B2
                  ltac:(kept K2 S17 (17%bv : reg)) ltac:(kept K2 S7 (7%bv : reg)) ltac:(kept K2 S15 (15%bv : reg)) ltac:(kept K2 S5 (5%bv : reg))
                  ltac:(kept K2 S12 (12%bv : reg)) ltac:(kept K2 S16 (16%bv : reg)) HA HB ltac:(lia))
        as (r3 & M3 & A3 & B3 & C3 & T3 & I3 & K3).
      assert (E28 : getr r3 28 = Z_to_bv 64 346) by (rewrite (K3 (28%bv : reg)), (K2 (28%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S28).
      assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
      assert (Hsh : Z.shiftr (rem - 5552) 4 < 347).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
      assert (Hsh0 : 0 <= Z.shiftr (rem - 5552) 4) by (apply Z.shiftr_nonneg; lia).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
        stepb_ft F_17388 D_17388 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A3. replace (i + 1)%nat with (S i) by lia.
        rewrite (adler_blocks_bytes_S RSEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
      + gres. rewrite B3. replace (i + 1)%nat with (S i) by lia.
        rewrite (adler_blocks_bytes_S RSEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
      + gres. rewrite C3. zbv.
      + gres. rewrite E12. zbv.
      + gres. rewrite I3. zbv.
      + eapply lkeeps_trans; [exact K1|].
        intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]).
    -
      set (q := adr0 + 5552 * Z.of_nat i) in *.
      set (ab1 := adler_blocks i ab PL) in *.
      pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
      rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17430 : word) m rom)
               (fun r => getr r 30 = Z_to_bv 64 (q + Z.of_nat 0)
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                         /\ getr r 29 = Z_to_bv 64 (q + Z.of_nat 0 + 16 * Z.of_nat 347)
                         /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                         /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 5 = Z_to_bv 64 5552 /\ getr r 6 = Z_to_bv 64 NEG5552
                         /\ getr r 17 = Z_to_bv 64 AMAGICv /\ getr r 7 = Z_to_bv 64 65521 /\ getr r 28 = Z_to_bv 64 346
                         /\ getr r 16 = Z_to_bv 64 (Z.of_nat i) /\ getr r 15 = Z_to_bv 64 q
                         /\ lkeeps LK regs r)).
      { eexists. split.
        - stepz F_17268 D_17268. stepz F_1726c D_1726c. stepz F_17270 D_17270.
          stepz F_17274 D_17274.
          match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
            replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
              by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
          stepz F_17278 D_17278.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. post. }
      cbv beta. intros r1 (S30 & S14 & S13 & S29 & S12 & S11 & S5 & S6 & S17 & S7 & S28 & S16 & S15 & K1).
      destruct (b16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 S30 S14 S13 S29 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & K2).
      change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
      pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
      destruct (bmod_run m rom r2 _ _ q (rem - 5552) (Z.of_nat i) A2 B2
                  ltac:(kept K2 S17 (17%bv : reg)) ltac:(kept K2 S7 (7%bv : reg)) ltac:(kept K2 S15 (15%bv : reg)) ltac:(kept K2 S5 (5%bv : reg))
                  ltac:(kept K2 S12 (12%bv : reg)) ltac:(kept K2 S16 (16%bv : reg)) HA HB ltac:(lia))
        as (r3 & M3 & A3 & B3 & C3 & T3 & I3 & K3).
      assert (K13 : lkeeps LK regs r3).
      { eapply lkeeps_trans; [exact K1|].
        intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]). }
      assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
      assert (E28 : getr r3 28 = Z_to_bv 64 346) by (rewrite (K3 (28%bv : reg)), (K2 (28%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S28).
      assert (Hsh : 347 <= Z.shiftr (rem - 5552) 4).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
      assert (Hsh2 : Z.shiftr (rem - 5552) 4 < two64).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
      replace (Z.of_nat i + 1) with (Z.of_nat (S i)) in I3 by lia.
      replace (q + 5552) with (adr0 + 5552 * Z.of_nat (S i)) in C3 by lia.
      assert (A3' : getr r3 14 = Z_to_bv 64 (fst (adler_blocks (S i) ab PL))).
      { rewrite A3, (adler_blocks_bytes_S RSEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
      assert (B3' : getr r3 13 = Z_to_bv 64 (snd (adler_blocks (S i) ab PL))).
      { rewrite B3, (adler_blocks_bytes_S RSEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
      destruct (IH r3 (S i) ab (rem - 5552)
                  ltac:(kept K13 R11 (11%bv : reg)) ltac:(kept K13 R5 (5%bv : reg)) ltac:(kept K13 R6 (6%bv : reg))
                  ltac:(kept K13 R17 (17%bv : reg)) ltac:(kept K13 R7 (7%bv : reg)) ltac:(kept K13 R28 (28%bv : reg))
                  I3 C3 E12 A3' B3' Hab1 Hab2 ltac:(lia) ltac:(lia))
        as (r4 & M4 & A4 & B4 & C4 & T4 & I4 & K4).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
        stepb_tk F_17388 D_17388 ltac:(rwR; rewrite (kept K13 R28 (28%bv : reg)) || idtac; condZ).
        exact M4.
      + rewrite A4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
      + rewrite B4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
      + rewrite C4. zbv.
      + rewrite T4. zbv.
      + rewrite I4. zbv.
      + eapply lkeeps_trans; [exact K13 | exact K4].
  Qed.


  Ltac toKP H := apply (lkeeps_incl KP _ _ _ H); incl_dec.
  Ltac kp_chain := repeat match goal with
    | |- lkeeps KP ?a ?a => apply lkeeps_refl
    | |- lkeeps KP _ (regupd _ _ _) => solve_lkeeps
    | H : lkeeps _ ?a ?b |- lkeeps KP ?a ?c =>
        first [ constr_eq b c; toKP H
              | apply (lkeeps_trans KP a b c); [toKP H|] ] end.
  Ltac postK := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka | kp_chain ].

  Lemma tail8_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 10 = Z_to_bv 64 AMREF ->
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 < rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps RSEGS (mkst regs (0x17628 : word) m rom) (mkst r (0x17690 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps KP regs r.
  Proof.
    intros regs ab q n rest R10 R15 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x1762c : word) m rom)
             (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat n)
                       /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S (Z.to_nat (rest - 1))))
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n)))
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_17474 D_17474. apply mst_refl.
      - post. }
    cbv beta. intros r1 (S15 & S12 & S14 & S13 & S10 & K1).
    destruct (tb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (rest - 1)) r1 ab q n S15 S12 S14 S13 Hq ltac:(lia))
      as (r2 & M2 & A2 & B2 & K2).
    pose proof (sums_range64' ab (BS q (n + S (Z.to_nat (rest - 1)))) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
    destruct (tmod_run m rom Himg r2 _ _ ltac:(kept K2 S10 (10%bv : reg)) A2 B2 HA HB) as (r3 & M3 & A3 & B3 & K3).
    destruct (comb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
    exists r4. split; [|split].
    - eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3 | exact M4].
    - rewrite V4. replace (n + Z.to_nat rest)%nat with (n + S (Z.to_nat (rest - 1)))%nat by lia. reflexivity.
    - kp_chain.
  Qed.

  Lemma tail_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 10 = Z_to_bv 64 AMREF ->
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps RSEGS (mkst regs (0x17624 : word) m rom) (mkst r (0x17690 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps KP regs r.
  Proof.
    intros regs ab q n rest R10 R15 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    destruct (Z.eq_dec rest 0) as [-> | Hne].
    - pose proof (sums_range64' ab (BS q n) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17644 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 AMREF
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepb_tk F_17470 D_17470 ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S14 & S13 & K1).
      destruct (tmod_run m rom Himg r1 _ _ S10 S14 S13 HA HB) as (r3 & M3 & A3 & B3 & K3).
      destruct (comb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      + eapply msteps_trans; [exact M3 | exact M4].
      + rewrite V4. replace (n + Z.to_nat 0)%nat with n by lia. reflexivity.
      + kp_chain.
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x17628 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 AMREF /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n)
                         /\ getr r 12 = Z_to_bv 64 rest
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepb_ft F_17470 D_17470 ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S15 & S12 & S14 & S13 & K1).
      destruct (tail8_run r1 ab q n rest S10 S15 S12 S14 S13 ltac:(lia) Hq Hfit Hab1 Hab2 Hn) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
  Qed.

  Lemma short_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 < 16 -> len0 <> 1 ->
    exists r, msteps RSEGS (mkst regs (0x17358 : word) m rom) (mkst r (0x173d0 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H16 H1.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    rewrite <- (adler_short_exit a PL) by (rewrite Zlen_bytes_at; lia). cbv zeta.
    pose proof (short_a_range (lo16 a) (hi16 a) PL Hlo (bytes_at_bytes _ _ _ _) ltac:(rewrite Zlen_bytes_at; lia)) as HA.
    pose proof (sums_range64 (lo16 a) (hi16 a) PL Hlo Hhi (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [_ HB].
    set (ab := (lo16 a, hi16 a)) in *.
    destruct (Z.eq_dec len0 0) as [Hz | Hnz].
    -
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17380 : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab PL))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab PL)) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepz F_171a4 D_171a4.
          stepb_ft F_171a8 D_171a8 ltac:(condZ).
          stepb_tk F_171ac D_171ac ltac:(condZ).
          apply mst_refl.
        - rewrite Hz. change (Z.to_nat 0) with 0%nat. rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (smod_run m rom Himg r1 _ _ S14 S13 ltac:(lia) HB) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x17368 : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                         /\ getr r 12 = Z_to_bv 64 (adr0 + Z.of_nat 0 + Z.of_nat (S (Z.to_nat (len0 - 1))))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepz F_171a4 D_171a4.
          stepb_ft F_171a8 D_171a8 ltac:(condZ).
          stepb_ft F_171ac D_171ac ltac:(condZ).
          stepz F_171b0 D_171b0.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (sb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (len0 - 1)) r1 ab adr0 0 S11 S12 S14 S13 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & K2).
      replace (0 + S (Z.to_nat (len0 - 1)))%nat with (Z.to_nat len0) in A2, B2 by lia.
      destruct (smod_run m rom Himg r2 _ _ A2 B2 ltac:(lia) HB) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + exact V3.
      + kp_chain.
  Qed.

  Lemma mid_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    16 <= len0 < NMAX ->
    exists r, msteps RSEGS (mkst regs (0x17358 : word) m rom) (mkst r (0x17690 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    assert (Hnil : PL <> []).
    { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
    rewrite <- (adler_long_exit_cons a PL PL); cycle 1.
    { rewrite Zlen_bytes_at. lia. }
    { rewrite Zlen_bytes_at. replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
      reflexivity. }
    { exact Hnil. }
    cbv zeta. rewrite Zlen_bytes_at.
    replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
    change (Z.to_nat 0) with 0%nat. rewrite adler_blocks_0.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 16 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 16) by (apply Z.div_le_lower_bound; lia).
    set (k := Z.to_nat (len0 / 16 - 1)).
    assert (Hk : Z.of_nat (S k) = len0 / 16) by (subst k; lia).
    assert (Hsh : Z.shiftr len0 4 < 347).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    assert (Hsh0 : 0 <= Z.shiftr len0 4) by (apply Z.shiftr_nonneg; lia).
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x17558 : word) m rom)
             (fun r => getr r 15 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0)))
                       /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + len0 mod 16)
                       /\ getr r 11 = Z_to_bv 64 15
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_171a4 D_171a4.
        stepb_tk F_171a8 D_171a8 ltac:(condZ).
        stepi F_17230 D_17230; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_17234 D_17234.
        step_auipc F_17238 D_17238.
        stepb_tk F_1723c D_1723c ltac:(condZ).
        stepz F_1739c D_1739c.
        stepz F_173a0 D_173a0.
        apply mst_refl.
      - rewrite adler_fold_bytes_0. subst ab. unfold AMREF. post. }
    cbv beta. intros r1 (S15 & S14 & S13 & S12 & S11 & S10 & K1).
    destruct (d16_loop m rom adr0 len0 Hrd Hnw Ha0 k r1 ab adr0 0 (len0 mod 16) S15 S14 S13 S12 S11
                ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & N2 & E2 & K2).
    destruct (tail_run r2 ab adr0 (0 + 16 * S k) (len0 mod 16) ltac:(kept K2 S10 (10%bv : reg))
                ltac:(rewrite C2; zbv) N2 A2 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(unfold NMAX; lia))
      as (r3 & M3 & V3 & K3).
    exists r3. split; [|split].
    - eapply msteps_trans; [exact M2 | exact M3].
    - rewrite V3. replace (0 + 16 * S k + Z.to_nat (len0 mod 16))%nat with (Z.to_nat len0) by lia. reflexivity.
    - kp_chain.
  Qed.

  Lemma long_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    NMAX <= len0 ->
    exists r, msteps RSEGS (mkst regs (0x17358 : word) m rom) (mkst r (0x17690 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 5552 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 5552 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 5552) by (apply Z.div_le_lower_bound; lia).
    set (nb := len0 / 5552) in *.
    set (c := Z.to_nat (nb - 1)).
    assert (Hc : Z.of_nat (S c) = nb) by (subst c; lia).
    assert (Hsh : 347 <= Z.shiftr len0 4).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
    assert (Hsh2 : Z.shiftr len0 4 < two64).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    assert (Hnbl : Zlen PL / NMAX = nb) by (rewrite Zlen_bytes_at; unfold NMAX; subst nb; f_equal; lia).
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x1741c : word) m rom)
             (fun r => getr r 11 = Z_to_bv 64 adr0 /\ getr r 5 = Z_to_bv 64 5552 /\ getr r 6 = Z_to_bv 64 NEG5552
                       /\ getr r 17 = Z_to_bv 64 AMAGICv /\ getr r 7 = Z_to_bv 64 65521 /\ getr r 28 = Z_to_bv 64 346
                       /\ getr r 16 = Z_to_bv 64 (Z.of_nat 0) /\ getr r 15 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat 0)
                       /\ getr r 12 = Z_to_bv 64 len0
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks 0 ab PL))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks 0 ab PL))
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_171a4 D_171a4.
        stepb_tk F_171a8 D_171a8 ltac:(condZ).
        stepi F_17230 D_17230; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_17234 D_17234.
        step_auipc F_17238 D_17238.
        stepb_ft F_1723c D_1723c ltac:(condZ).
        stepz F_17240 D_17240. stepz F_17244 D_17244. stepz F_17248 D_17248.
        ld_amag F_1724c D_1724c.
        stepz F_17250 D_17250. stepz F_17254 D_17254. stepz F_17258 D_17258. stepz F_1725c D_1725c.
        stepz F_17260 D_17260. stepz F_17264 D_17264.
        apply mst_refl.
      - rewrite adler_blocks_0. subst ab. unfold AMREF, AMAGICv, NEG5552. post. }
    cbv beta. intros r1 (S11 & S5 & S6 & S17 & S7 & S28 & S16 & S15 & S12 & S14 & S13 & S10 & K1).
    destruct (blk_loop c r1 0 ab len0 S11 S5 S6 S17 S7 S28 S16 S15 S12 S14 S13
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(lia) ltac:(lia))
      as (r2 & M2 & A2 & B2 & C2 & N2 & I2 & K2).
    cbn [Nat.add] in A2, B2, C2, I2.
    assert (E10 : getr r2 10 = Z_to_bv 64 AMREF) by (kept K2 S10 (10%bv : reg)).
    set (ab1 := adler_blocks (S c) ab PL) in *.
    pose proof (adler_blocks_bound16 (S c) (lo16 a) (hi16 a) PL Hlo Hhi) as Hb16. fold ab ab1 in Hb16.
    destruct Hb16 as [Hb1 Hb2].
    set (p := adr0 + 5552 * Z.of_nat (S c)) in *.
    set (rem := len0 - 5552 * Z.of_nat (S c)) in *.
    assert (Hrem : 0 <= rem < 5552) by (subst rem; lia).
    assert (Hrest : skipn (Z.to_nat (NMAX * nb)) PL = BS p (Z.to_nat rem)).
    { rewrite <- Hc. rewrite (adler_rest_bytes RSEGS m adr0 (Z.to_nat len0) (S c)) by lia.
      subst p rem. f_equal. unfold NMAX. lia. }
    destruct (Z.eq_dec rem 0) as [Hz | Hnz].
    -
      rewrite <- (adler_long_exit_nil a PL); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl, Hrest, Hz. reflexivity. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x17688 : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst ab1) /\ getr r 13 = Z_to_bv 64 (snd ab1) /\ lkeeps KP r1 r)).
      { eexists. split.
        - eapply msteps_trans; [exact M2|].
          stepb_tk F_1738c D_1738c ltac:(condZ). apply mst_refl.
        - postK. }
      cbv beta. intros r3 (T14 & T13 & K3).
      destruct (comb_run m rom r3 _ _ T14 T13) as (r4 & M4 & V4 & K4).
      exists r4. split; [exact M4 | split; [exact V4 | kp_chain]].
    - rewrite <- (adler_long_exit_cons a PL (BS p (Z.to_nat rem))); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl. exact Hrest. }
      { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      destruct (Z.lt_ge_cases rem 16) as [Hsmall | Hbig].
      +
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x17628 : word) m rom)
                 (fun r => getr r 10 = Z_to_bv 64 AMREF /\ getr r 15 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 rem
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps KP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_1738c D_1738c ltac:(condZ).
            stepz F_17390 D_17390.
            stepb_ft F_17394 D_17394 ltac:(condZ).
            stepz F_17398 D_17398.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T10 & T15 & T12 & T14 & T13 & K3).
        destruct (tail8_run r3 ab1 p 0 rem T10 T15 T12 T14 T13 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r4 & M4 & V4 & K4).
        exists r4. split; [exact M4 | split; [rewrite V4; reflexivity | kp_chain]].
      +
        pose proof (Z.div_mod rem 16 ltac:(lia)) as Hdm2. pose proof (Z.mod_pos_bound rem 16 ltac:(lia)) as Hmb2.
        assert (Hq2 : 1 <= rem / 16) by (apply Z.div_le_lower_bound; lia).
        set (k := Z.to_nat (rem / 16 - 1)).
        assert (Hk : Z.of_nat (S k) = rem / 16) by (subst k; lia).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x17558 : word) m rom)
                 (fun r => getr r 15 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0)))
                           /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rem mod 16)
                           /\ getr r 11 = Z_to_bv 64 15
                           /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_1738c D_1738c ltac:(condZ).
            stepz F_17390 D_17390.
            stepb_tk F_17394 D_17394 ltac:(condZ).
            stepz F_173a0 D_173a0.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T15 & T14 & T13 & T12 & T11 & T10 & K3).
        destruct (d16_loop m rom adr0 len0 Hrd Hnw Ha0 k r3 ab1 p 0 (rem mod 16) T15 T14 T13 T12 T11
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (r4 & M4 & A4 & B4 & C4 & N4 & E4 & K4).
        destruct (tail_run r4 ab1 p (0 + 16 * S k) (rem mod 16) ltac:(kept K4 T10 (10%bv : reg))
                    ltac:(rewrite C4; zbv) N4 A4 B4 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r5 & M5 & V5 & K5).
        exists r5. split; [|split].
        * eapply msteps_trans; [exact M4 | exact M5].
        * rewrite V5. replace (0 + 16 * S k + Z.to_nat (rem mod 16))%nat with (Z.to_nat rem) by lia. reflexivity.
        * kp_chain.
  Qed.

  Theorem body_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 <> 1 ->
    exists r (pc' : word), msteps RSEGS (mkst regs (0x17358 : word) m rom) (mkst r pc' m rom)
      /\ (pc' = (0x173d0%bv : word) \/ pc' = (0x17690%bv : word))
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H1.
    destruct (Z.lt_ge_cases len0 16) as [Hs | Hl].
    - destruct (short_run regs a R11 R12 R14 R13 Hs H1) as (r & M & V & K).
      eexists r, _. split; [exact M|]. split; [left; reflexivity|]. split; assumption.
    - destruct (Z.lt_ge_cases len0 NMAX) as [Hm | Hb].
      + destruct (mid_run regs a R11 R12 R14 R13 ltac:(lia)) as (r & M & V & K).
        eexists r, _. split; [exact M|]. split; [right; reflexivity|]. split; assumption.
      + destruct (long_run regs a R11 R12 R14 R13 Hb) as (r & M & V & K).
        eexists r, _. split; [exact M|]. split; [right; reflexivity|]. split; assumption.
  Qed.
End ADLB.
End S7AdlerB.

Module S7Adler.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.
Import StoreOkAnd2More.Hoare.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.WalkTac.
Import StoreOkAnd2More.StoreOk.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.Frame.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.RefMemcpyLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.AgentLib.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndChecksumLemmas.SumWalkTac.
Import FuzzZAnd2More.FuzzLib.
Import FuzzZAnd2More.FuzzZ.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FuzzMem. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7AdlerBase.
Import S7_code_20000_20a30AndS7Adler_code.S7Adler_code.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7AdlerIface. Import
  FuzzZAnd2More.FuzzAdlerLib. Import S7AdlerAAnd2More.S7AdlerA.
Import S7AdlerAAnd2More.S7AdlerB.
Import LiaFast.
Import CkTables.
Import CkModel.
Import CkMathAdler.
Import CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 byte_at.

Definition W8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition M1 (m : word -> option byte) (usp : Z) (s0v s1v s2v : word) : word -> option byte :=
  wbytes (wbytes (wbytes m (Z_to_bv 64 (usp - 8)) (W8 s0v)) (Z_to_bv 64 (usp - 16)) (W8 s1v))
         (Z_to_bv 64 (usp - 24)) (W8 s2v).

Lemma lenW8' : forall v, length (W8 v) = 8%nat.
Proof. intros. apply lenW8. Qed.

Section FRAME.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
  Variables (m : word -> option byte) (usp : Z) (s0v s1v s2v : word).
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Himg : img_ok m.

  #[local] Abbreviation MM := (M1 m usp s0v s1v s2v).

  Lemma stk_slot : forall m' z, mem_grows m m' -> usp - 32 <= z -> z + 8 <= usp ->
    store_ok RSEGS m' (Z_to_bv 64 z) 8 = true.
  Proof.
    intros m' z Hg Hlo Hhi. eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub RSEGS m (Z_to_bv 64 (usp - 32)) _ 32 8);
      [ rewrite u64_lit by lia; change (Z.of_nat 32) with 32; lia | exact Hstk
      | rewrite !u64_lit by lia; lia | rewrite !u64_lit by lia; change (Z.of_nat 8) with 8; change (Z.of_nat 32) with 32; lia ].
  Qed.

  Lemma grows_w : forall m0 (a : word) bs, mem_grows m m0 -> mem_grows m (wbytes m0 a bs).
  Proof. intros. eapply mem_grows_trans; [eassumption | apply wbytes_grows]. Qed.

  Lemma frame_off_ro32 : RO_HI <= usp - 32 \/ usp <= RO_LO.
  Proof.
    destruct (store_ok_off_ro m (usp - 32) 32 Hstk ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                ltac:(change (Z.of_nat 32) with 32; lia) Himg); change (Z.of_nat 32) with 32 in *; lia.
  Qed.

  Lemma M1_img : img_ok MM.
  Proof.
    pose proof frame_off_ro32 as Hro. unfold M1.
    repeat (apply img_ok_wbytes; [| rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; unfold RO_LO, RO_HI in *; lia
                                  | rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia ]).
    exact Himg.
  Qed.

  Lemma M1_frame : frame_mod m MM [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    unfold M1.
    assert (G : forall m0 z v, frame_mod m m0 [(Z_to_bv 64 (usp - 32), 32%Z)] -> usp - 32 <= z -> z + 8 <= usp ->
                 frame_mod m (wbytes m0 (Z_to_bv 64 z) (W8 v)) [(Z_to_bv 64 (usp - 32), 32%Z)]).
    { intros m0 z v Hf Hlo Hhi. eapply frame_mod_trans_same; [exact Hf|].
      eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia].
      intros a [Ha _]. split; [|exact I]. rewrite lenW8'. change (Z.of_nat 8) with 8.
      intros Hin. apply Ha. unfold in_rng in *. rewrite !u64_lit in * by lia. lia. }
    apply G; [apply G; [apply G; [apply frame_mod_refl| lia | lia] | lia | lia] | lia | lia].
  Qed.

  Lemma M1_bytes : forall adr n, 0 <= adr -> adr + Z.of_nat n <= usp - 32 ->
    bytes_at RSEGS MM adr n = bytes_at RSEGS m adr n.
  Proof.
    intros adr n Ha Hn. unfold M1.
    rewrite !bytes_at_wbytes; rewrite ?lenW8', ?u64_lit by lia; try (change (Z.of_nat 8) with 8); try lia.
    reflexivity.
  Qed.

  Lemma M1_readable : forall adr len,
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS MM (Z_to_bv 64 (adr + i)) 1 = Some [b]).
  Proof.
    intros adr len H i Hi. destruct (H i Hi) as [b Hb]. unfold M1.
    edestruct (rdn1_wbytes RSEGS) as [b1 Hb1]; [exact Hb|].
    edestruct (rdn1_wbytes RSEGS) as [b2 Hb2]; [exact Hb1|].
    edestruct (rdn1_wbytes RSEGS) as [b3 Hb3]; [exact Hb2|].
    exists b3. exact Hb3.
  Qed.

  Lemma M1_rd_s0 : rdn RSEGS MM (Z_to_bv 64 (usp - 8)) 8 = Some (W8 s0v).
  Proof.
    unfold M1. rewrite !rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s1 : rdn RSEGS MM (Z_to_bv 64 (usp - 16)) 8 = Some (W8 s1v).
  Proof.
    unfold M1. rewrite rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s2 : rdn RSEGS MM (Z_to_bv 64 (usp - 24)) 8 = Some (W8 s2v).
  Proof. unfold M1. apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia. Qed.
End FRAME.

Definition LPRO : list reg := [1; 3; 4; 5; 6; 7; 8; 9; 11; 12; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LEPI : list reg := [1; 3; 4; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Import U7Adler_general.S7Adler.
Section RUN.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 32.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv_general | lia | solve_ka ].

  Ltac sd_z := U7Adler_general.S7Adler.sd_z_with a.


  Lemma pro_run : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs (0x172e0 : word) m rom)
                           (mkst r (0x17358 : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof.
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_1712c D_1712c. rewrite (hi16_machine a) by lia.
      stepz F_17130 D_17130.
      stepz F_17134 D_17134.
      stepi F_17138 D_17138; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_1713c D_1713c ltac:(condZ).
      stepb_ft F_17190 D_17190 ltac:(condZ).
      stepz F_17194 D_17194.
      sd_z F_17198 D_17198 (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_1719c D_1719c (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_171a0 D_171a0 (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_short : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x173d0 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_1721c D_1721c s0v (usp - 8) E0.
      ld_z F_17220 D_17220 s1v (usp - 16) E1.
      ld_z F_17224 D_17224 s2v (usp - 24) E2.
      stepz F_17228 D_17228.
      stepret F_1722c D_1722c retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x17690 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_174dc D_174dc s0v (usp - 8) E0.
      ld_z F_174e0 D_174e0 s1v (usp - 16) E1.
      ld_z F_174e4 D_174e4 s2v (usp - 24) E2.
      stepz F_174e8 D_174e8.
      stepret F_174ec D_174ec retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Theorem adler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs (0x172e0 : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    intros regs R1 R2 R10 R11 R12.
    destruct (Z.eq_dec len 1) as [H1 | H1].
    -
      subst len.
      destruct (a1_run m rom adr 1 Hrd regs retw a Hret R1 R10 R11 R12 Ha ltac:(lia)) as (r & M & V & K).
      exists r, m. split; [exact M|]. split; [|split; [exact K | apply frame_mod_refl]].
      rewrite V. change (Z.to_nat 1) with 1%nat. reflexivity.
    - set (MM := M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)).
      pose proof (M1_img m usp (getr regs 8) (getr regs 9) (getr regs 18) Husp Hstk Himg) as HimgM.
      pose proof (M1_readable m usp (getr regs 8) (getr regs 9) (getr regs 18) adr len Hrd) as HrdM.
      assert (EB : bytes_at RSEGS MM adr (Z.to_nat len) = bytes_at RSEGS m adr (Z.to_nat len)).
      { destruct (Z.eq_dec len 0) as [-> | Hz]; [reflexivity|].
        apply (M1_bytes m usp); lia. }
      destruct (pro_run regs R2 R10 R11 R12 H1) as (r1 & M1' & S2 & S11 & S12 & S14 & S13 & K1).
      destruct (body_run MM rom adr len HimgM HrdM Hnw ltac:(lia) Hlen r1 a S11 S12 S14 S13 H1)
        as (r2 & pc' & M2 & Hpc & V2 & K2).
      assert (T1 : getr r2 1 = retw) by (rewrite (K2 (1%bv : reg)), (K1 (1%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R1).
      assert (T2 : getr r2 2 = Z_to_bv 64 (usp - 32)) by (rewrite (K2 (2%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S2).
      assert (EPI : exists r3, msteps RSEGS (mkst r2 pc' MM rom) (mkst r3 retw MM rom)
                 /\ getr r3 2 = Z_to_bv 64 usp /\ getr r3 8 = getr regs 8 /\ getr r3 9 = getr regs 9
                 /\ getr r3 18 = getr regs 18 /\ lkeeps LEPI r2 r3).
      { destruct Hpc as [-> | ->].
        - exact (epi_short r2 _ _ _ T1 T2).
        - exact (epi_long r2 _ _ _ T1 T2). }
      destruct EPI as (r3 & M3 & U2 & U8 & U9 & U18 & K3).
      exists r3, MM. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1'|]. eapply msteps_trans; [exact M2 | exact M3].
      + rewrite (K3 (10%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite V2, EB. reflexivity.
      + intros x Hx. cbv [callee_saved In] in Hx.
        repeat (destruct Hx as [<- | Hx];
          [ first [ rewrite U2, R2; reflexivity
                  | exact U8 | exact U9 | exact U18
                  | rewrite (K3 _), (K2 _), (K1 _) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); reflexivity ] |]).
        destruct Hx.
      + apply M1_frame; assumption.
  Qed.
End RUN.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem s7_adler32_z_null  : S7_adler32_z_null_stmt.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom retw R1 Hret R11 R12.
  eexists. split; [|split].
  - stepz F_1712c D_1712c.
    stepz F_17130 D_17130.
    stepz F_17134 D_17134.
    stepi F_17138 D_17138; znorm.
    stepb_tk F_1713c D_1713c ltac:(condZ).
    stepb_tk F_17190 D_17190 ltac:(condZ).
    stepret F_1718c D_1718c retw ltac:(rwR; reflexivity).
    apply mst_refl.
  - gres. reflexivity.
  - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma wrap_run  : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps RSEGS (mkst regs (0x176a4 : word) m rom) (mkst r (0x172e0 : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom v R12 Hv.
  eexists. split; [|split].
  - stepz F_174f0 D_174f0. stepz F_174f4 D_174f4. stepz F_174f8 D_174f8. apply mst_refl.
  - gres. change (2 ^ 32) with two32. reflexivity.
  - reflexivity.
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem s7_adler32  : S7_adler32_stmt.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  destruct (wrap_run regs m rom v R12 Hv) as (r0 & M0 & S12 & Er0).
  assert (Hlen : 0 <= len) by (subst len; apply Z.mod_pos_bound; lia).
  rewrite Hvl in S12.
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (adler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd r0
              ltac:(rewrite G by (intros E; discriminate E); exact R1)
              ltac:(rewrite G by (intros E; discriminate E); exact R2)
              ltac:(rewrite G by (intros E; discriminate E); exact R10)
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12)
    as (r & m' & M & V & K & Fm).
  exists r, m'. split; [|split; [exact V | split; [|exact Fm]]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem s7_adler32_null  : S7_adler32_null_stmt.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom retw R1 Hret R11 R12.
  destruct (wrap_run regs m rom 0 R12 ltac:(lia)) as (r0 & M0 & S12 & Er0).
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (s7_adler32_z_null r0 m rom retw ltac:(rewrite G by (intros E; discriminate E); exact R1) Hret
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12) as (r & M & V & K).
  exists r. split; [|split; [exact V|]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
End FXG.
End S7Adler.
