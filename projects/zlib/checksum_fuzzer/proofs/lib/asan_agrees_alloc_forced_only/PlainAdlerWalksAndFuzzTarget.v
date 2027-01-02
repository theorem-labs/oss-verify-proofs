(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group. Addresses of this build written as names of its symbol module,
   Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 28 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local; 1 Local redefinition of a
   tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 15 section lemmas;
   addresses written as names of Symbols.Plain; the proofs of crc32_combine (crc32_combine64 with crc32_combine_gen64,
   x2nmodp, multmodp and crc32_combine_op inlined) walked again at the plain image, the comb_run statement kept. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of
   zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 6 section lemmas;
   addresses written as names of Symbols.Plain; the proofs of crc32_combine_op
   walked again at the plain image, the cop_run statement kept. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 10 section lemmas;
   addresses written as names of Symbols.Plain; the proofs of crc32_combine_gen64 (x2nmodp and multmodp
   inlined) walked again at the plain image, the statements kept. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 33 section lemmas;
   addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 23 section lemmas;
   addresses of the plain image in a1_run written as Symbols.Plain names, its redefinition of zify's division flag made
   Local and its section tactic step_auipc renamed adl_auipc. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 8 section lemmas, its
   redefinition of zify's division flag made Local and its section tactic step_auipc renamed adl_auipc. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 20 section lemmas;
   addresses of the plain image in pro_run, adler32_z_run and wrap_run written as Symbols.Plain names and its
   redefinition of zify's division flag made Local. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 13 section lemmas;
   addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_convert_to_euclidean_division_equations_flag made
   Local; 1 Local redefinition of a tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: 10 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 16 comments are reworded in the modules S0Fuzz_comb (10),
   S0Fuzz_cop (1), S0Fuzz_gen (5); 6 comments are removed in the modules S0Fuzz_adlc (1), S0FuzzH1 (1), S0Fuzz_adlerA
   (1), S0Fuzz_adlerB (1), S0Fuzz_adler (1), S0Fuzz (1); a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0FuzzStmt.v,
   sha256 86aa238483ce76051a9ea3979e7120b5d62a9979d9fcbd52f339613560ce0337;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_adlc.v,
   sha256 960788c42dd3eb61142e9ccd28183543da44b2e0eac1500778bd4e3df0b27775;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_comb.v,
   sha256 7dc30fd9ea1df0138db1a340c46bda2ce2bd3f7bbcf3fa5c94a9668f66381a49;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_cop.v,
   sha256 9a57e8eac1554b6d6d8f15ae8b4635c9c6cec77e59f8114f0bdeb800fc766e61;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_gen.v,
   sha256 90ecf3005ec025cf966dbe8e1f8d45c5e6ea683a53a547a63f18ebb76c338534;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0FuzzH1.v,
   sha256 1ffe6b54a9cc10709fb317a997285d2da0f138adf50591837961effef9bf6492;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_adlerA.v,
   sha256 eaf439c4f5b08ac1ed20ea69947830bcb62b1d05d39fd381e8c244ac614604b7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_adlerB.v,
   sha256 74f5db8d9dd092dd7d659d469ed0586df008c37d162b3a117d150042b0d47cf9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_adler.v,
   sha256 00db7434bbacaa7d890e9f43069eed06443fea9d3f669282854c86c26846c6a8;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz.v,
   sha256 5d11925feb2e599dc95d860aaa8dd73c4aa02199b5f51e070df6a201f5bcbfa4. *)
(* 10 modules, each named after the file that it was; other files name them PlainAdlerWalksAndFuzzTarget.<module>.
   What they hold:
   - adler32 and adler32_z in the plain image: S0Fuzz_adlerA, S0Fuzz_adlerB, S0Fuzz_adler;
   - the walk of the fuzz target's body in the plain image: S0FuzzH1, S0Fuzz;
   - crc32's combine functions in the plain image: S0Fuzz_comb, S0Fuzz_cop, S0Fuzz_gen;
   - adler32_combine in the plain image: S0Fuzz_adlc;
   - the statement about the fuzz target's function LLVMFuzzerTestOneInput in the plain image: S0FuzzStmt. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia NArith.NArith Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require
  Src_zlib_checksum_fuzzer_repro.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOk Hoare WalkBasics LiaFast WalkBasicsAndTraceLemmas_StepTac
  WalkBasicsAndChecksumLemmas TraceLemmas_Files FuzzLib FuzzZ FuzzCk S0FuzzBase S0Fuzz_code S0FuzzIface S0Fuzz_code14
  FuzzMem FuzzAdlerLib S0Fuzz_crc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel CkMathAdler
  ChecksumModel CkMathCrc CkHarness CkWalk.

Module S0FuzzStmt.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasics.Frame
  WalkBasics.RefMemcpyLib.
Import LiaFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Section FXG. Context {fx : FPState}.

Definition S0_FZ_ENTRY : Z := Symbols.Plain.s_LLVMFuzzerTestOneInput.
Definition S0_FZ_FRAME : Z := 192.
Definition S0_RO_LO : Z := Symbols.Plain.s_crc_table.
Definition S0_RO_LEN : Z := 0x1494.

Definition s0_fuzz_stmt : Prop := forall regs mem rom (ret sp data : word) (n : Z),
  getr regs 1 = ret -> ret_ok ret -> getr regs 2 = sp ->
  getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
  (0 <= n)%Z ->
  (1 <= bv_unsigned data)%Z ->
  (bv_unsigned data + n < 2 ^ 64)%Z ->
  (192 <= bv_unsigned sp)%Z ->
  ((1 <= n <= 1048576)%Z -> forall i, (0 <= i < n)%Z ->
      exists b, rdn Src_zlib_checksum_fuzzer_repro.M.loaded_segments mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b]) ->
  store_ok Src_zlib_checksum_fuzzer_repro.M.loaded_segments mem (Z_to_bv 64 (bv_unsigned sp - 192)) 192 = true ->
  ((1 <= n <= 1048576)%Z -> (bv_unsigned data + n <= bv_unsigned sp - 192)%Z) ->
  (forall j, (0 <= j < 0x1494)%Z -> mem (Z_to_bv 64 (Symbols.Plain.s_crc_table + j)) = None) ->
  exists regs' mem',
    msteps Src_zlib_checksum_fuzzer_repro.M.loaded_segments (mkst regs (BV 64 Symbols.Plain.s_LLVMFuzzerTestOneInput :
      word) mem rom) (mkst regs' ret mem' rom)
    /\ keeps_cs regs regs'
    /\ getr regs' 10 = Z_to_bv 64 0
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 192), 192%Z)].
End FXG.
End S0FuzzStmt.

Module S0Fuzz_adlc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0FuzzBase S0Fuzz_code S0FuzzIface.
Import LiaFast.
Import CkTables CkModel CkMathAdler.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.


Definition NEGB : Z := 18446744073709486095.
Definition NEG2B : Z := 18446744073709420574.
Definition NEGB16 : Z := 18446744069415567360.

Section PURE.
  Variables (adler1 adler2 len2 : Z).

  Definition lo1 : Z := Z.land adler1 65535.
  Definition lo2 : Z := Z.land adler2 65535.
  Definition hi1 : Z := Z.shiftr (adler1 mod two32) 16.
  Definition hi2 : Z := Z.shiftr (adler2 mod two32) 16.
  Definition q0 : Z := len2 * AMAGIC / two64.
  Definition tq : Z := Z.shiftr (len2 - q0) 1 + q0.
  Definition qq : Z := Z.shiftr tq 15.
  Definition rem : Z := len2 - qq * 65521.
  Definition pr : Z := rem * lo1.
  Definition q2 : Z := Z.shiftr (pr * 2147975281) 47.
  Definition s2m : Z := pr - q2 * 65521.
  Definition S1 : Z := lo1 + lo2 + 65535 - 15.
  Definition S2 : Z := hi1 + hi2 + 65535 - rem + s2m - 14.
  Definition c1 : Z := if 65520 <? S1 then S1 - 65521 else S1.
  Definition f1 : Z := if 65520 <? c1 then c1 - 65521 else c1.
  Definition c2 : Z := if 131041 <? S2 then S2 - 131042 else S2.
  Definition f2 : Z := if 65520 <? c2 then c2 - 65521 else c2.
  Definition adlc_val : Z := Z.lor (f2 * 2 ^ 16) f1.

  Lemma lo1_range : 0 <= lo1 <= 65535.  Proof using adler1. ltac2:(PinC.pin_clear [@adler1]). unfold lo1. apply
    land_range. lia. Qed.
  Lemma lo2_range : 0 <= lo2 <= 65535.  Proof using adler2. ltac2:(PinC.pin_clear [@adler2]). unfold lo2. apply
    land_range. lia. Qed.
  Lemma hi1_range : 0 <= hi1 < 65536.
  Proof using adler1. ltac2:(PinC.pin_clear [@adler1]).
    unfold hi1. pose proof (mod32_range adler1).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.
  Lemma hi2_range : 0 <= hi2 < 65536.
  Proof using adler2. ltac2:(PinC.pin_clear [@adler2]).
    unfold hi2. pose proof (mod32_range adler2).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.

  Section HYPS.
  Hypothesis Ha1 : 0 <= adler1 < two64.
  Hypothesis Hn : 0 <= len2 < 9223372036854775808.

  Lemma qq_val : qq = len2 / BASE.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]).
    clear Ha1. unfold qq, tq, q0. change two64 with (2 ^ 64). apply adler_magic_div. lia.
  Qed.

  Lemma rem_val : rem = len2 mod BASE.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]). clear Ha1. unfold rem. rewrite qq_val. change 65521
    with BASE. apply mod_BASE_sub. Qed.

  Lemma rem_range : 0 <= rem < 65521.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]). clear Ha1. rewrite rem_val. apply Z.mod_pos_bound.
    unfold BASE. lia. Qed.

  Lemma pr_range : 0 <= pr < 65521 * 65536.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn; @Ha1]). unfold pr. pose proof rem_range. pose
    proof lo1_range. clear Ha1 Hn. nia. Qed.

  Lemma q2_val : q2 = pr / BASE.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). unfold q2. change 2147975281 with AMAGIC2.
    apply adler_magic2_div. pose proof pr_range. lia. Qed.

  Lemma s2m_val : s2m = pr mod BASE.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). unfold s2m. rewrite q2_val. change 65521
    with BASE. apply mod_BASE_sub. Qed.

  Lemma s2m_range : 0 <= s2m < 65521.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). rewrite s2m_val. apply Z.mod_pos_bound.
    unfold BASE. lia. Qed.

  Lemma q0_le : 0 <= q0 <= len2.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]).
    clear Ha1. unfold q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma tq_range : 0 <= tq < two64.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]).
    clear Ha1. unfold tq, q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma qq_range : 0 <= qq <= len2 /\ 0 <= qq * 65521 <= len2.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn; @Ha1]).
    clear Ha1. rewrite qq_val. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R. unfold BASE in *. lia.
  Qed.
  Lemma prA_range : 0 <= pr * 2147975281 < two64.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn; @Ha1]). pose proof pr_range. clear Ha1 Hn.
    nia. Qed.
  Lemma q2_range : 0 <= q2 * 65521 <= pr.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]).
    rewrite q2_val. pose proof pr_range. unfold BASE.
    split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia | lia] |].
    rewrite Z.mul_comm. apply Z.mul_div_le. lia.
  Qed.

  Lemma hi_land : forall a, 0 <= a -> Z.shiftr (a mod two32) 16 = Z.land (Z.shiftr a 16) 65535.
  Proof using . ltac2:(PinC.pin_clear []).
    intros a Ha. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    rewrite !Z.shiftr_div_pow2 by lia. change two32 with (2 ^ 16 * 2 ^ 16).
    rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (a mod 2 ^ 16)) by (apply Z.mod_pos_bound; lia). lia.
  Qed.

  Lemma csub_if : forall x, csub x = (if 65520 <? x then x - 65521 else x).
  Proof using . ltac2:(PinC.pin_clear []). intros x. unfold csub, BASE. destruct (Z.leb_spec 65521 x), (Z.ltb_spec 65520
    x); lia. Qed.

  Lemma csub2_if : forall x, (if 2 * BASE <=? x then x - 2 * BASE else x) = (if 131041 <? x then x - 131042 else x).
  Proof using . ltac2:(PinC.pin_clear []). intros x. unfold BASE. destruct (Z.leb_spec (2 * 65521) x), (Z.ltb_spec
    131041 x); lia. Qed.

  Theorem adlc_val_model : 0 <= adler2 -> adlc_val = adler32_combine_model adler1 adler2 len2.
  Proof using adler1 adler2 len2 Ha1 Hn. ltac2:(PinC.pin_clear [@adler1; @adler2; @len2; @Ha1; @Hn; @Ha2]).
    intros Ha2.
    unfold adler32_combine_model.
    destruct (Z.ltb_spec len2 0); [lia|].
    cbv zeta. rewrite <- rem_val.
    rewrite <- (hi_land adler1), <- (hi_land adler2) by lia.
    change (Z.land adler1 65535) with lo1. change (Z.land adler2 65535) with lo2.
    change (Z.shiftr (adler1 mod two32) 16) with hi1. change (Z.shiftr (adler2 mod two32) 16) with hi2.
    change (rem * lo1) with pr. rewrite <- s2m_val.
    rewrite !csub_if, csub2_if.
    unfold adlc_val, adler_comb, f1, c1, f2, c2, S1, S2.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm. unfold BASE.
    replace (lo1 + (lo2 + 65521 - 1)) with (lo1 + lo2 + 65535 - 15) by lia.
    replace (s2m + (hi1 + hi2 + 65521 - rem)) with (hi1 + hi2 + 65535 - rem + s2m - 14) by lia.
    reflexivity.
  Qed.
  End HYPS.
End PURE.

Lemma zv_add_wrap : forall X L k, (L + k) mod two64 = 0 -> Z_to_bv 64 (X + L) = Z_to_bv 64 (X - k).
Proof using . ltac2:(PinC.pin_clear []).
  intros X L k H. apply zv_eq. replace (X + L) with ((X - k) + (L + k)) by lia.
  rewrite Z.add_mod, H, Z.add_0_r, Z.mod_mod by lia. reflexivity.
Qed.

Lemma csel_lemma : forall C (c : bool) L k, (L + k) mod two64 = 0 ->
  Z_to_bv 64 (C + Z.land (0 - (if c then 1 else 0)) L) = Z_to_bv 64 (if c then C - k else C).
Proof using . ltac2:(PinC.pin_clear []).
  intros C c L k H. destruct c.
  - change (0 - 1) with (-1). rewrite Z.land_m1_l. apply zv_add_wrap. exact H.
  - change (0 - 0) with 0. rewrite Z.land_0_l, Z.add_0_r. reflexivity.
Qed.

Section ADLC.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | solve_cs ].
  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  Ltac addr_fold := match goal with |- rdn _ _ (Z_to_bv 64 ?e) _ = _ => let v := eval cbv in e in change e with v end.

  Lemma adlc_A : forall regs (a1 a2 n : Z),
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 n ->
    0 <= a1 < two64 -> 0 <= a2 < two64 -> 0 <= n < 9223372036854775808 ->
    exists r, msteps RSEGS (mkst regs (0x151e4 : word) m rom) (mkst r (0x15224 : word) m rom)
      /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 10 = Z_to_bv 64 (q0 n)
      /\ getr r 14 = Z_to_bv 64 65536
      /\ getr r 15 = Z_to_bv 64 268496896
      /\ getr r 16 = Z_to_bv 64 (hi1 a1 + hi2 a2 + 65535)
      /\ getr r 17 = Z_to_bv 64 (lo1 a1 + lo2 a2 + 65535)
      /\ getr r 5 = Z_to_bv 64 18446744073709486080
      /\ getr r 6 = Z_to_bv 64 (lo1 a1)
      /\ getr r 1 = getr regs 1
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg; @n; @Ha1; @Ha2; @Hn]).
    intros regs a1 a2 n R10 R11 R12 Ha1 Ha2 Hn.
    assert (HM : 0 <= AMAGIC < two64) by (unfold AMAGIC; lia).
    eexists. split.
    - stepb_ft F_15138 D_15138 ltac:(rwR; apply zc_lts_0_false; lia).
      stepz F_1513c D_1513c. fix_auipc. stepz F_15140 D_15140. stepz F_15144 D_15144.
      stepz F_15148 D_15148. stepz F_1514c D_1514c. stepz F_15150 D_15150.
      chain_step;
      [ reflexivity
      | eapply step_ld with (v := Z_to_bv 64 AMAGIC);
        [ exact F_15154 | reflexivity | exact D_15154
        | gres; imm_norm; rewrite zv_addi; addr_fold; apply rd_amag; exact Himg
        | apply amag_bs_v ]
      | step_simpl; gres ].
      stepz F_15158 D_15158. stepz F_1515c D_1515c. stepz F_15160 D_15160. stepz F_15164 D_15164.
      stepz F_15168 D_15168. stepz F_1516c D_1516c. stepz F_15170 D_15170.
      stepi F_15174 D_15174; znorm. zval (n * AMAGIC / two64) ltac:(apply zv_mulhu; lia).
      apply mst_refl.
    - unfold q0, hi1, hi2, lo1, lo2. post.
  Qed.

  Section ARGS.
    Variables (av1 av2 n : Z).
    Hypothesis Ha1 : 0 <= av1 < two64.
    Hypothesis Ha2 : 0 <= av2 < two64.
    Hypothesis Hn : 0 <= n < 9223372036854775808.

    Lemma adlc_B : forall regs,
      getr regs 12 = Z_to_bv 64 n -> getr regs 10 = Z_to_bv 64 (q0 n) -> getr regs 14 = Z_to_bv 64 65536 ->
      getr regs 15 = Z_to_bv 64 268496896 -> getr regs 16 = Z_to_bv 64 (hi1 av1 + hi2 av2 + 65535) ->
      getr regs 17 = Z_to_bv 64 (lo1 av1 + lo2 av2 + 65535) -> getr regs 5 = Z_to_bv 64 18446744073709486080 ->
      getr regs 6 = Z_to_bv 64 (lo1 av1) ->
      exists r, msteps RSEGS (mkst regs (0x15224 : word) m rom) (mkst r (0x1527c : word) m rom)
        /\ getr r 10 = Z_to_bv 64 65520
        /\ getr r 13 = Z_to_bv 64 (S1 av1 av2)
        /\ getr r 11 = Z_to_bv 64 (S2 av1 av2 n)
        /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof using fx m rom av1 av2 n Hn. ltac2:(PinC.pin_clear [@fx; @m; @rom; @av1; @av2; @n; @Hn]).
      intros regs R12 R10 R14 R15 R16 R17 R5 R6.
      pose proof (q0_le n Hn) as Hq0. pose proof (tq_range n Hn) as Htq. pose proof (qq_range n Hn) as Hqq.
      pose proof (prA_range av1 n Hn) as HprA. pose proof (q2_range av1 n Hn) as Hq2.
      pose proof (pr_range av1 n Hn) as Hpr. pose proof (s2m_range av1 n Hn) as Hs2m.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2. pose proof (rem_range n Hn) as Hrem.
      eexists. split.
      - stepz F_15178 D_15178.
        stepi F_1517c D_1517c; znorm. zval (Z.shiftr (n - q0 n) 1) ltac:(apply zv_srli; lia).
        stepz F_15180 D_15180. change (Z.shiftr (n - q0 n) 1 + q0 n) with (tq n).
        stepz F_15184 D_15184. stepz F_15188 D_15188. stepz F_1518c D_1518c. stepz F_15190 D_15190.
        stepz F_15194 D_15194.
        stepi F_15198 D_15198; znorm. zval (Z.shiftr (tq n) 15) ltac:(apply zv_srli; lia).
        change (Z.shiftr (tq n) 15) with (qq n).
        stepz F_1519c D_1519c. stepz F_151a0 D_151a0. change (n - qq n * 65521) with (rem n).
        stepz F_151a4 D_151a4. change (rem n * lo1 av1) with (pr av1 n).
        stepz F_151a8 D_151a8. stepz F_151ac D_151ac.
        stepi F_151b0 D_151b0; znorm. zval (Z.shiftr (pr av1 n * 2147975281) 47) ltac:(apply zv_srli; lia).
        change (Z.shiftr (pr av1 n * 2147975281) 47) with (q2 av1 n).
        stepz F_151b4 D_151b4. stepz F_151b8 D_151b8.
        change (pr av1 n - q2 av1 n * 65521) with (s2m av1 n).
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)), sx32_small by lia; reflexivity).
        stepz F_151bc D_151bc. stepz F_151c0 D_151c0.
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)) by lia; reflexivity).
        stepz F_151c4 D_151c4. stepz F_151c8 D_151c8. stepz F_151cc D_151cc.
        apply mst_refl.
      - unfold S1, S2, NEGB. post.
    Qed.

    Lemma adlc_C : forall regs (S1v : Z),
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 S1v -> getr regs 12 = Z_to_bv 64 NEGB ->
      65520 <= S1v < two32 ->
      exists r, msteps RSEGS (mkst regs (0x1527c : word) m rom) (mkst r (0x15298 : word) m rom)
        /\ getr r 13 = Z_to_bv 64 (if 65520 <? S1v then S1v - 65521 else S1v)
        /\ getr r 10 = Z_to_bv 64 65520 /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 11 = getr regs 11 /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
      intros regs S1v R10 R13 R12 HS1.
      destruct (Z.ltb_spec 65520 S1v).
      - eexists. split; [|split].
        + stepb_tk F_151d0 D_151d0 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_151e8 D_151e8.
          apply mst_refl.
        + gres. unfold NEGB. apply zv_add_wrap. reflexivity.
        + post.
      - eexists. split; [|split].
        + stepb_ft F_151d0 D_151d0 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_151d4 D_151d4. stepz F_151d8 D_151d8.
          apply mst_refl.
        + gres. f_equal. lia.
        + post.
    Qed.

    Lemma adlc_D : forall regs (C1 S2v : Z),
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 C1 -> getr regs 11 = Z_to_bv 64 S2v ->
      getr regs 12 = Z_to_bv 64 NEGB ->
      0 <= C1 < two32 -> 0 <= S2v < two32 ->
      exists r, msteps RSEGS (mkst regs (0x15298 : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64
             (Z.lor ((let c2 := if 131041 <? S2v then S2v - 131042 else S2v in
                      if 65520 <? c2 then c2 - 65521 else c2) * 2 ^ 16)
                    (if 65520 <? C1 then C1 - 65521 else C1))
        /\ keeps_cs regs r.
    Proof using fx m rom retw Hret. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
      intros regs C1 S2v R1 R10 R13 R11 R12 HC1 HS2.
      remember (if 65520 <? C1 then C1 - 65521 else C1) as F1 eqn:HF1d.
      remember (if 131041 <? S2v then S2v - 131042 else S2v) as C2 eqn:HC2d.
      cbv zeta.
      remember (if 65520 <? C2 then C2 - 65521 else C2) as F2 eqn:HF2d.
      assert (HC2 : 0 <= C2 < two32) by (rewrite HC2d; destruct (Z.ltb_spec 131041 S2v); lia).
      eexists. split; [|split].
      - stepi F_151ec D_151ec; znorm. zval (if 65520 <? C1 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_151f0 D_151f0. stepz F_151f4 D_151f4. stepz F_151f8 D_151f8.
        stepz F_151fc D_151fc. zval F1 ltac:(rewrite HF1d; apply csel_lemma; reflexivity).
        stepz F_15200 D_15200. stepz F_15204 D_15204. stepz F_15208 D_15208.
        stepi F_1520c D_1520c; znorm. zval (if 131041 <? S2v then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_15210 D_15210. stepz F_15214 D_15214. stepz F_15218 D_15218.
        stepz F_1521c D_1521c. zval C2 ltac:(rewrite HC2d; apply csel_lemma; reflexivity).
        stepi F_15220 D_15220; znorm. zval (if 65520 <? C2 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_15224 D_15224. stepz F_15228 D_15228. stepz F_1522c D_1522c. stepz F_15230 D_15230.
        stepz F_15234 D_15234.
        zval (F2 * 2 ^ 16) ltac:(rewrite (csel_lemma _ _ _ (65521 * 2 ^ 16)) by reflexivity;
                                 rewrite HF2d; destruct (65520 <? C2); f_equal; lia).
        stepz F_15238 D_15238.
        stepret F_1523c D_1523c retw ltac:(rwR; reflexivity).
        apply mst_refl.
      - gres. reflexivity.
      - solve_cs.
    Qed.

    Theorem adlc_run : forall regs,
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 av1 -> getr regs 11 = Z_to_bv 64 av2 -> getr regs 12 = Z_to_bv 64 n ->
      exists r, msteps RSEGS (mkst regs (0x151e4 : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64 (adler32_combine_model av1 av2 n)
        /\ keeps_cs regs r.
    Proof using fx m rom retw Hret Himg av1 av2 n Ha1 Ha2 Hn. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg;
      @av1; @av2; @n; @Ha1; @Ha2; @Hn]).
      intros regs R1 R10 R11 R12.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2.
      pose proof (rem_range n Hn) as Hrem. pose proof (s2m_range av1 n Hn) as Hs2m.
      destruct (adlc_A regs av1 av2 n R10 R11 R12 Ha1 Ha2 Hn) as (r1 & M1 & A12 & A10 & A14 & A15 & A16 & A17 & A5 & A6 & A1 & K1).
      destruct (adlc_B r1 A12 A10 A14 A15 A16 A17 A5 A6) as (r2 & M2 & B10 & B13 & B11 & B12 & B1 & K2).
      destruct (adlc_C r2 (S1 av1 av2) B10 B13 B12 ltac:(unfold S1; lia)) as (r3 & M3 & C13 & C10 & C12 & C11 & C1 & K3).
      rewrite B11 in C11.
      assert (HC1 : 0 <= (if 65520 <? S1 av1 av2 then S1 av1 av2 - 65521 else S1 av1 av2) < two32).
      { unfold S1. destruct (Z.ltb_spec 65520 (lo1 av1 + lo2 av2 + 65535 - 15)); lia. }
      rewrite A1, R1 in B1. rewrite B1 in C1.
      destruct (adlc_D r3 _ (S2 av1 av2 n) C1 C10 C13 C11 C12 HC1 ltac:(unfold S2; lia)) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
        eapply msteps_trans; [exact M3 | exact M4].
      - rewrite V4. rewrite <- (adlc_val_model av1 av2 n Ha1 Hn) by lia. reflexivity.
      - eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2|].
        eapply keeps_cs_trans; [exact K3 | exact K4].
    Qed.
  End ARGS.
End ADLC.

Theorem s0_adler32_combine : S0_adler32_combine_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @len2; @Hret; @Ha1; @Ha2; @Hn; @Himg]).
  intros regs m rom retw a1 a2 len2 R1 Hret R10 R11 R12 Ha1 Ha2 Hn Himg.
  exact (adlc_run m rom retw Hret Himg a1 a2 len2 Ha1 Ha2 Hn regs R1 R10 R11 R12).
Qed.
End FXG.
End S0Fuzz_adlc.

Module S0Fuzz_comb.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0FuzzBase S0FuzzIface.
Import S0Fuzz_code14.
Import LiaFast.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Definition X2NTc : Z := 72020.   (* x2n_table, 0x11954 *)

(* x2nmodp never returns 0 *)
Lemma xp_0 : xp 0 = X0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma x2n_loop_xp : forall f n k e, 0 <= k -> exists e', x2n_loop f n k (xp e) = xp e'.
Proof using . ltac2:(PinC.pin_clear []).
  induction f as [|f IH]; intros n k e Hk; cbn [x2n_loop].
  - exists e. reflexivity.
  - destruct (n =? 0); [exists e; reflexivity|].
    destruct (Z.odd n).
    + pose proof (Z.mod_pos_bound k 32 ltac:(lia)) as Hm.
      replace (k mod 32) with (Z.of_nat (Z.to_nat (k mod 32))) by lia.
      rewrite x2n_xp by lia. rewrite multmodp_xp_xp. apply IH. lia.
    + apply IH. lia.
Qed.

Lemma x2nmodp_nz_any : forall n k, 0 <= k -> x2nmodp n k mod 2 ^ 32 <> 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros n k Hk. unfold x2nmodp. rewrite <- xp_0.
  destruct (x2n_loop_xp 64 n k 0 Hk) as [e' ->].
  pose proof (xp_range e'). pose proof (xp_nz e'). rewrite Z.mod_small by lia. lia.
Qed.

(* helpers for the walk of crc32_combine *)
Lemma bstep14c : forall b, Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY) = bstep b.
Proof using . ltac2:(PinC.pin_clear []).
  intros b. unfold bstep. destruct (Z.odd b).
  - replace (Z.land ONES64 POLY) with POLY by reflexivity. reflexivity.
  - rewrite Z.land_0_l, Z.lxor_0_r. reflexivity.
Qed.

Lemma bstep14c_range : forall b, 0 <= b < two32 -> 0 <= bstep b < two32.
Proof using . ltac2:(PinC.pin_clear []).
  intros b Hb. unfold bstep.
  assert (Hs : 0 <= Z.shiftr b 1 < two32).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; lia| lia]. }
  destruct (Z.odd b); [| exact Hs].
  apply (lxor_range _ _ 32); [lia| exact Hs| unfold POLY; change two32 with (2 ^ 32) in *; lia].
Qed.

Lemma lxor14c_range : forall p b, 0 <= p < two32 -> 0 <= b < two32 -> 0 <= Z.lxor p b < two32.
Proof using . ltac2:(PinC.pin_clear []).
  intros p b Hp Hb. pose proof (lxor_range p b 32 ltac:(lia) ltac:(change (2 ^ 32) with two32; lia)
                                  ltac:(change (2 ^ 32) with two32; lia)) as H.
  change (2 ^ 32) with two32 in H. exact H.
Qed.

(* the 1.4 inlined multmodp tests the low bits with (m + 0xffffffff) & x, x zero-extended *)
Lemma land_mM32 : forall mreg j x, 0 <= j <= 31 -> mreg = 2 ^ j -> 0 <= x < two32 ->
  Z.land (mreg + M32) x = x mod 2 ^ j.
Proof using . ltac2:(PinC.pin_clear []).
  intros mreg j x Hj -> Hx. pose proof (Z.pow_pos_nonneg 2 j ltac:(lia) ltac:(lia)) as Hp.
  assert (Hp31 : 2 ^ j <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia). change (2 ^ 31) with 2147483648 in Hp31.
  pose proof (land_range (2 ^ j + M32) x ltac:(lia)) as Hr.
  rewrite <- (Z.mod_small (Z.land (2 ^ j + M32) x) two32) by lia.
  rewrite <- land_mod32. rewrite (Z.mod_small x two32) by lia.
  replace ((2 ^ j + M32) mod two32) with (2 ^ j - 1).
  - apply land_ones_l. lia.
  - unfold M32. replace (2 ^ j + 4294967295) with ((2 ^ j - 1) + 1 * two32) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.


Section COMB.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | lia | solve_cs ].

  (* the x2nmodp multmodp shift block: t3 >>= 1; t4 := bstep t4 *)
  Lemma comb_shift : forall regs (b mreg : Z),
    getr regs 28 = Z_to_bv 64 mreg -> getr regs 29 = Z_to_bv 64 b -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps RSEGS (mkst regs (0x14d8c : word) m rom) (mkst r (0x14da4 : word) m rom)
      /\ getr r 28 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 29 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6 /\ getr r 7 = getr regs 7
      /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 16 = getr regs 16
      /\ getr r 17 = getr regs 17
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R28 R29 R15 Hm Hb.
    eexists. split.
    - stepz NF_14d2c ND_14d2c. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14d30 ND_14d30.
      stepz NF_14d34 ND_14d34.
      stepz NF_14d38 ND_14d38. rewrite (zv_srli b 1 Hb).
      stepz NF_14d3c ND_14d3c.
      stepz NF_14d40 ND_14d40.
      apply mst_refl.
    - post.
  Qed.

  (* the x2nmodp multmodp loop from its test (0x14da4) to the latch (0x14d58); acc in a6 *)
  Lemma comb_mm : forall (i : nat) regs (x b p mreg : Z),
    getr regs 7 = Z_to_bv 64 x -> getr regs 28 = Z_to_bv 64 mreg -> getr regs 29 = Z_to_bv 64 b ->
    getr regs 16 = Z_to_bv 64 p -> getr regs 15 = Z_to_bv 64 POLY -> getr regs 13 = Z_to_bv 64 M32 ->
    (i <= 31)%nat -> 0 <= x < two32 -> x mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps RSEGS (mkst regs (0x14da4 : word) m rom) (mkst r (0x14d58 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (mm_loop i x b p)
      /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
      /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = Z_to_bv 64 M32 /\ getr r 14 = getr regs 14 /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 17 = getr regs 17
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    induction i as [|i IH]; intros regs x b p mreg R7 R28 R29 R16 R15 R13 Hi Hx Hxnz Hb Hp Hmi.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hxnz. change (Z.of_nat 0) with 0 in Hmi.
      assert (Ht : Z.testbit x 0 = true).
      { rewrite Z.bit0_odd. change (2 ^ 1) with 2 in Hxnz. rewrite Zmod_odd in Hxnz.
        destruct (Z.odd x); [reflexivity | exfalso; apply Hxnz; reflexivity]. }
      assert (E1 : Z.land mreg x = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
      assert (E2 : Z.land (mreg + M32) x = 0).
      { rewrite (land_mM32 mreg 0 x ltac:(lia) Hmi Hx). apply Z.mod_1_r. }
      assert (Hmr : 0 <= mreg < two64) by (rewrite Hmi; cbn; lia).
      pose proof (lxor14c_range p b Hp Hb) as Hpb.
      eexists. split; [|split].
      + stepz NF_14d44 ND_14d44.
        stepb_ft NF_14d48 ND_14d48 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; rewrite Hmi; cbn; lia).
        stepz NF_14d4c ND_14d4c.
        stepz NF_14d50 ND_14d50.
        stepz NF_14d54 ND_14d54.
        stepb_ft NF_14d58 ND_14d58 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
        stepz NF_14d5c ND_14d5c.
        apply mst_refl.
      + gres. rewrite (mm_loop_exit 0 x b p Ht) by (change (2 ^ Z.of_nat 0) with 1; apply Z.mod_1_r).
        reflexivity.
      + post.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat i) ltac:(lia) ltac:(lia)) as Hp2.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      assert (Hp31 : 2 ^ Z.of_nat j <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 31) with 2147483648 in Hp31.
      pose proof (Z.mod_pos_bound x (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      pose proof (mod_pow2_succ x (Z.of_nat j) ltac:(lia)) as Hsplit.
      assert (Hm' : Z.shiftr mreg 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (Hmr : 0 <= mreg < two64) by lia.
      assert (E2 : Z.land (mreg + M32) x = x mod 2 ^ Z.of_nat j) by (apply land_mM32; lia).
      pose proof (bstep14c_range b Hb) as Hb'.
      destruct (Z.testbit x (Z.of_nat j)) eqn:Ht.
      + (* bit j set: p ^= b *)
        assert (E1 : Z.land mreg x = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        pose proof (lxor14c_range p b Hp Hb) as Hpb.
        destruct (Z.eq_dec (x mod 2 ^ Z.of_nat j) 0) as [Hz|Hnz].
        * (* no lower bit left: exit *)
          rewrite Hz in E2.
          eexists. split; [|split].
          -- stepz NF_14d44 ND_14d44.
             stepb_ft NF_14d48 ND_14d48 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14d4c ND_14d4c.
             stepz NF_14d50 ND_14d50.
             stepz NF_14d54 ND_14d54.
             stepb_ft NF_14d58 ND_14d58 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14d5c ND_14d5c.
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j x b p Ht Hz). reflexivity.
          -- post.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans RSEGS _ (fun r => mkst r (0x14d8c : word) m rom)
                   (fun r => getr r 7 = Z_to_bv 64 x /\ getr r 28 = Z_to_bv 64 mreg
                             /\ getr r 29 = Z_to_bv 64 b /\ getr r 16 = Z_to_bv 64 (Z.lxor p b)
                             /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                             /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
                             /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
                             /\ getr r 14 = getr regs 14 /\ getr r 17 = getr regs 17 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14d44 ND_14d44.
              stepb_ft NF_14d48 ND_14d48 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14d4c ND_14d4c.
              stepz NF_14d50 ND_14d50.
              stepz NF_14d54 ND_14d54.
              stepb_tk NF_14d58 ND_14d58 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S5 & S6 & S10 & S11 & S12 & S14 & S17 & K1).
          destruct (comb_shift r1 b mreg S28 S29 S15 Hmr ltac:(lia))
            as (r2 & M2 & T28 & T29 & T15 & T1 & T5 & T6 & T7 & T10 & T11 & T12 & T13 & T14 & T16 & T17 & K2).
          rewrite S1 in T1. rewrite S5 in T5. rewrite S6 in T6. rewrite S7 in T7. rewrite S10 in T10.
          rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S14 in T14. rewrite S16 in T16.
          rewrite S17 in T17. rewrite Hm' in T28. rewrite bstep14c in T29.
          destruct (IH r2 x (bstep b) (Z.lxor p b) (2 ^ Z.of_nat i) T7 T28 T29 T16 T15 T13
                      ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb eq_refl)
            as (r3 & M3 & V3 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i x) by assumption. reflexivity.
          -- rewrite U1, U5, U6, U10, U11, U12, U14, U17, T1, T5, T6, T10, T11, T12, T14, T17.
             repeat split; first [reflexivity | exact U13 | exact U15 |
               (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg x = 0) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : x mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hxnz; lia).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x14d8c : word) m rom)
                 (fun r => getr r 7 = Z_to_bv 64 x /\ getr r 28 = Z_to_bv 64 mreg
                           /\ getr r 29 = Z_to_bv 64 b /\ getr r 16 = Z_to_bv 64 p
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
                           /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
                           /\ getr r 14 = getr regs 14 /\ getr r 17 = getr regs 17 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14d44 ND_14d44.
            stepb_tk NF_14d48 ND_14d48 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S5 & S6 & S10 & S11 & S12 & S14 & S17 & K1).
        destruct (comb_shift r1 b mreg S28 S29 S15 Hmr ltac:(lia))
          as (r2 & M2 & T28 & T29 & T15 & T1 & T5 & T6 & T7 & T10 & T11 & T12 & T13 & T14 & T16 & T17 & K2).
        rewrite S1 in T1. rewrite S5 in T5. rewrite S6 in T6. rewrite S7 in T7. rewrite S10 in T10.
        rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S14 in T14. rewrite S16 in T16.
        rewrite S17 in T17. rewrite Hm' in T28. rewrite bstep14c in T29.
        destruct (IH r2 x (bstep b) p (2 ^ Z.of_nat i) T7 T28 T29 T16 T15 T13
                    ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hp eq_refl)
          as (r3 & M3 & V3 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i x) by assumption. reflexivity.
        -- rewrite U1, U5, U6, U10, U11, U12, U14, U17, T1, T5, T6, T10, T11, T12, T14, T17.
           repeat split; first [reflexivity | exact U13 | exact U15 |
             (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
  Qed.

  (* one x2nmodp iteration from its odd test (0x14d64) to the latch (0x14d58); p in a6 *)
  Lemma comb_body : forall regs (n k p : Z),
    getr regs 12 = Z_to_bv 64 n -> getr regs 17 = Z_to_bv 64 k -> getr regs 16 = Z_to_bv 64 p ->
    getr regs 5 = Z_to_bv 64 2147483648 -> getr regs 6 = Z_to_bv 64 X2NTc -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 13 = Z_to_bv 64 M32 ->
    0 <= n < two64 -> 0 <= k < two64 -> 0 <= p < two32 ->
    exists r, msteps RSEGS (mkst regs (0x14d64 : word) m rom) (mkst r (0x14d58 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (if Z.odd n then multmodp (x2n (k mod 32)) p else p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 14 = getr regs 14 /\ getr r 12 = Z_to_bv 64 n /\ getr r 17 = Z_to_bv 64 k
      /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 13 = Z_to_bv 64 M32
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs n k p R12 R17 R16 R5 R6 R15 R13 Hn Hk Hp.
    pose proof (land_1_odd n) as Ho.
    destruct (Z.odd n) eqn:Hodd.
    - (* odd: p := multmodp (x2n_table[k & 31], p) *)
      pose proof (Z.mod_pos_bound k 32 ltac:(lia)) as Hk32.
      pose proof (S0FuzzBase.x2n_range (k mod 32) Hk32) as Hxr.
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14da4 : word) m rom)
               (fun r => getr r 7 = Z_to_bv 64 (x2n (k mod 32)) /\ getr r 28 = Z_to_bv 64 2147483648
                         /\ getr r 29 = Z_to_bv 64 p /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 POLY
                         /\ getr r 13 = Z_to_bv 64 M32
                         /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
                         /\ getr r 14 = getr regs 14 /\ getr r 12 = Z_to_bv 64 n /\ getr r 17 = Z_to_bv 64 k
                         /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepz NF_14d04 ND_14d04.
          stepb_ft NF_14d08 ND_14d08 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
          stepz NF_14d0c ND_14d0c.
          match goal with |- context [Z_to_bv 64 (Z.land k 31)] => rewrite (land_31_mod k) end.
          stepz NF_14d10 ND_14d10. stepz NF_14d14 ND_14d14.
          chain_step;
          [ reflexivity
          | eapply step_lwu with (v := Z_to_bv 64 (x2n (k mod 32)));
            [ exact NF_14d18 | reflexivity | exact ND_14d18
            | gres; imm_norm; rewrite zv_addi;
              replace (X2NTc + k mod 32 * 2 ^ 2 + 0) with (X2NT + 4 * (k mod 32)) by (unfold X2NTc, X2NT; lia);
              apply S0FuzzBase.rd_x2n; [exact Himg | lia]
            | apply S0FuzzBase.x2n_bs_v; lia ]
          | step_simpl; gres ].
          stepz NF_14d1c ND_14d1c. stepz NF_14d20 ND_14d20. stepz NF_14d24 ND_14d24. stepz NF_14d28 ND_14d28.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S10 & S11 & S14 & S12 & S17 & S5 & S6 & K1).
      destruct (comb_mm 31 r1 (x2n (k mod 32)) p 0 2147483648 S7 S28 S29 S16 S15 S13 ltac:(lia) Hxr
                  ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; apply S0FuzzBase.x2n_nz; lia) Hp ltac:(lia)
                  ltac:(reflexivity))
        as (r2 & M2 & V2 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & K2).
      exists r2. split; [exact M2|]. split.
      + rewrite V2. cbv iota. unfold multmodp. reflexivity.
      + rewrite U1, U5, U6, U10, U11, U12, U14, U17, S1, S5, S6, S10, S11, S12, S14, S17.
        repeat split; try reflexivity; try assumption.
        eapply keeps_cs_trans; [exact K1 | exact K2].
    - (* even: p unchanged *)
      eexists. split; [|split].
      + stepz NF_14d04 ND_14d04.
        stepb_tk NF_14d08 ND_14d08 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + post.
      + post.
  Qed.

  (* the x2nmodp latch (0x14d58): n >>= 1; k++; leave to 0x14dc0 on n = 0 *)
  Lemma comb_latch : forall (f : nat) regs (n k p : Z),
    getr regs 12 = Z_to_bv 64 n -> getr regs 17 = Z_to_bv 64 k -> getr regs 16 = Z_to_bv 64 p ->
    getr regs 5 = Z_to_bv 64 2147483648 -> getr regs 6 = Z_to_bv 64 X2NTc -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 13 = Z_to_bv 64 M32 ->
    0 <= n < two64 -> n < 2 ^ (Z.of_nat f + 1) -> (0 <= k /\ k + Z.of_nat f <= 99) -> 0 <= p < two32 ->
    exists r, msteps RSEGS (mkst regs (0x14d58 : word) m rom) (mkst r (0x14dc0 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (x2n_loop f (Z.shiftr n 1) (k + 1) p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 14 = getr regs 14 /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    induction f as [|f IH]; intros regs n k p R12 R17 R16 R5 R6 R15 R13 Hn64 Hn Hk Hp.
    - (* fuel 0: n < 2, so n >> 1 = 0 *)
      change (2 ^ (Z.of_nat 0 + 1)) with 2 in Hn.
      assert (Hs : Z.shiftr n 1 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
      eexists. split; [|split].
      + stepz NF_14cf8 ND_14cf8. rewrite (zv_srli n 1 Hn64), Hs.
        stepz NF_14cfc ND_14cfc.
        stepb_tk NF_14d00 ND_14d00 ltac:(reflexivity).
        apply mst_refl.
      + gres. rewrite Hs, x2n_loop_done. exact R16.
      + post.
    - set (g := S f) in *. assert (Hg : Z.of_nat g = Z.of_nat f + 1) by (subst g; lia).
      rewrite Hg in Hn. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat f + 1) ltac:(lia) ltac:(lia)) as Hpf.
      assert (Hpf' : 2 ^ (Z.of_nat f + 1 + 1) = 2 * 2 ^ (Z.of_nat f + 1))
        by (rewrite (Z.pow_add_r 2 (Z.of_nat f + 1) 1) by lia; lia).
      set (n' := Z.shiftr n 1).
      assert (Hn' : 0 <= n' < 2 ^ (Z.of_nat f + 1)).
      { subst n'. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      pose proof (shiftr_le n 1 ltac:(lia) ltac:(lia)) as Hn'le. fold n' in Hn'le.
      destruct (Z.eq_dec n' 0) as [Hz|Hnz].
      + eexists. split; [|split].
        * stepz NF_14cf8 ND_14cf8. rewrite (zv_srli n 1 Hn64). fold n'. rewrite Hz.
          stepz NF_14cfc ND_14cfc.
          stepb_tk NF_14d00 ND_14d00 ltac:(reflexivity).
          apply mst_refl.
        * gres. rewrite Hz, x2n_loop_done. exact R16.
        * post.
      + eapply (runs_trans RSEGS _ (fun r => mkst r (0x14d64 : word) m rom)
                 (fun r => getr r 12 = Z_to_bv 64 n' /\ getr r 17 = Z_to_bv 64 (k + 1) /\ getr r 16 = Z_to_bv 64 p
                           /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
                           /\ getr r 14 = getr regs 14 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14cf8 ND_14cf8. rewrite (zv_srli n 1 Hn64). fold n'.
            stepz NF_14cfc ND_14cfc.
            stepb_ft NF_14d00 ND_14d00 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S12 & S17 & S16 & S5 & S6 & S15 & S13 & S1 & S10 & S11 & S14 & K1).
        destruct (comb_body r1 n' (k + 1) p S12 S17 S16 S5 S6 S15 S13 ltac:(lia) ltac:(lia) Hp)
          as (r2 & M2 & V2 & U1 & U10 & U11 & U14 & U12 & U17 & U5 & U6 & U15 & U13 & K2).
        set (p2 := if Z.odd n' then multmodp (x2n ((k + 1) mod 32)) p else p) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. destruct (Z.odd n'); [apply multmodp_range; exact Hp | exact Hp]. }
        destruct (IH r2 n' (k + 1) p2 U12 U17 V2 U5 U6 U15 U13 ltac:(lia) ltac:(lia) ltac:(lia) Hp2)
          as (r3 & M3 & V3 & W1 & W10 & W11 & W14 & W15 & W13 & K3).
        exists r3. split; [|split].
        * eapply msteps_trans; [exact M2 | exact M3].
        * rewrite V3. subst g p2. rewrite (x2n_loop_step f n') by exact Hnz. reflexivity.
        * rewrite W1, W10, W11, W14, U1, U10, U11, U14, S1, S10, S11, S14.
          repeat split; first [reflexivity | exact W15 | exact W13 |
            (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2 | exact K3])].
  Qed.

  (* the crc32_combine_op multmodp shift block: a4 >>= 1; a0 := bstep a0 *)
  Lemma comb_fshift : forall regs (b mreg : Z),
    getr regs 14 = Z_to_bv 64 mreg -> getr regs 10 = Z_to_bv 64 b -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps RSEGS (mkst regs (0x14dd0 : word) m rom) (mkst r (0x14de8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 10 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 16 = getr regs 16
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R14 R10 R15 Hm Hb.
    eexists. split.
    - stepz NF_14d70 ND_14d70. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14d74 ND_14d74.
      stepz NF_14d78 ND_14d78.
      stepz NF_14d7c ND_14d7c. rewrite (zv_srli b 1 Hb).
      stepz NF_14d80 ND_14d80.
      stepz NF_14d84 ND_14d84.
      apply mst_refl.
    - post.
  Qed.

  (* the crc32_combine_op multmodp loop from its test (0x14de8) to the return *)
  Lemma comb_fin : forall (i : nat) regs (a b p c2 mreg : Z),
    getr regs 1 = retw ->
    getr regs 16 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 mreg -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 10 = Z_to_bv 64 b -> getr regs 12 = Z_to_bv 64 p -> getr regs 11 = Z_to_bv 64 c2 ->
    getr regs 13 = Z_to_bv 64 M32 ->
    (i <= 31)%nat -> 0 <= a < two64 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> 0 <= c2 < two64 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps RSEGS (mkst regs (0x14de8 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lxor (mm_loop i a b p) (c2 mod two32))
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
    induction i as [|i IH]; intros regs a b p c2 mreg R1 R16 R14 R15 R10 R12 R11 R13 Hi Ha Hanz Hb Hp Hc2 Hmi.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ Z.of_nat 0) with 1 in Hmi. subst mreg.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. change (2 ^ 1) with 2 in Hanz. rewrite Zmod_odd in Hanz.
        destruct (Z.odd a); [reflexivity | exfalso; apply Hanz; reflexivity]. }
      assert (E1 : Z.land 1 a = 1).
      { pose proof (land_pow2_l a 0 ltac:(lia)) as E. rewrite Ht in E. exact E. }
      assert (E2 : Z.land 0 a = 0) by apply Z.land_0_l.
      pose proof (lxor14c_range p b Hp Hb) as Hpb.
      eexists. split; [|split].
      + stepz NF_14d88 ND_14d88.
        stepb_ft NF_14d8c ND_14d8c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
        stepz NF_14d90 ND_14d90.
        stepz NF_14d94 ND_14d94.
        stepz NF_14d98 ND_14d98.
        stepb_ft NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
        stepz NF_14da0 ND_14da0.
        stepz NF_14da4 ND_14da4.
        stepret NF_14da8 ND_14da8 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      + gres. rewrite (mm_loop_exit 0 a b p Ht) by (change (2 ^ Z.of_nat 0) with 1; apply Z.mod_1_r).
        rewrite land_M32. reflexivity.
      + solve_cs.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat i) ltac:(lia) ltac:(lia)) as Hp2.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      assert (Hp31 : 2 ^ Z.of_nat j <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 31) with 2147483648 in Hp31.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      assert (Hm' : Z.shiftr mreg 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (Hmr : 0 <= mreg < two64) by lia.
      assert (E2 : Z.land (mreg - 1) a = a mod 2 ^ Z.of_nat j) by (rewrite Hmi; apply land_ones_l; lia).
      pose proof (bstep14c_range b Hb) as Hb'.
      destruct (Z.testbit a (Z.of_nat j)) eqn:Ht.
      + (* bit j set: p ^= b *)
        assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        pose proof (lxor14c_range p b Hp Hb) as Hpb.
        destruct (Z.eq_dec (a mod 2 ^ Z.of_nat j) 0) as [Hz|Hnz].
        * (* no lower bit left: exit *)
          rewrite Hz in E2.
          eexists. split; [|split].
          -- stepz NF_14d88 ND_14d88.
             stepb_ft NF_14d8c ND_14d8c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14d90 ND_14d90.
             stepz NF_14d94 ND_14d94.
             stepz NF_14d98 ND_14d98.
             stepb_ft NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14da0 ND_14da0.
             stepz NF_14da4 ND_14da4.
             stepret NF_14da8 ND_14da8 retw ltac:(rwR; reflexivity).
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j a b p Ht Hz). rewrite land_M32. reflexivity.
          -- solve_cs.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans RSEGS _ (fun r => mkst r (0x14dd0 : word) m rom)
                   (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                             /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 b
                             /\ getr r 12 = Z_to_bv 64 (Z.lxor p b) /\ getr r 11 = Z_to_bv 64 c2
                             /\ getr r 13 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14d88 ND_14d88.
              stepb_ft NF_14d8c ND_14d8c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14d90 ND_14d90.
              stepz NF_14d94 ND_14d94.
              stepz NF_14d98 ND_14d98.
              stepb_tk NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S1 & S16 & S14 & S15 & S10 & S12 & S11 & S13 & K1).
          destruct (comb_fshift r1 b mreg S14 S10 S15 Hmr ltac:(lia))
            as (r2 & M2 & T14 & T10 & T15 & T1 & T11 & T12 & T13 & T16 & K2).
          rewrite S1 in T1. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S16 in T16.
          rewrite Hm' in T14. rewrite bstep14c in T10.
          destruct (IH r2 a (bstep b) (Z.lxor p b) c2 (2 ^ Z.of_nat i) T1 T16 T14 T15 T10 T12 T11 T13
                      ltac:(lia) Ha ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb Hc2 eq_refl) as (r3 & M3 & V3 & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i a) by assumption. reflexivity.
          -- eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2| exact K3].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hanz; lia).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x14dd0 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 b
                           /\ getr r 12 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 c2
                           /\ getr r 13 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14d88 ND_14d88.
            stepb_tk NF_14d8c ND_14d8c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S1 & S16 & S14 & S15 & S10 & S12 & S11 & S13 & K1).
        destruct (comb_fshift r1 b mreg S14 S10 S15 Hmr ltac:(lia))
          as (r2 & M2 & T14 & T10 & T15 & T1 & T11 & T12 & T13 & T16 & K2).
        rewrite S1 in T1. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S16 in T16.
        rewrite Hm' in T14. rewrite bstep14c in T10.
        destruct (IH r2 a (bstep b) p c2 (2 ^ Z.of_nat i) T1 T16 T14 T15 T10 T12 T11 T13
                    ltac:(lia) Ha ltac:(rewrite <- Hj; exact Hnz) Hb' Hp Hc2 eq_refl) as (r3 & M3 & V3 & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i a) by assumption. reflexivity.
        -- eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2| exact K3].
  Qed.

  (* crc32_combine (0x14d18), at a length that is not negative *)
  Theorem comb_run : forall regs (crc1 crc2 len2 : Z),
    getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < two32 -> 0 <= crc2 < two64 -> 0 <= len2 < 9223372036854775808 ->
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_f_14d18 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    intros regs crc1 crc2 len2 R1 R10 R11 R12 Hc1 Hc2 Hn.
    pose proof (x2nmodp_range_any len2 3) as Hxr. change (2 ^ 32) with two32 in Hxr.
    pose proof (x2nmodp_nz_any len2 3 ltac:(lia)) as Hxnz. change (2 ^ 32) with two32 in Hxnz.
    assert (Hx0 : x2nmodp len2 3 <> 0) by (intro E; apply Hxnz; rewrite E; reflexivity).
    (* to 0x14dc4 with op = x2nmodp len2 3 in a6 *)
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x14dc4 : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 (x2nmodp len2 3) /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                       /\ getr r 10 = Z_to_bv 64 crc1 /\ getr r 11 = Z_to_bv 64 crc2
                       /\ keeps_cs regs r)).
    { destruct (Z.eq_dec len2 0) as [-> | Hnz].
      - eexists. split.
        + stepb_ft NF_14cb8 ND_14cb8 ltac:(rewrite R12; apply zc_lts_0_false; lia).
          stepz NF_14cbc ND_14cbc. stepz NF_14cc0 ND_14cc0. stepz NF_14cc4 ND_14cc4. stepz NF_14cc8 ND_14cc8.
          stepz NF_14ccc ND_14ccc. stepz NF_14cd0 ND_14cd0. stepz NF_14cd4 ND_14cd4. stepz NF_14cd8 ND_14cd8.
          stepb_tk NF_14cdc ND_14cdc ltac:(rwR; reflexivity).
          apply mst_refl.
        + unfold POLY, M32. post.
      - eapply (runs_trans RSEGS _ (fun r => mkst r (0x14d64 : word) m rom)
                 (fun r => getr r 12 = Z_to_bv 64 len2 /\ getr r 17 = Z_to_bv 64 3 /\ getr r 16 = Z_to_bv 64 X0
                           /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = retw /\ getr r 10 = Z_to_bv 64 crc1 /\ getr r 11 = Z_to_bv 64 crc2
                           /\ getr r 14 = Z_to_bv 64 2147483648 /\ keeps_cs regs r)).
        { eexists. split.
          - stepb_ft NF_14cb8 ND_14cb8 ltac:(rewrite R12; apply zc_lts_0_false; lia).
            stepz NF_14cbc ND_14cbc. stepz NF_14cc0 ND_14cc0. stepz NF_14cc4 ND_14cc4. stepz NF_14cc8 ND_14cc8.
            stepz NF_14ccc ND_14ccc. stepz NF_14cd0 ND_14cd0. stepz NF_14cd4 ND_14cd4. stepz NF_14cd8 ND_14cd8.
            stepb_ft NF_14cdc ND_14cdc ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            stepz NF_14ce0 ND_14ce0. stepz NF_14ce4 ND_14ce4. stepz NF_14ce8 ND_14ce8. stepz NF_14cec ND_14cec.
            stepz NF_14cf0 ND_14cf0. stepz NF_14cf4 ND_14cf4.
            apply mst_refl.
          - unfold X0, X2NTc, POLY, M32. post. }
        cbv beta. intros r1 (S12 & S17 & S16 & S5 & S6 & S15 & S13 & S1 & S10 & S11 & S14 & K1).
        destruct (comb_body r1 len2 3 X0 S12 S17 S16 S5 S6 S15 S13 ltac:(lia) ltac:(lia) ltac:(unfold X0; lia))
          as (r2 & M2 & V2 & U1 & U10 & U11 & U14 & U12 & U17 & U5 & U6 & U15 & U13 & K2).
        set (p2 := if Z.odd len2 then multmodp (x2n (3 mod 32)) X0 else X0) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. destruct (Z.odd len2); [apply multmodp_range; unfold X0; lia | unfold X0; lia]. }
        destruct (comb_latch 63 r2 len2 3 p2 U12 U17 V2 U5 U6 U15 U13 ltac:(lia)
                    ltac:(change (2 ^ (Z.of_nat 63 + 1)) with two64; lia) ltac:(lia) Hp2)
          as (r3 & M3 & V3 & W1 & W10 & W11 & W14 & W15 & W13 & K3).
        assert (Vx : getr r3 16 = Z_to_bv 64 (x2nmodp len2 3)).
        { rewrite V3. unfold x2nmodp. change 64%nat with (S 63).
          rewrite (x2n_loop_step 63 len2 3) by exact Hnz. subst p2. reflexivity. }
        assert (M4 : msteps RSEGS (mkst r3 (0x14dc0 : word) m rom) (mkst r3 (0x14dc4 : word) m rom)).
        { stepb_ft NF_14d60 ND_14d60 ltac:(rewrite Vx; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hx0).
          apply mst_refl. }
        exists r3. split; [eapply msteps_trans; [exact M2 | eapply msteps_trans; [exact M3 | exact M4]]|].
        rewrite W1, W10, W11, W14, U1, U10, U11, U14.
        repeat split; first [exact Vx | exact W15 | exact W13 | assumption |
          (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2 | exact K3])]. }
    cbv beta. intros r1 (S1 & S16 & S14 & S15 & S13 & S10 & S11 & K1).
    (* 0x14dc4: p := 0; b := crc1 & M32; on to the crc32_combine_op loop *)
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x14de8 : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 (x2nmodp len2 3) /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 (Z.land crc1 M32)
                       /\ getr r 12 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 crc2 /\ getr r 13 = Z_to_bv 64 M32
                       /\ keeps_cs r1 r)).
    { eexists. split.
      - stepz NF_14d64 ND_14d64. stepz NF_14d68 ND_14d68. stepz NF_14d6c ND_14d6c. apply mst_refl.
      - post. }
    cbv beta. intros r2 (T1 & T16 & T14 & T15 & T10 & T12 & T11 & T13 & K2).
    assert (Hcl : Z.land crc1 M32 = crc1) by (rewrite land_M32; apply Z.mod_small; lia).
    rewrite Hcl in T10.
    destruct (comb_fin 31 r2 (x2nmodp len2 3) crc1 0 crc2 2147483648 T1 T16 T14 T15 T10 T12 T11 T13
                ltac:(lia) ltac:(lia) ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; exact Hxnz)
                ltac:(lia) ltac:(lia) Hc2 ltac:(reflexivity)) as (r3 & M3 & V3 & K3).
    exists r3. split; [exact M3 | split].
    - rewrite V3. unfold crc32_combine, crc32_combine64, crc32_combine_op, crc32_combine_gen64.
      rewrite (proj2 (Z.ltb_ge len2 0)) by lia. rewrite (proj2 (Z.eqb_neq _ 0) Hx0).
      unfold multmodp. rewrite Hcl, land_M32. reflexivity.
    - eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2 | exact K3].
  Qed.
End COMB.

Theorem s0_crc32_combine : S0_crc32_combine_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
  intros regs m rom retw crc1 crc2 len2 R1 Hret R10 R11 R12 Hc1 Hc2 Hn Himg.
  exact (comb_run m rom retw Hret Himg regs crc1 crc2 len2 R1 R10 R11 R12 Hc1 Hc2 Hn).
Qed.
End FXG.
End S0Fuzz_comb.

Module S0Fuzz_cop.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0FuzzBase S0FuzzIface.
Import S0Fuzz_code14.
Import LiaFast.
Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Section COP.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | solve_cs ].

  (* the shift block: m >>= 1; b := bstep b *)
  Lemma cop_shift : forall regs (b mreg : Z),
    getr regs 14 = Z_to_bv 64 mreg -> getr regs 15 = Z_to_bv 64 b -> getr regs 16 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps RSEGS (mkst regs (0x14cd4 : word) m rom) (mkst r (0x14cec : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 15 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 16 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R14 R15 R16 Hm Hb.
    eexists. split.
    - stepz NF_14c74 ND_14c74. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14c78 ND_14c78.
      stepz NF_14c7c ND_14c7c.
      stepz NF_14c80 ND_14c80. rewrite (zv_srli b 1 Hb).
      stepz NF_14c84 ND_14c84.
      stepz NF_14c88 ND_14c88.
      apply mst_refl.
    - post.
  Qed.

  Lemma bstep14 : forall b, Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY) = bstep b.
  Proof using . ltac2:(PinC.pin_clear []).
    intros b. unfold bstep. destruct (Z.odd b).
    - replace (Z.land ONES64 POLY) with POLY by reflexivity. reflexivity.
    - rewrite Z.land_0_l, Z.lxor_0_r. reflexivity.
  Qed.

  Lemma bstep14_range : forall b, 0 <= b < two32 -> 0 <= bstep b < two32.
  Proof using . ltac2:(PinC.pin_clear []).
    intros b Hb. unfold bstep.
    assert (Hs : 0 <= Z.shiftr b 1 < two32).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; lia| lia]. }
    destruct (Z.odd b); [| exact Hs].
    apply (lxor_range _ _ 32); [lia| exact Hs| unfold POLY; change two32 with (2 ^ 32) in *; lia].
  Qed.

  Lemma cop_loop : forall (i : nat) regs (a b p c2 mreg : Z),
    getr regs 1 = retw ->
    getr regs 12 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 mreg -> getr regs 16 = Z_to_bv 64 POLY ->
    getr regs 15 = Z_to_bv 64 b -> getr regs 13 = Z_to_bv 64 p -> getr regs 11 = Z_to_bv 64 c2 ->
    getr regs 10 = Z_to_bv 64 M32 ->
    (i <= 31)%nat -> 0 <= a < two64 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> 0 <= c2 < two64 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps RSEGS (mkst regs (0x14cec : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lxor (mm_loop i a b p) (c2 mod two32))
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
    induction i as [|i IH]; intros regs a b p c2 mreg R1 R12 R14 R16 R15 R13 R11 R10 Hi Ha Hanz Hb Hp Hc2 Hmi.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ Z.of_nat 0) with 1 in Hmi. subst mreg.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. change (2 ^ 1) with 2 in Hanz. rewrite Zmod_odd in Hanz.
        destruct (Z.odd a); [reflexivity | exfalso; apply Hanz; reflexivity]. }
      assert (E1 : Z.land 1 a = 1).
      { pose proof (and_m_low 1 a 0 ltac:(lia) ltac:(reflexivity)) as E1. rewrite Ht in E1.
        rewrite Z.mod_small in E1; [exact E1|]. rewrite Z.land_comm.
        pose proof (land_range a 1 ltac:(lia)). change two32 with 4294967296. lia. }
      assert (E2 : Z.land 0 a = 0) by apply Z.land_0_l.
      pose proof (lxor_range p b 32 ltac:(lia) ltac:(change (2 ^ 32) with two32; lia)
                   ltac:(change (2 ^ 32) with two32; lia)) as Hpb.
      eexists. split; [|split].
      + stepz NF_14c8c ND_14c8c.
        stepb_ft NF_14c90 ND_14c90 ltac:(rewrite ?getr_zero; rewrite zc_eq by lia; rewrite E1; reflexivity).
        stepz NF_14c94 ND_14c94.
        stepz NF_14c98 ND_14c98.
        stepz NF_14c9c ND_14c9c.
        stepb_ft NF_14ca0 ND_14ca0 ltac:(rewrite ?getr_zero; rewrite zc_eq by lia; rewrite E2; reflexivity).
        stepz NF_14ca4 ND_14ca4.
        stepz NF_14ca8 ND_14ca8.
        stepret NF_14cac ND_14cac retw ltac:(rwR; reflexivity).
        apply mst_refl.
      + gres. rewrite (mm_loop_exit 0 a b p Ht) by (change (2 ^ Z.of_nat 0) with 1; apply Z.mod_1_r).
        rewrite land_M32. reflexivity.
      + solve_cs.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat i) ltac:(lia) ltac:(lia)) as Hp2.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      assert (Hp31 : 2 ^ Z.of_nat j <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 31) with 2147483648 in Hp31.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      assert (Hm' : Z.shiftr mreg 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (Hmr : 0 <= mreg < two64) by lia.
      assert (E2 : Z.land (mreg - 1) a = a mod 2 ^ Z.of_nat j) by (rewrite Hmi; apply land_ones_l; lia).
      pose proof (bstep14_range b Hb) as Hb'.
      destruct (Z.testbit a (Z.of_nat j)) eqn:Ht.
      + (* bit j set: p ^= b *)
        assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        pose proof (lxor_range p b 32 ltac:(lia) ltac:(change (2 ^ 32) with two32; lia)
                     ltac:(change (2 ^ 32) with two32; lia)) as Hpb.
        change (2 ^ 32) with two32 in Hpb.
        destruct (Z.eq_dec (a mod 2 ^ Z.of_nat j) 0) as [Hz|Hnz].
        * (* no lower bit left: exit *)
          rewrite Hz in E2.
          eexists. split; [|split].
          -- stepz NF_14c8c ND_14c8c.
             stepb_ft NF_14c90 ND_14c90 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14c94 ND_14c94.
             stepz NF_14c98 ND_14c98.
             stepz NF_14c9c ND_14c9c.
             stepb_ft NF_14ca0 ND_14ca0 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14ca4 ND_14ca4.
             stepz NF_14ca8 ND_14ca8.
             stepret NF_14cac ND_14cac retw ltac:(rwR; reflexivity).
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j a b p Ht Hz). rewrite land_M32. reflexivity.
          -- solve_cs.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans RSEGS _ (fun r => mkst r (0x14cd4 : word) m rom)
                   (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                             /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 b
                             /\ getr r 13 = Z_to_bv 64 (Z.lxor p b) /\ getr r 11 = Z_to_bv 64 c2
                             /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14c8c ND_14c8c.
              stepb_ft NF_14c90 ND_14c90 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14c94 ND_14c94.
              stepz NF_14c98 ND_14c98.
              stepz NF_14c9c ND_14c9c.
              stepb_tk NF_14ca0 ND_14ca0 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S1 & S12 & S14 & S16 & S15 & S13 & S11 & S10 & K1).
          destruct (cop_shift r1 b mreg S14 S15 S16 Hmr ltac:(lia))
            as (r2 & M2 & T14 & T15 & T16 & T1 & T10 & T11 & T12 & T13 & K2).
          rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
          rewrite Hm' in T14. rewrite bstep14 in T15.
          destruct (IH r2 a (bstep b) (Z.lxor p b) c2 (2 ^ Z.of_nat i) T1 T12 T14 T16 T15 T13 T11 T10
                      ltac:(lia) Ha ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb Hc2 eq_refl) as (r3 & M3 & V3 & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i a) by assumption. reflexivity.
          -- eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2| exact K3].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hanz; lia).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x14cd4 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                           /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 b
                           /\ getr r 13 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 c2
                           /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14c8c ND_14c8c.
            stepb_tk NF_14c90 ND_14c90 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S1 & S12 & S14 & S16 & S15 & S13 & S11 & S10 & K1).
        destruct (cop_shift r1 b mreg S14 S15 S16 Hmr ltac:(lia))
          as (r2 & M2 & T14 & T15 & T16 & T1 & T10 & T11 & T12 & T13 & K2).
        rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
        rewrite Hm' in T14. rewrite bstep14 in T15.
        destruct (IH r2 a (bstep b) p c2 (2 ^ Z.of_nat i) T1 T12 T14 T16 T15 T13 T11 T10
                    ltac:(lia) Ha ltac:(rewrite <- Hj; exact Hnz) Hb' Hp Hc2 eq_refl) as (r3 & M3 & V3 & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i a) by assumption. reflexivity.
        -- eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2| exact K3].
  Qed.

  (* crc32_combine_op, for an op that is not 0 mod 2^32 *)
  Theorem cop_run : forall regs (crc1 crc2 op : Z),
    getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 op ->
    0 <= crc1 < two32 -> 0 <= crc2 < two64 -> 0 <= op < two64 -> op mod two32 <> 0 ->
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_f_14ca4 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
    intros regs crc1 crc2 op R1 R10 R11 R12 Hc1 Hc2 Hop Hopnz.
    assert (Hop0 : op <> 0) by (intro E; subst op; apply Hopnz; reflexivity).
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x14cec : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 op /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 (crc1 mod two32)
                       /\ getr r 13 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 crc2
                       /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
    { eexists. split.
      - stepb_ft NF_14c44 ND_14c44 ltac:(rewrite R12; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hop0).
        stepz NF_14c48 ND_14c48. stepz NF_14c4c ND_14c4c. stepz NF_14c50 ND_14c50. stepz NF_14c54 ND_14c54.
        stepz NF_14c58 ND_14c58. stepz NF_14c5c ND_14c5c. stepz NF_14c60 ND_14c60. stepz NF_14c64 ND_14c64.
        stepz NF_14c68 ND_14c68. stepz NF_14c6c ND_14c6c. stepz NF_14c70 ND_14c70.
        apply mst_refl.
      - unfold POLY, M32. post. }
    cbv beta. intros r1 (S1 & S12 & S14 & S16 & S15 & S13 & S11 & S10 & K1).
    destruct (cop_loop 31 r1 op (crc1 mod two32) 0 crc2 2147483648 S1 S12 S14 S16 S15 S13 S11 S10
                ltac:(lia) Hop ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; exact Hopnz)
                ltac:(apply Z.mod_pos_bound; lia) ltac:(lia) Hc2 ltac:(reflexivity)) as (r2 & M2 & V2 & K2).
    exists r2. split; [exact M2 | split].
    - rewrite V2. unfold crc32_combine_op, multmodp. rewrite (proj2 (Z.eqb_neq op 0) Hop0), !land_M32. reflexivity.
    - eapply keeps_cs_trans; [exact K1 | exact K2].
  Qed.
End COP.

Theorem s0_crc32_combine_op : S0_crc32_combine_op_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
  intros regs m rom retw crc1 crc2 op R1 Hret R10 R11 R12 Hc1 Hc2 Hop Hnz.
  exact (cop_run m rom retw Hret regs crc1 crc2 op R1 R10 R11 R12 Hc1 Hc2 Hop Hnz).
Qed.
End FXG.
End S0Fuzz_cop.

Module S0Fuzz_gen.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0FuzzBase S0FuzzIface.
Import S0Fuzz_code14.
Import LiaFast.
Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Definition X2NTv : Z := 72020.   (* x2n_table, 0x11954 *)

(* the reflected-CRC step as the 1.4 code computes it on a zero-extended 32-bit value *)
Lemma bstep14g : forall b, Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY) = bstep b.
Proof using . ltac2:(PinC.pin_clear []).
  intros b. unfold bstep. destruct (Z.odd b).
  - replace (Z.land ONES64 POLY) with POLY by reflexivity. reflexivity.
  - rewrite Z.land_0_l, Z.lxor_0_r. reflexivity.
Qed.

Lemma bstep14g_range : forall b, 0 <= b < two32 -> 0 <= bstep b < two32.
Proof using . ltac2:(PinC.pin_clear []).
  intros b Hb. unfold bstep.
  assert (Hs : 0 <= Z.shiftr b 1 < two32).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; lia| lia]. }
  destruct (Z.odd b); [| exact Hs].
  apply (lxor_range _ _ 32); [lia| exact Hs| unfold POLY; change two32 with (2 ^ 32) in *; lia].
Qed.

Lemma lxor14g_range : forall p b, 0 <= p < two32 -> 0 <= b < two32 -> 0 <= Z.lxor p b < two32.
Proof using . ltac2:(PinC.pin_clear []).
  intros p b Hp Hb. pose proof (lxor_range p b 32 ltac:(lia) ltac:(change (2 ^ 32) with two32; lia)
                                  ltac:(change (2 ^ 32) with two32; lia)) as H.
  change (2 ^ 32) with two32 in H. exact H.
Qed.

Lemma mm_loop14g_range : forall i a b p, 0 <= b < two32 -> 0 <= p < two32 -> 0 <= mm_loop i a b p < two32.
Proof using . ltac2:(PinC.pin_clear []).
  induction i as [|i IH]; intros a b p Hb Hp; rewrite mm_loop_unfold; cbv zeta.
  - destruct (Z.testbit a (Z.of_nat 0)); cbn [andb]; [destruct (_ =? 0)|]; try apply lxor14g_range; lia.
  - pose proof (lxor14g_range p b Hp Hb). pose proof (bstep14g_range b Hb).
    destruct (Z.testbit a (Z.of_nat (S i))); cbn [andb]; [destruct (_ =? 0)|]; try lia; apply IH; lia.
Qed.

Section GEN.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | lia | solve_cs ].

  (* the multmodp shift block: t0 >>= 1; b := bstep b *)
  Lemma gen_shift : forall regs (b mreg : Z),
    getr regs 5 = Z_to_bv 64 mreg -> getr regs 16 = Z_to_bv 64 b -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps RSEGS (mkst regs (0x14c58 : word) m rom) (mkst r (0x14c70 : word) m rom)
      /\ getr r 5 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 16 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14
      /\ getr r 17 = getr regs 17
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R5 R16 R15 Hm Hb.
    eexists. split.
    - stepz NF_14bf8 ND_14bf8. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14bfc ND_14bfc.
      stepz NF_14c00 ND_14c00.
      stepz NF_14c04 ND_14c04. rewrite (zv_srli b 1 Hb).
      stepz NF_14c08 ND_14c08.
      stepz NF_14c0c ND_14c0c.
      apply mst_refl.
    - post.
  Qed.

  (* the inlined multmodp loop from its test (0x14c70) to the x2nmodp latch (0x14c24) *)
  Lemma gen_mm : forall (i : nat) regs (x b p mreg : Z),
    getr regs 17 = Z_to_bv 64 x -> getr regs 5 = Z_to_bv 64 mreg -> getr regs 16 = Z_to_bv 64 b ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 15 = Z_to_bv 64 POLY ->
    (i <= 31)%nat -> 0 <= x < two32 -> x mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps RSEGS (mkst regs (0x14c70 : word) m rom) (mkst r (0x14c24 : word) m rom)
      /\ getr r 11 = Z_to_bv 64 (mm_loop i x b p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 15 = Z_to_bv 64 POLY
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    induction i as [|i IH]; intros regs x b p mreg R17 R5 R16 R11 R15 Hi Hx Hxnz Hb Hp Hmi.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hxnz. change (2 ^ Z.of_nat 0) with 1 in Hmi. subst mreg.
      assert (Ht : Z.testbit x 0 = true).
      { rewrite Z.bit0_odd. change (2 ^ 1) with 2 in Hxnz. rewrite Zmod_odd in Hxnz.
        destruct (Z.odd x); [reflexivity | exfalso; apply Hxnz; reflexivity]. }
      assert (E1 : Z.land 1 x = 1).
      { pose proof (land_pow2_l x 0 ltac:(lia)) as E. rewrite Ht in E. exact E. }
      pose proof (lxor14g_range p b Hp Hb) as Hpb.
      eexists. split; [|split].
      + stepz NF_14c10 ND_14c10.
        stepb_ft NF_14c14 ND_14c14 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
        stepz NF_14c18 ND_14c18.
        stepz NF_14c1c ND_14c1c.
        stepz NF_14c20 ND_14c20.
        stepb_ft NF_14c24 ND_14c24 ltac:(rewrite ?getr_zero; rewrite Z.land_0_l; rewrite zc_eq by lia; reflexivity).
        stepz NF_14c28 ND_14c28.
        apply mst_refl.
      + gres. rewrite (mm_loop_exit 0 x b p Ht) by (change (2 ^ Z.of_nat 0) with 1; apply Z.mod_1_r).
        reflexivity.
      + post.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat i) ltac:(lia) ltac:(lia)) as Hp2.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      assert (Hp31 : 2 ^ Z.of_nat j <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 31) with 2147483648 in Hp31.
      pose proof (Z.mod_pos_bound x (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      pose proof (mod_pow2_succ x (Z.of_nat j) ltac:(lia)) as Hsplit.
      assert (Hm' : Z.shiftr mreg 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (Hmr : 0 <= mreg < two64) by lia.
      assert (E2 : Z.land (mreg - 1) x = x mod 2 ^ Z.of_nat j).
      { rewrite Hmi. apply land_ones_l; lia. }
      pose proof (bstep14g_range b Hb) as Hb'.
      destruct (Z.testbit x (Z.of_nat j)) eqn:Ht.
      + (* bit j set: p ^= b *)
        assert (E1 : Z.land mreg x = mreg)
          by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        pose proof (lxor14g_range p b Hp Hb) as Hpb.
        destruct (Z.eq_dec (x mod 2 ^ Z.of_nat j) 0) as [Hz|Hnz].
        * (* no lower bit left: exit *)
          rewrite Hz in E2.
          eexists. split; [|split].
          -- stepz NF_14c10 ND_14c10.
             stepb_ft NF_14c14 ND_14c14 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14c18 ND_14c18.
             stepz NF_14c1c ND_14c1c.
             stepz NF_14c20 ND_14c20.
             stepb_ft NF_14c24 ND_14c24 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14c28 ND_14c28.
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j x b p Ht Hz). reflexivity.
          -- post.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans RSEGS _ (fun r => mkst r (0x14c58 : word) m rom)
                   (fun r => getr r 17 = Z_to_bv 64 x /\ getr r 5 = Z_to_bv 64 mreg
                             /\ getr r 16 = Z_to_bv 64 b /\ getr r 11 = Z_to_bv 64 (Z.lxor p b)
                             /\ getr r 15 = Z_to_bv 64 POLY
                             /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
                             /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14c10 ND_14c10.
              stepb_ft NF_14c14 ND_14c14 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14c18 ND_14c18.
              stepz NF_14c1c ND_14c1c.
              stepz NF_14c20 ND_14c20.
              stepb_tk NF_14c24 ND_14c24 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & K1).
          destruct (gen_shift r1 b mreg S5 S16 S15 Hmr ltac:(lia))
            as (r2 & M2 & T5 & T16 & T15 & T1 & T10 & T11 & T12 & T13 & T14 & T17 & K2).
          rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
          rewrite S14 in T14. rewrite S17 in T17. rewrite Hm' in T5. rewrite bstep14g in T16.
          destruct (IH r2 x (bstep b) (Z.lxor p b) (2 ^ Z.of_nat i) T17 T5 T16 T11 T15
                      ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb eq_refl)
            as (r3 & M3 & V3 & U1 & U10 & U12 & U13 & U14 & U15 & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i x) by assumption. reflexivity.
          -- rewrite U1, U10, U12, U13, U14, T1, T10, T12, T13, T14.
             repeat split; first [reflexivity | exact U15 |
               (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg x = 0)
          by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : x mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hxnz; lia).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x14c58 : word) m rom)
                 (fun r => getr r 17 = Z_to_bv 64 x /\ getr r 5 = Z_to_bv 64 mreg
                           /\ getr r 16 = Z_to_bv 64 b /\ getr r 11 = Z_to_bv 64 p
                           /\ getr r 15 = Z_to_bv 64 POLY
                           /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
                           /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14c10 ND_14c10.
            stepb_tk NF_14c14 ND_14c14 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & K1).
        destruct (gen_shift r1 b mreg S5 S16 S15 Hmr ltac:(lia))
          as (r2 & M2 & T5 & T16 & T15 & T1 & T10 & T11 & T12 & T13 & T14 & T17 & K2).
        rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
        rewrite S14 in T14. rewrite S17 in T17. rewrite Hm' in T5. rewrite bstep14g in T16.
        destruct (IH r2 x (bstep b) p (2 ^ Z.of_nat i) T17 T5 T16 T11 T15
                    ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hp eq_refl)
          as (r3 & M3 & V3 & U1 & U10 & U12 & U13 & U14 & U15 & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i x) by assumption. reflexivity.
        -- rewrite U1, U10, U12, U13, U14, T1, T10, T12, T13, T14.
           repeat split; first [reflexivity | exact U15 |
             (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
  Qed.

  (* one x2nmodp iteration from its odd test (0x14c34) to the latch (0x14c24); b = p on entry *)
  Lemma gen_body : forall regs (n k p : Z),
    getr regs 10 = Z_to_bv 64 n -> getr regs 12 = Z_to_bv 64 k -> getr regs 16 = Z_to_bv 64 p ->
    getr regs 13 = Z_to_bv 64 2147483648 -> getr regs 14 = Z_to_bv 64 X2NTv -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= n < two64 -> 0 <= k < two64 -> 0 <= p < two32 ->
    exists r, msteps RSEGS (mkst regs (0x14c34 : word) m rom) (mkst r (0x14c24 : word) m rom)
      /\ getr r 11 = Z_to_bv 64 (if Z.odd n then multmodp (x2n (k mod 32)) p else p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 k
      /\ getr r 13 = Z_to_bv 64 2147483648 /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 15 = Z_to_bv 64 POLY
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs n k p R10 R12 R16 R13 R14 R15 Hn Hk Hp.
    pose proof (land_1_odd n) as Ho.
    destruct (Z.odd n) eqn:Hodd.
    - (* odd: p := multmodp (x2n_table[k & 31], p) *)
      pose proof (Z.mod_pos_bound k 32 ltac:(lia)) as Hk32.
      pose proof (x2n_range (k mod 32) Hk32) as Hxr.
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14c70 : word) m rom)
               (fun r => getr r 17 = Z_to_bv 64 (x2n (k mod 32)) /\ getr r 5 = Z_to_bv 64 2147483648
                         /\ getr r 16 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 POLY
                         /\ getr r 1 = getr regs 1 /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 k
                         /\ getr r 13 = Z_to_bv 64 2147483648 /\ getr r 14 = Z_to_bv 64 X2NTv
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepz NF_14bd4 ND_14bd4.
          stepb_ft NF_14bd8 ND_14bd8 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
          stepz NF_14bdc ND_14bdc.
          stepz NF_14be0 ND_14be0.
          match goal with |- context [Z_to_bv 64 (Z.land k 31)] => rewrite (land_31_mod k) end.
          stepz NF_14be4 ND_14be4. stepz NF_14be8 ND_14be8.
          chain_step;
          [ reflexivity
          | eapply step_lwu with (v := Z_to_bv 64 (x2n (k mod 32)));
            [ exact NF_14bec | reflexivity | exact ND_14bec
            | gres; imm_norm; rewrite zv_addi;
              replace (X2NTv + k mod 32 * 2 ^ 2 + 0) with (X2NT + 4 * (k mod 32)) by (unfold X2NTv, X2NT; lia);
              apply rd_x2n; [exact Himg | lia]
            | apply x2n_bs_v; lia ]
          | step_simpl; gres ].
          stepz NF_14bf0 ND_14bf0. stepz NF_14bf4 ND_14bf4.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & K1).
      destruct (gen_mm 31 r1 (x2n (k mod 32)) p 0 2147483648 S17 S5 S16 S11 S15 ltac:(lia) Hxr
                  ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; apply x2n_nz; lia) Hp ltac:(lia)
                  ltac:(reflexivity))
        as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & K2).
      exists r2. split; [exact M2|]. split.
      + rewrite V2. cbv iota. unfold multmodp. reflexivity.
      + rewrite U1, U10, U12, U13, U14, S1, S10, S12, S13, S14. repeat split; try reflexivity; try assumption.
        eapply keeps_cs_trans; [exact K1 | exact K2].
    - (* even: p unchanged *)
      eexists. split; [|split].
      + stepz NF_14bd4 ND_14bd4.
        stepb_tk NF_14bd8 ND_14bd8 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
        stepz NF_14bc0 ND_14bc0.
        apply mst_refl.
      + post.
      + post.
  Qed.

  (* the x2nmodp latch (0x14c24): n >>= 1; k++; b := p; exit on n = 0 *)
  Lemma gen_latch : forall (f : nat) regs (n k p : Z),
    getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 n -> getr regs 12 = Z_to_bv 64 k -> getr regs 11 = Z_to_bv 64 p ->
    getr regs 13 = Z_to_bv 64 2147483648 -> getr regs 14 = Z_to_bv 64 X2NTv -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= n < two64 -> n < 2 ^ (Z.of_nat f + 1) -> (0 <= k /\ k + Z.of_nat f <= 99) -> 0 <= p < two32 ->
    exists r, msteps RSEGS (mkst regs (0x14c24 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (x2n_loop f (Z.shiftr n 1) (k + 1) p)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    induction f as [|f IH]; intros regs n k p R1 R10 R12 R11 R13 R14 R15 Hn64 Hn Hk Hp.
    - (* fuel 0: n < 2, so n >> 1 = 0 *)
      change (2 ^ (Z.of_nat 0 + 1)) with 2 in Hn.
      assert (Hs : Z.shiftr n 1 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
      eexists. split; [|split].
      + stepz NF_14bc4 ND_14bc4. rewrite (zv_srli n 1 Hn64), Hs.
        stepz NF_14bc8 ND_14bc8.
        stepz NF_14bcc ND_14bcc.
        stepb_tk NF_14bd0 ND_14bd0 ltac:(reflexivity).
        stepz NF_14c2c ND_14c2c.
        stepret NF_14c30 ND_14c30 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      + gres. rewrite Hs, x2n_loop_done. rwR. reflexivity.
      + solve_cs.
    - set (g := S f) in *. assert (Hg : Z.of_nat g = Z.of_nat f + 1) by (subst g; lia).
      rewrite Hg in Hn. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat f + 1) ltac:(lia) ltac:(lia)) as Hpf.
      assert (Hpf' : 2 ^ (Z.of_nat f + 1 + 1) = 2 * 2 ^ (Z.of_nat f + 1))
        by (rewrite (Z.pow_add_r 2 (Z.of_nat f + 1) 1) by lia; lia).
      set (n' := Z.shiftr n 1).
      assert (Hn' : 0 <= n' < 2 ^ (Z.of_nat f + 1)).
      { subst n'. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      pose proof (shiftr_le n 1 ltac:(lia) ltac:(lia)) as Hn'le. fold n' in Hn'le.
      destruct (Z.eq_dec n' 0) as [Hz|Hnz].
      + eexists. split; [|split].
        * stepz NF_14bc4 ND_14bc4. rewrite (zv_srli n 1 Hn64). fold n'. rewrite Hz.
          stepz NF_14bc8 ND_14bc8.
          stepz NF_14bcc ND_14bcc.
          stepb_tk NF_14bd0 ND_14bd0 ltac:(reflexivity).
          stepz NF_14c2c ND_14c2c.
          stepret NF_14c30 ND_14c30 retw ltac:(rwR; reflexivity).
          apply mst_refl.
        * gres. rewrite Hz, x2n_loop_done. rwR. reflexivity.
        * solve_cs.
      + eapply (runs_trans RSEGS _ (fun r => mkst r (0x14c34 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 10 = Z_to_bv 64 n' /\ getr r 12 = Z_to_bv 64 (k + 1)
                           /\ getr r 16 = Z_to_bv 64 p /\ getr r 13 = Z_to_bv 64 2147483648
                           /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 15 = Z_to_bv 64 POLY
                           /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14bc4 ND_14bc4. rewrite (zv_srli n 1 Hn64). fold n'.
            stepz NF_14bc8 ND_14bc8.
            stepz NF_14bcc ND_14bcc.
            stepb_ft NF_14bd0 ND_14bd0 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S1 & S10 & S12 & S16 & S13 & S14 & S15 & K1).
        destruct (gen_body r1 n' (k + 1) p S10 S12 S16 S13 S14 S15 ltac:(lia) ltac:(lia) Hp)
          as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & K2).
        rewrite S1 in U1.
        set (p2 := if Z.odd n' then multmodp (x2n ((k + 1) mod 32)) p else p) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. unfold multmodp. destruct (Z.odd n'); [apply mm_loop14g_range; lia | exact Hp]. }
        destruct (IH r2 n' (k + 1) p2 U1 U10 U12 V2 U13 U14 U15 ltac:(lia) ltac:(lia) ltac:(lia) Hp2)
          as (r3 & M3 & V3 & K3).
        exists r3. split; [|split].
        * eapply msteps_trans; [exact M2 | exact M3].
        * rewrite V3. subst g p2. rewrite (x2n_loop_step f n') by exact Hnz. reflexivity.
        * eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2 | exact K3].
  Qed.

  (* crc32_combine_gen64 (0x14bf0), at a length that is not negative *)
  Theorem gen_run : forall regs (n : Z),
    getr regs 1 = retw -> getr regs 10 = Z_to_bv 64 n ->
    0 <= n < 9223372036854775808 ->
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_f_14bf0 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (x2nmodp n 3)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    intros regs n R1 R10 Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split].
      + stepb_ft NF_14b90 ND_14b90 ltac:(rewrite R10; apply zc_lts_0_false; lia).
        stepz NF_14b94 ND_14b94.
        stepb_tk NF_14b98 ND_14b98 ltac:(rewrite R10; reflexivity).
        stepz NF_14c3c ND_14c3c.
        stepret NF_14c40 ND_14c40 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      + gres. rwR. unfold x2nmodp. rewrite x2n_loop_done. reflexivity.
      + solve_cs.
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x14c34 : word) m rom)
               (fun r => getr r 1 = retw /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 3
                         /\ getr r 16 = Z_to_bv 64 2147483648 /\ getr r 13 = Z_to_bv 64 2147483648
                         /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 15 = Z_to_bv 64 POLY
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepb_ft NF_14b90 ND_14b90 ltac:(rewrite R10; apply zc_lts_0_false; lia).
          stepz NF_14b94 ND_14b94.
          stepb_ft NF_14b98 ND_14b98 ltac:(rewrite R10; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
          stepz NF_14b9c ND_14b9c. stepz NF_14ba0 ND_14ba0. stepz NF_14ba4 ND_14ba4. stepz NF_14ba8 ND_14ba8.
          stepz NF_14bac ND_14bac. stepz NF_14bb0 ND_14bb0. stepz NF_14bb4 ND_14bb4. stepz NF_14bb8 ND_14bb8.
          stepz NF_14bbc ND_14bbc.
          apply mst_refl.
        - unfold X2NTv, POLY. post. }
      cbv beta. intros r1 (S1 & S10 & S12 & S16 & S13 & S14 & S15 & K1).
      destruct (gen_body r1 n 3 X0 S10 S12 S16 S13 S14 S15 ltac:(lia) ltac:(lia) ltac:(unfold X0; lia))
        as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & K2).
      rewrite S1 in U1.
      set (p2 := if Z.odd n then multmodp (x2n (3 mod 32)) X0 else X0) in V2.
      assert (Hp2 : 0 <= p2 < two32).
      { subst p2. unfold multmodp, X0. destruct (Z.odd n); [apply mm_loop14g_range; lia | lia]. }
      destruct (gen_latch 63 r2 n 3 p2 U1 U10 U12 V2 U13 U14 U15 ltac:(lia)
                  ltac:(change (2 ^ (Z.of_nat 63 + 1)) with two64; lia) ltac:(lia) Hp2) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + rewrite V3. unfold x2nmodp. change 64%nat with (S 63).
        rewrite (x2n_loop_step 63 n 3) by exact Hnz. subst p2. reflexivity.
      + eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2 | exact K3].
  Qed.
End GEN.

Theorem s0_crc32_combine_gen : S0_crc32_combine_gen_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
  intros regs m rom retw len2 R1 Hret R10 Hn Himg.
  (* 1.4: crc32_combine_gen is x2nmodp at a length that is not negative *)
  unfold crc32_combine_gen, crc32_combine_gen64. rewrite (proj2 (Z.ltb_ge len2 0)) by lia.
  exact (gen_run m rom retw Hret Himg regs len2 R1 R10 Hn).
Qed.
End FXG.
End S0Fuzz_gen.

Module S0FuzzH1.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0FuzzBase S0Fuzz_code S0FuzzIface S0FuzzStmt S0Fuzz_cop S0Fuzz_gen S0Fuzz_comb S0Fuzz_adlc.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Lemma gen_fold : forall k, 0 <= k -> x2nmodp k 3 = crc32_combine_gen k.
Proof using . ltac2:(PinC.pin_clear [@mem; @Hstk; @Hsp; @data; @sp; @HF]).
  (* 1.4: crc32_combine_gen64 is 0 at a negative length *)
  intros k Hk. unfold crc32_combine_gen, crc32_combine_gen64. rewrite (proj2 (Z.ltb_ge k 0)) by lia.
  reflexivity.
Qed.

Section MAIN.
  Variables (mem : word -> option byte) (sp ret : word) (rom : word -> option byte).
  Hypothesis Hret : ret_ok ret.
  Hypothesis Hsp : FR <= bv_unsigned sp.
  Hypothesis Hstk : store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

  Definition M13 (regs : bvmap 5 word) : word -> option byte :=
    wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem
      (Z_to_bv 64 (usp - 8)) (W8 (getr regs 1)))
      (Z_to_bv 64 (usp - 16)) (W8 (getr regs 8)))
      (Z_to_bv 64 (usp - 24)) (W8 (getr regs 9)))
      (Z_to_bv 64 (usp - 32)) (W8 (getr regs 18)))
      (Z_to_bv 64 (usp - 40)) (W8 (getr regs 19)))
      (Z_to_bv 64 (usp - 48)) (W8 (getr regs 20)))
      (Z_to_bv 64 (usp - 56)) (W8 (getr regs 21)))
      (Z_to_bv 64 (usp - 64)) (W8 (getr regs 22)))
      (Z_to_bv 64 (usp - 72)) (W8 (getr regs 23)))
      (Z_to_bv 64 (usp - 80)) (W8 (getr regs 24)))
      (Z_to_bv 64 (usp - 88)) (W8 (getr regs 25)))
      (Z_to_bv 64 (usp - 96)) (W8 (getr regs 26)))
      (Z_to_bv 64 (usp - 104)) (W8 (getr regs 27)).

  Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).
  Ltac okslot := eapply (stk_ok8 mem); [exact Hstk | exact Hsp | grows | unfold FR; lia | lia].

  Lemma M13_frame : forall regs, frame_mod mem (M13 regs) (FRR sp).
  Proof using mem sp Hsp. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk; @data; @HF]).
    intros. unfold M13. pose proof (u64_range sp). unfold FR in Hsp.
    repeat (apply fm_w8; [unfold FR; lia | | unfold FR; lia | lia]). apply frame_mod_refl.
  Qed.

  Lemma M13_grows : forall regs, mem_grows mem (M13 regs).
  Proof using mem sp. ltac2:(PinC.pin_clear [@mem; @sp; @Hstk; @Hsp; @data; @HF]). intros. unfold M13. grows. Qed.

  Definition hk : list reg := [3; 4]%bv.

  Ltac post :=
    repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].

  Lemma prologue_run : forall regs (vdata : word) (n : Z),
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = vdata -> getr regs 11 = Z_to_bv 64 n ->
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst r
      (BV 64 Symbols.Plain.s_crc32 : word) (M13 regs) rom)
      /\ getr r 1 = (0x14240%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = vdata
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
      /\ lkeeps hk regs r.
  Proof using fx mem sp rom Hsp Hstk. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @Hsp; @Hstk; @n; @data; @HF]).
    intros regs vdata n R2 R10 R11. pose proof (u64_range sp). unfold FR in Hsp.
    eexists. split.
    - stepz F_14190 D_14190.
      stepsd F_14194 D_14194 (Z_to_bv 64 (usp - 8)) (getr regs 1) ltac:(okslot).
      stepsd F_14198 D_14198 (Z_to_bv 64 (usp - 16)) (getr regs 8) ltac:(okslot).
      stepsd F_1419c D_1419c (Z_to_bv 64 (usp - 24)) (getr regs 9) ltac:(okslot).
      stepsd F_141a0 D_141a0 (Z_to_bv 64 (usp - 32)) (getr regs 18) ltac:(okslot).
      stepsd F_141a4 D_141a4 (Z_to_bv 64 (usp - 40)) (getr regs 19) ltac:(okslot).
      stepsd F_141a8 D_141a8 (Z_to_bv 64 (usp - 48)) (getr regs 20) ltac:(okslot).
      stepsd F_141ac D_141ac (Z_to_bv 64 (usp - 56)) (getr regs 21) ltac:(okslot).
      stepsd F_141b0 D_141b0 (Z_to_bv 64 (usp - 64)) (getr regs 22) ltac:(okslot).
      stepsd F_141b4 D_141b4 (Z_to_bv 64 (usp - 72)) (getr regs 23) ltac:(okslot).
      stepsd F_141b8 D_141b8 (Z_to_bv 64 (usp - 80)) (getr regs 24) ltac:(okslot).
      stepsd F_141bc D_141bc (Z_to_bv 64 (usp - 88)) (getr regs 25) ltac:(okslot).
      stepsd F_141c0 D_141c0 (Z_to_bv 64 (usp - 96)) (getr regs 26) ltac:(okslot).
      stepsd F_141c4 D_141c4 (Z_to_bv 64 (usp - 104)) (getr regs 27) ltac:(okslot).
      stepz F_141c8 D_141c8. stepz F_141cc D_141cc.
      stepz F_141d0 D_141d0. stepz F_141d4 D_141d4. stepz F_141d8 D_141d8.
      stepz F_141dc D_141dc.
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Ltac ld_slot F D slot vv Hrd :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite zv_addi; rdn_at slot; exact Hrd
      | apply bytes_le_to_Z_8 ]
    | step_simpl; vnorm ].

  Lemma epilogue_run : forall regs M (vra v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word),
    getr regs 2 = Z_to_bv 64 (usp - 112) -> vra = ret ->
    rdn RSEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 vra) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 v8) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 v9) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 v18) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 v19) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 v20) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 v21) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 v22) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 v23) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 80)) 8 = Some (W8 v24) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 88)) 8 = Some (W8 v25) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 96)) 8 = Some (W8 v26) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 104)) 8 = Some (W8 v27) ->
    exists r, msteps RSEGS (mkst regs (0x14480 : word) M rom) (mkst r ret M rom)
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 1 = vra /\ getr r 2 = Z_to_bv 64 usp
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24 /\ getr r 25 = v25
      /\ getr r 26 = v26 /\ getr r 27 = v27
      /\ lkeeps hk regs r.
  Proof using fx sp ret rom Hret. ltac2:(PinC.pin_clear [@fx; @sp; @ret; @rom; @Hret; @Hsp; @mem; @Hstk; @data; @HF]).
    intros regs M vra v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 R2 Hra
           E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
    pose proof (u64_range sp). unfold FR in Hsp.
    eexists. split.
    - stepz F_14420 D_14420.
      ld_slot F_14424 D_14424 (Z_to_bv 64 (usp - 8)) vra E1.
      ld_slot F_14428 D_14428 (Z_to_bv 64 (usp - 16)) v8 E8.
      ld_slot F_1442c D_1442c (Z_to_bv 64 (usp - 24)) v9 E9.
      ld_slot F_14430 D_14430 (Z_to_bv 64 (usp - 32)) v18 E18.
      ld_slot F_14434 D_14434 (Z_to_bv 64 (usp - 40)) v19 E19.
      ld_slot F_14438 D_14438 (Z_to_bv 64 (usp - 48)) v20 E20.
      ld_slot F_1443c D_1443c (Z_to_bv 64 (usp - 56)) v21 E21.
      ld_slot F_14440 D_14440 (Z_to_bv 64 (usp - 64)) v22 E22.
      ld_slot F_14444 D_14444 (Z_to_bv 64 (usp - 72)) v23 E23.
      ld_slot F_14448 D_14448 (Z_to_bv 64 (usp - 80)) v24 E24.
      ld_slot F_1444c D_1444c (Z_to_bv 64 (usp - 88)) v25 E25.
      ld_slot F_14450 D_14450 (Z_to_bv 64 (usp - 96)) v26 E26.
      ld_slot F_14454 D_14454 (Z_to_bv 64 (usp - 104)) v27 E27.
      stepz F_14458 D_14458.
      stepret F_1445c D_1445c ret ltac:(rwR; exact Hra).
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Section InRange.
    Variables (data : word) (n : Z).
    Hypothesis HF : fzH mem sp data n.
    Hypothesis Hapart : bv_unsigned data + n <= bv_unsigned sp - 192.
    Hypothesis CRCZ : S0_crc32_z_stmt.
    Hypothesis CRCW : S0_crc32_stmt.
    Hypothesis CRCW0 : S0_crc32_null_stmt.
    Hypothesis ADLZ : S0_adler32_z_stmt.
    Hypothesis ADLW : S0_adler32_stmt.
    Hypothesis ADLW0 : S0_adler32_null_stmt.

    #[local] Abbreviation udata := (bv_unsigned data).

    Definition D (k : Z) : list Z := bytes_at RSEGS mem udata (Z.to_nat k).
    Definition b0 : Z := byte_at RSEGS mem udata.
    Definition B : Z := if b0 =? 0 then 1 else b0.

    Lemma b0_range : 0 <= b0 < 256.
    Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). unfold b0. apply byte_at_range.
      Qed.
    Lemma B_range : 1 <= B <= 256.
    Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). unfold B. pose proof b0_range.
      destruct (Z.eqb_spec b0 0); lia. Qed.
    Lemma D_bytes : forall k, bytes (D k).
    Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold D, bytes. apply
      bytes_at_range. Qed.
    Lemma D_len : forall k, 0 <= k -> Zlen (D k) = k.
    Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold D, Zlen. rewrite
      bytes_at_length. lia. Qed.
    Lemma D_app : forall a b, 0 <= a -> 0 <= b -> D (a + b) = D a ++ bytes_at RSEGS mem (udata + a) (Z.to_nat b).
    Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold D. apply
      bytes_at_appZ; lia. Qed.

    Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp); pose proof (Fn _ _ _ _ HF);
                   pose proof (Fnw _ _ _ _ HF); pose proof (Fdata _ _ _ _ HF); pose proof B_range;
                   unfold FR in Hsp.

    Section WithM0.
      Variable M0 : word -> option byte.
      Hypothesis HM0f : frame_mod mem M0 (FRR sp).
      Hypothesis HM0i : img_ok M0.

      Definition R80 : list (word * Z) := [(Z_to_bv 64 (usp - 192), 80%Z)].
      Definition MINV (m : word -> option byte) : Prop := frame_mod M0 m R80 /\ img_ok m.

      Lemma minv_M0 : MINV M0.
      Proof using sp M0 HM0i. ltac2:(PinC.pin_clear [@sp; @M0; @HM0i; @mem; @Hstk; @Hsp; @data; @HF]). split; [apply
        frame_mod_refl | exact HM0i]. Qed.

      Lemma minv_img : forall m, MINV m -> img_ok m.
      Proof using sp M0. ltac2:(PinC.pin_clear [@sp; @M0; @mem; @Hstk; @Hsp; @data; @HF]). intros m [_ H]; exact H. Qed.

      Lemma minv_grows : forall m, MINV m -> mem_grows mem m.
      Proof using mem sp M0 HM0f. ltac2:(PinC.pin_clear [@mem; @sp; @M0; @HM0f; @Hstk; @Hsp; @data; @HF]).
        intros m [[_ Hg] _]. destruct HM0f as [_ Hg0]. eapply mem_grows_trans; [exact Hg0 | exact Hg].
      Qed.

      Lemma minv_stk : forall m z (k : nat), MINV m -> usp - 192 <= z -> z + Z.of_nat k <= usp ->
        store_ok RSEGS m (Z_to_bv 64 z) k = true.
      Proof using mem sp Hsp Hstk data n HF Hapart M0 HM0f. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk; @data; @n;
        @HF; @Hapart; @M0; @HM0f]).
        intros m z k HM Hlo Hhi. ranges.
        eapply store_ok_mono; [apply minv_grows; exact HM|].
        eapply (store_ok_sub RSEGS mem (Z_to_bv 64 (usp - FR)) _ (Z.to_nat FR) k);
          [ unfold FR; u_norm; lia | exact Hstk | unfold FR; u_norm; lia | unfold FR; u_norm; lia ].
      Qed.

      Lemma minv_rd : forall m, MINV m -> forall i, 0 <= i < n ->
        exists b : byte, rdn RSEGS m (Z_to_bv 64 (udata + i)) 1 = Some [b].
      Proof using mem sp data n HF M0 HM0f. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @HF; @M0; @HM0f; @Hstk; @Hsp]).
        intros m HM. apply (readable_grows RSEGS mem m udata n); [apply minv_grows; exact HM | exact (Frd _ _ _ _ HF)].
      Qed.

      Lemma minv_rd_off : forall m off k, MINV m -> 0 <= off -> off + k <= n -> forall i, 0 <= i < k ->
        exists b : byte, rdn RSEGS m (Z_to_bv 64 (udata + off + i)) 1 = Some [b].
      Proof using mem sp data n HF M0 HM0f. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @HF; @M0; @HM0f; @Hstk; @Hsp]).
        intros m off k HM Hoff Hk i Hi. rewrite <- Z.add_assoc. apply (minv_rd m HM). lia.
      Qed.

      Lemma minv_bytes : forall m off k, MINV m -> 0 <= off -> 0 <= k -> off + k <= n ->
        bytes_at RSEGS m (udata + off) (Z.to_nat k) = bytes_at RSEGS mem (udata + off) (Z.to_nat k).
      Proof using mem sp Hsp data n HF Hapart M0 HM0f. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @data; @n; @HF; @Hapart;
        @M0; @HM0f; @Hstk]).
        intros m off k [[Ho _] _] Hoff Hk Hn. destruct HM0f as [Ho0 _]. ranges.
        apply bytes_at_ext. intros i Hi.
        assert (E1 : m (Z_to_bv 64 (udata + off + i)) = M0 (Z_to_bv 64 (udata + off + i))).
        { apply Ho. cbn [outside R80]. split; [|exact I]. unfold in_rng. rewrite !u64_lit by lia. lia. }
        rewrite E1. apply Ho0. cbn [outside FRR]. split; [|exact I]. unfold in_rng, FR. rewrite !u64_lit by lia. lia.
      Qed.

      Lemma minv_frame : forall m m' z k, MINV m ->
        frame_mod m m' [(Z_to_bv 64 z, k)] -> usp - 192 <= z -> z + k <= usp - 112 -> 0 <= k -> MINV m'.
      Proof using mem sp Hsp data n HF Hapart M0. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @data; @n; @HF; @Hapart; @M0;
        @Hstk]).
        intros m m' z k [Hf Hi] Hf' Hlo Hhi Hk. ranges.
        pose proof (frame_off_ro mem sp data n HF) as Hro. unfold FR in Hro.
        assert (W : forall a, outside a R80 -> outside a [(Z_to_bv 64 z, k)]).
        { intros a [Ha _]. cbn [outside]. split; [|exact I]. unfold R80, in_rng in *.
          rewrite !u64_lit in Ha |- * by lia. lia. }
        split.
        - eapply frame_mod_trans_same; [exact Hf|]. eapply frame_mod_weaken; [exact W | exact Hf'].
        - intros i Hri. destruct Hf' as [Ho' _]. rewrite Ho'; [apply Hi; exact Hri|].
          cbn [outside]. split; [|exact I]. unfold in_rng, RO_LO, RO_HI in *. rewrite !u64_lit by lia. lia.
      Qed.

      Lemma minv_slot : forall m z, MINV m -> usp - 112 <= z -> z + 8 <= usp ->
        rdn RSEGS m (Z_to_bv 64 z) 8 = rdn RSEGS M0 (Z_to_bv 64 z) 8.
      Proof using mem sp Hsp data n HF Hapart M0. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @data; @n; @HF; @Hapart; @M0;
        @Hstk]).
        intros m z [[Ho _] _] Hlo Hhi. ranges.
        apply rdn_ext; [rewrite u64_lit by lia; change (Z.of_nat 8) with 8; lia|].
        intros x Hx. rewrite u64_lit in Hx by lia. change (Z.of_nat 8) with 8 in Hx.
        apply Ho. cbn [outside R80]. split; [|exact I]. unfold in_rng. rewrite u64_lit by lia. lia.
      Qed.

      Lemma hk_cs : forall r r', keeps_cs r r' -> lkeeps hk r r'.
      Proof using sp rom. ltac2:(PinC.pin_clear [@sp; @rom; @mem; @Hstk; @Hsp; @data; @HF]).
        intros r r' K. eapply lkeeps_incl; [| apply (proj1 (keeps_cs_lkeeps _ _)); exact K].
        unfold hk, callee_saved. intros x Hx. cbn in Hx |- *. (first [solve [liafast_keep_section; tauto] | tauto]).
      Qed.

      Ltac lbu_at F D Hb :=
        chain_step;
        [ reflexivity
        | eapply step_lbu; [exact F | reflexivity | exact D | gres; imm_norm; rwR; rewrite ?zv_addi; rdn_at_hyp Hb ]
        | step_simpl; vnorm ].

      Lemma segB : forall regs m,
        getr regs 10 = Z_to_bv 64 0 ->
        exists r, msteps RSEGS (mkst regs (0x14240 : word) m rom) (mkst r (BV 64 Symbols.Plain.s_adler32 : word) m rom)
          /\ getr r 1 = (0x14254%bv : word) /\ getr r 19 = Z_to_bv 64 0
          /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
          /\ getr r 2 = getr regs 2 /\ getr r 8 = getr regs 8 /\ getr r 9 = getr regs 9
          /\ lkeeps hk regs r.
      Proof using fx rom. ltac2:(PinC.pin_clear [@fx; @rom; @mem; @Hstk; @Hsp; @data; @sp; @HF]).
        intros regs m R10. eexists. split.
        - stepz F_141e0 D_141e0. stepz F_141e4 D_141e4. stepz F_141e8 D_141e8. stepz F_141ec D_141ec.
          stepz F_141f0 D_141f0. apply mst_refl.
        - unfold hk. post.
      Qed.

      Lemma segC : forall regs m (bb : byte) (Bv : Z),
        getr regs 10 = Z_to_bv 64 1 -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
        getr regs 19 = Z_to_bv 64 0 ->
        rdn RSEGS m (Z_to_bv 64 udata) 1 = Some [bb] -> bv_unsigned bb = b0 -> Bv = B ->
        exists r, msteps RSEGS (mkst regs (0x14254 : word) m rom) (mkst r (BV 64 Symbols.Plain.s_f_14bf0 : word) m rom)
          /\ getr r 1 = (0x1428c%bv : word) /\ getr r 10 = Z_to_bv 64 Bv
          /\ getr r 18 = Z_to_bv 64 1 /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 22 = Z_to_bv 64 0
          /\ getr r 26 = Z_to_bv 64 4294967295
          /\ getr r 2 = getr regs 2 /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
          /\ lkeeps hk regs r.
      Proof using fx mem sp rom data n HF. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @data; @n; @HF; @Bv; @Hstk;
        @Hsp]).
        intros regs m bb Bv R10 R8 R9 R19 Hb Hbv HB. ranges. pose proof (u8_rangeZ bb) as Hbb.
        eexists. split.
        - stepz F_141f4 D_141f4. stepz F_141f8 D_141f8. stepz F_141fc D_141fc.
          stepb_ft F_14200 D_14200 ltac:(rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_14204 D_14204. stepz F_14208 D_14208.
          lbu_at F_1420c D_1420c Hb.
          stepi F_14210 D_14210; znorm. zval 4294967295 ltac:(rewrite zv_srli_mod; reflexivity).
          stepz F_14214 D_14214.
          stepi F_14218 D_14218; znorm. zval 0 ltac:(rewrite zv_srli by lia; reflexivity).
          stepi F_1421c D_1421c; znorm. zval (if bv_unsigned bb <? 1 then 1 else 0) ltac:(apply zv_sltiu; lia).
          stepz F_14220 D_14220.
          zval Bv ltac:(f_equal; rewrite HB; unfold B; rewrite <- Hbv;
                        destruct (Z.ltb_spec (bv_unsigned bb) 1), (Z.eqb_spec (bv_unsigned bb) 0); lia).
          stepz F_14224 D_14224. stepz F_14228 D_14228.
          apply mst_refl.
        - unfold hk. post.
      Qed.

      Lemma segD : forall regs m (OP : Z),
        getr regs 10 = Z_to_bv 64 OP -> getr regs 8 = Z_to_bv 64 n -> getr regs 22 = Z_to_bv 64 0 ->
        0 <= OP < two32 ->
        exists r, msteps RSEGS (mkst regs (0x1428c : word) m rom) (mkst r (0x142a0 : word) m rom)
          /\ getr r 25 = Z_to_bv 64 0 /\ getr r 21 = Z_to_bv 64 OP /\ getr r 19 = Z_to_bv 64 n
          /\ getr r 23 = Z_to_bv 64 0
          /\ getr r 2 = getr regs 2 /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = getr regs 9
          /\ getr r 18 = getr regs 18 /\ getr r 20 = getr regs 20 /\ getr r 22 = Z_to_bv 64 0
          /\ getr r 26 = getr regs 26
          /\ lkeeps hk regs r.
      Proof using fx mem sp rom data n HF. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @data; @n; @HF; @Hstk; @Hsp]).
        intros regs m OP R10 R8 R22 HOP. ranges.
        eexists. split.
        - stepz F_1422c D_1422c. stepz F_14230 D_14230. stepz F_14234 D_14234.
          rewrite (mod_small_32 OP) by lia.
          stepz F_14238 D_14238. rewrite (mod_small_32 n), (sx32_small n) by lia.
          stepz F_1423c D_1423c.
          apply mst_refl.
        - unfold hk. post.
      Qed.

      Section LOOPS.
        Variables (Bv OPv : Z).
        Hypothesis HBv : Bv = B.
        Hypothesis HOPv : OPv = crc32_combine_gen Bv.

        Lemma Bv_range : 1 <= Bv <= 256.
        Proof using mem data Bv HBv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @HBv; @Hstk; @Hsp; @sp; @HF]). rewrite
          HBv. apply B_range. Qed.
        Lemma OPv_range : 0 <= OPv < two32.
        Proof using Bv OPv HOPv. ltac2:(PinC.pin_clear [@Bv; @OPv; @HOPv; @mem; @Hstk; @Hsp; @data; @sp; @HF]). rewrite
          HOPv. apply crc32_combine_gen_range. Qed.
        Lemma OPv_nz : OPv mod two32 <> 0.
        Proof using mem data Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @OPv; @HBv; @HOPv; @Hstk; @Hsp;
          @sp; @HF]). rewrite HOPv. pose proof Bv_range. apply crc32_combine_gen_nz. lia. Qed.

        Definition CH (off k : Z) : list Z := bytes_at RSEGS mem (udata + off) (Z.to_nat k).
        Lemma CH_bytes : forall off k, bytes (CH off k).
        Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold CH, bytes.
          apply bytes_at_range. Qed.
        Lemma CH_len : forall off k, 0 <= k -> Zlen (CH off k) = k.
        Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold CH, Zlen.
          rewrite bytes_at_length. lia. Qed.
        Lemma D_CH : forall off k, 0 <= off -> 0 <= k -> D (off + k) = D off ++ CH off k.
        Proof using mem data. ltac2:(PinC.pin_clear [@mem; @data; @Hstk; @Hsp; @sp; @HF]). intros. unfold CH. apply
          D_app; lia. Qed.

        Definition CRH (r : bvmap 5 word) (off C : Z) : Prop :=
          getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\
          getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\
          getr r 21 = Z_to_bv 64 OPv /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295 /\
          getr r 25 = Z_to_bv 64 off /\ getr r 23 = Z_to_bv 64 C.

        Lemma crc_exit : forall regs m off C,
          CRH regs off C -> 0 <= off <= n -> n < off + Bv -> 0 <= C < two32 ->
          exists r, msteps RSEGS (mkst regs (0x142a0 : word) m rom) (mkst r (0x14320 : word) m rom)
            /\ getr r 10 = Z_to_bv 64 off /\ getr r 23 = Z_to_bv 64 C
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk regs r.
        Proof using fx mem sp rom data n HF Bv OPv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @data; @n; @HF;
          @Bv; @OPv; @HBv; @Hstk; @Hsp]).
          intros regs m off C (R2 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R26 & R25 & R23) Hoff Hexit HC.
          ranges. pose proof Bv_range.
          eexists. split.
          - stepz F_14240 D_14240. stepz F_14244 D_14244.
            rewrite (mod_small_32 (off + Bv)), (sx32_small (off + Bv)) by lia.
            stepz F_14248 D_14248. stepz F_1424c D_1424c. rewrite (mod_small_32 off) by lia.
            stepb_tk F_14250 D_14250 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
            apply mst_refl.
          - unfold hk. post.
        Qed.

        Lemma crc_iter : forall regs m off C,
          CRH regs off C -> MINV m -> 0 <= off -> off + Bv <= n -> C = crc32_spec 0 (D off) ->
          exists r m', msteps RSEGS (mkst regs (0x142a0 : word) m rom) (mkst r (0x142a0 : word) m' rom)
            /\ CRH r (off + Bv) (crc32_spec 0 (D (off + Bv))) /\ MINV m' /\ lkeeps hk regs r.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart CRCZ M0 HM0f Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@fx;
          @mem; @sp; @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @CRCZ; @M0; @HM0f; @Bv; @OPv; @HBv; @HOPv]).
          intros regs m off C (R2 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R26 & R25 & R23) HM Hoff Hin HC.
          ranges. pose proof Bv_range as HB'. pose proof OPv_range as HOP'. pose proof OPv_nz as HOPnz.
          assert (HCr : 0 <= C < two32) by (rewrite HC; apply crc32_spec_range, D_bytes).
          assert (S1 : exists r, msteps RSEGS (mkst regs (0x142a0 : word) m rom) (mkst r
            (BV 64 Symbols.Plain.s_crc32_z : word) m rom)
            /\ getr r 1 = (0x142c8%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 OPv
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ getr r 25 = Z_to_bv 64 (off + Bv) /\ getr r 23 = Z_to_bv 64 C /\ getr r 24 = Z_to_bv 64 (udata + off)
            /\ lkeeps hk regs r).
          { eexists. split.
            - stepz F_14240 D_14240. stepz F_14244 D_14244.
              rewrite (mod_small_32 (off + Bv)), (sx32_small (off + Bv)) by lia.
              stepz F_14248 D_14248. stepz F_1424c D_1424c. rewrite (mod_small_32 off) by lia.
              stepb_ft F_14250 D_14250 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
              stepz F_14254 D_14254. stepz F_14258 D_14258. stepz F_1425c D_1425c. stepz F_14260 D_14260.
              stepz F_14264 D_14264.
              apply mst_refl.
            - unfold hk. post. }
          destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A20 & A21 & A22 & A26 & A25 & A23 & A24 & K1).
          destruct (CRCZ r1 m rom (0x142c8%bv : word) (usp - 112) 0 (udata + off) Bv
                      A1 ltac:(apply ret_ok_even; reflexivity) A2 A10 A11 A12
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply (minv_stk m); [exact HM | lia | change (Z.of_nat 80) with 80; lia])
                      ltac:(intros _; lia) ltac:(apply minv_img; exact HM)
                      ltac:(apply (minv_rd_off m off Bv HM); lia))
            as (r2 & m2 & M2 & V2 & K2 & F2).
          rewrite (minv_bytes m off Bv HM) in V2 by lia. change (bytes_at RSEGS mem (udata + off) (Z.to_nat Bv)) with (CH off Bv) in V2.
          set (crc3 := crc32_z_model (udata + off) 0 (CH off Bv)) in V2.
          assert (Hc3 : 0 <= crc3 < two32) by (subst crc3; apply crc32_z_model_range, CH_bytes).
          assert (HM2 : MINV m2) by (eapply (minv_frame m m2); [exact HM | exact F2 | lia | lia | lia]).
          assert (S3 : exists r, msteps RSEGS (mkst r2 (0x142c8%bv : word) m2 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14ca4 : word) m2 rom)
            /\ getr r 1 = (0x142d8%bv : word) /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 crc3
            /\ getr r 12 = Z_to_bv 64 OPv
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
            /\ getr r 21 = Z_to_bv 64 OPv /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ getr r 25 = Z_to_bv 64 (off + Bv) /\ getr r 23 = Z_to_bv 64 C /\ getr r 24 = Z_to_bv 64 (udata + off)
            /\ lkeeps hk r2 r).
          { pose proof (K2 2%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B2. pose proof (K2 8%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B8.
            pose proof (K2 9%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B9. pose proof (K2 18%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B18.
            pose proof (K2 19%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B19. pose proof (K2 20%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B20.
            pose proof (K2 21%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B21. pose proof (K2 22%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B22.
            pose proof (K2 23%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B23. pose proof (K2 24%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B24.
            pose proof (K2 25%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B25. pose proof (K2 26%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as B26.
            rewrite A2 in B2. rewrite A8 in B8. rewrite A9 in B9. rewrite A18 in B18. rewrite A19 in B19.
            rewrite A20 in B20. rewrite A21 in B21. rewrite A22 in B22. rewrite A23 in B23. rewrite A24 in B24.
            rewrite A25 in B25. rewrite A26 in B26.
            eexists. split.
            - stepz F_14268 D_14268. rewrite <- (mod32_land crc3), (mod_small_32 crc3) by lia.
              stepz F_1426c D_1426c. stepz F_14270 D_14270. stepz F_14274 D_14274.
              apply mst_refl.
            - unfold hk. post. }
          destruct S3 as (r3 & M3 & B1 & B10 & B11 & B12 & B2 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B26 & B25 & B23 & B24 & K3).
          destruct (cop_run m2 rom (0x142d8%bv : word) ltac:(apply ret_ok_even; reflexivity) r3 C crc3 OPv
                      B1 B10 B11 B12 HCr ltac:(lia) ltac:(lia) HOPnz) as (r4 & M4 & V4 & K4).
          set (crc4 := crc32_combine_op C crc3 OPv) in V4.
          assert (Hc4 : 0 <= crc4 < two32) by (subst crc4; apply crc32_combine_op_range; lia).
          assert (S5 : exists r, msteps RSEGS (mkst r4 (0x142d8%bv : word) m2 rom) (mkst r
            (BV 64 Symbols.Plain.s_crc32_z : word) m2 rom)
            /\ getr r 1 = (0x142f0%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 OPv
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ getr r 25 = Z_to_bv 64 (off + Bv) /\ getr r 27 = Z_to_bv 64 crc4 /\ getr r 24 = Z_to_bv 64 (udata + off)
            /\ lkeeps hk r4 r).
          { pose proof (K4 2%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C2. pose proof (K4 8%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C8.
            pose proof (K4 9%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C9. pose proof (K4 18%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C18.
            pose proof (K4 19%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C19. pose proof (K4 20%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C20.
            pose proof (K4 21%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C21. pose proof (K4 22%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C22.
            pose proof (K4 23%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C23. pose proof (K4 24%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C24.
            pose proof (K4 25%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C25. pose proof (K4 26%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as C26.
            rewrite B2 in C2. rewrite B8 in C8. rewrite B9 in C9. rewrite B18 in C18. rewrite B19 in C19.
            rewrite B20 in C20. rewrite B21 in C21. rewrite B22 in C22. rewrite B23 in C23. rewrite B24 in C24.
            rewrite B25 in C25. rewrite B26 in C26.
            eexists. split.
            - stepz F_14278 D_14278. stepz F_1427c D_1427c. rewrite (mod_small_32 crc4) by lia.
              stepz F_14280 D_14280. stepz F_14284 D_14284. stepz F_14288 D_14288. stepz F_1428c D_1428c.
              apply mst_refl.
            - unfold hk. post. }
          destruct S5 as (r5 & M5 & C1 & C2 & C10 & C11 & C12 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C26 & C25 & C27 & C24 & K5).
          destruct (CRCZ r5 m2 rom (0x142f0%bv : word) (usp - 112) C (udata + off) Bv
                      C1 ltac:(apply ret_ok_even; reflexivity) C2 C10 C11 C12
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply (minv_stk m2); [exact HM2 | lia | change (Z.of_nat 80) with 80; lia])
                      ltac:(intros _; lia) ltac:(apply minv_img; exact HM2)
                      ltac:(apply (minv_rd_off m2 off Bv HM2); lia))
            as (r6 & m6 & M6 & V6 & K6 & F6).
          rewrite (minv_bytes m2 off Bv HM2) in V6 by lia. change (bytes_at RSEGS mem (udata + off) (Z.to_nat Bv)) with (CH off Bv) in V6.
          assert (HM6 : MINV m6) by (eapply (minv_frame m2 m6); [exact HM2 | exact F6 | lia | lia | lia]).
          assert (E1 : crc32_z_model (udata + off) C (CH off Bv) = crc4).
          { subst crc4 crc3. rewrite HOPv.
            replace (crc32_combine_gen Bv) with (crc32_combine_gen (Zlen (CH off Bv))) by (rewrite CH_len by lia; reflexivity).
            apply harness_assert1; [apply CH_bytes | exact HCr | rewrite CH_len by lia; lia]. }
          rewrite E1 in V6.
          assert (S7 : exists r, msteps RSEGS (mkst r6 (0x142f0%bv : word) m6 rom) (mkst r (0x142a0 : word) m6 rom)
            /\ CRH r (off + Bv) crc4 /\ lkeeps hk r6 r).
          { pose proof (K6 2%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E2. pose proof (K6 8%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E8.
            pose proof (K6 9%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E9. pose proof (K6 18%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E18.
            pose proof (K6 19%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E19. pose proof (K6 20%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E20.
            pose proof (K6 21%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E21. pose proof (K6 22%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E22.
            pose proof (K6 25%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E25. pose proof (K6 26%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E26.
            pose proof (K6 27%bv ltac:(cbv; (first [solve [liafast_keep_section; tauto] | tauto]))) as E27.
            rewrite C2 in E2. rewrite C8 in E8. rewrite C9 in E9. rewrite C18 in E18. rewrite C19 in E19.
            rewrite C20 in E20. rewrite C21 in E21. rewrite C22 in E22. rewrite C25 in E25. rewrite C26 in E26.
            rewrite C27 in E27.
            eexists. split.
            - stepz F_14290 D_14290. stepz F_14294 D_14294. rewrite (mod_small_32 crc4) by lia.
              stepz F_14298 D_14298.
              stepb_tk F_1429c D_1429c ltac:(rwR; apply c_eq_refl).
              apply mst_refl.
            - unfold CRH, hk. post. }
          destruct S7 as (r7 & M7 & H7 & K7).
          exists r7, m6. split; [|split; [|split]].
          - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
            eapply msteps_trans; [exact M3|]. eapply msteps_trans; [exact M4|].
            eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|]. exact M7.
          - replace (crc32_spec 0 (D (off + Bv))) with crc4; [exact H7|].
            subst crc4. rewrite <- E1. rewrite HC, D_CH by lia.
            apply harness_crc_stream; [apply D_bytes | apply CH_bytes].
          - exact HM6.
          - intros x Hx. rewrite (K7 x Hx). rewrite (K6 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])).
            rewrite (K5 x Hx). rewrite (K4 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])).
            rewrite (K3 x Hx). rewrite (K2 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
        Qed.

        Lemma crc_loop : forall (k : nat) regs m off,
          CRH regs off (crc32_spec 0 (D off)) -> MINV m -> 0 <= off ->
          off + Z.of_nat k * Bv <= n < off + (Z.of_nat k + 1) * Bv ->
          exists r m', msteps RSEGS (mkst regs (0x142a0 : word) m rom) (mkst r (0x14320 : word) m' rom)
            /\ MINV m' /\ lkeeps hk regs r
            /\ getr r 10 = Z_to_bv 64 (off + Z.of_nat k * Bv)
            /\ getr r 23 = Z_to_bv 64 (crc32_spec 0 (D (off + Z.of_nat k * Bv)))
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart CRCZ M0 HM0f Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@fx;
          @mem; @sp; @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @CRCZ; @M0; @HM0f; @Bv; @OPv; @HBv; @HOPv]).
          induction k as [|k IH]; intros regs m off HR HM Hoff Hk.
          - change (Z.of_nat 0) with 0 in *. pose proof Bv_range.
            assert (HCr : 0 <= crc32_spec 0 (D off) < two32) by (apply crc32_spec_range, D_bytes).
            destruct (crc_exit regs m off _ HR ltac:(lia) ltac:(lia) HCr)
              as (r & M & V10 & V23 & V2 & V8 & V9 & V18 & V19 & V20 & V22 & V26 & K).
            exists r, m. rewrite Z.mul_0_l, Z.add_0_r.
            split; [exact M|]. split; [exact HM|]. split; [exact K|]. repeat split; assumption.
          - pose proof Bv_range.
            assert (Hk' : off + Bv + Z.of_nat k * Bv <= n < off + Bv + (Z.of_nat k + 1) * Bv) by (rewrite Nat2Z.inj_succ in Hk; lia).
            destruct (crc_iter regs m off _ HR HM Hoff ltac:(lia) eq_refl) as (r1 & m1 & M1 & HR1 & HM1 & K1).
            destruct (IH r1 m1 (off + Bv) HR1 HM1 ltac:(lia) Hk')
              as (r & m' & M & HM' & K & V10 & V23 & V2 & V8 & V9 & V18 & V19 & V20 & V22 & V26).
            exists r, m'. replace (off + Z.of_nat (S k) * Bv) with (off + Bv + Z.of_nat k * Bv) by lia.
            split; [eapply msteps_trans; [exact M1 | exact M]|].
            split; [exact HM'|]. split; [eapply lkeeps_trans; [exact K1 | exact K]|].
            repeat split; assumption.
        Qed.

        Ltac xfer K H H2 :=
          lazymatch type of K with keeps_cs ?ra ?rb =>
            lazymatch type of H with getr _ ?i = ?v =>
              assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
            end
          end.

        Ltac retok := apply ret_ok_even; reflexivity.

        Lemma phase2 : forall regs m offq,
          getr regs 10 = Z_to_bv 64 offq -> getr regs 23 = Z_to_bv 64 (crc32_spec 0 (D offq)) ->
          getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
          getr regs 18 = Z_to_bv 64 1 -> getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 Bv ->
          getr regs 22 = Z_to_bv 64 0 -> getr regs 26 = Z_to_bv 64 4294967295 ->
          MINV m -> 0 <= offq <= n -> n - offq < Bv -> n mod Bv = n - offq ->
          exists r m', msteps RSEGS (mkst regs (0x14320 : word) m rom) (mkst r (0x143e0 : word) m' rom)
            /\ MINV m' /\ lkeeps hk regs r
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
            /\ getr r 21 = Z_to_bv 64 (n - offq) /\ getr r 26 = Z_to_bv 64 4294967295.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart CRCZ CRCW M0 HM0f Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem;
          @sp; @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @CRCZ; @CRCW; @M0; @HM0f; @Bv; @HBv]).
          intros regs m offq R10 R23 R2 R8 R9 R18 R19 R20 R22 R26 HM Hoff HT Hmod.
          ranges. pose proof Bv_range as HB'.
          set (C := crc32_spec 0 (D offq)) in R23.
          assert (HCr : 0 <= C < two32) by (subst C; apply crc32_spec_range, D_bytes).
          set (T := n - offq) in *.
          assert (S1 : exists r, msteps RSEGS (mkst regs (0x14320 : word) m rom) (mkst r
            (BV 64 Symbols.Plain.s_crc32_z : word) m rom)
            /\ getr r 1 = (0x14334%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 (udata + offq) /\ getr r 12 = Z_to_bv 64 T
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk regs r).
          { eexists. split.
            - stepz F_142c0 D_142c0.
              stepi F_142c4 D_142c4. 1: gres; rwR; rewrite u64_lit by lia; lia. znorm.
              zval T ltac:(unfold v_remu; rewrite !u64_lit by lia; rewrite Hmod; reflexivity).
              stepz F_142c8 D_142c8. stepz F_142cc D_142cc. stepz F_142d0 D_142d0.
              apply mst_refl.
            - unfold hk. post. }
          destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A20 & A21 & A22 & A26 & K1).
          destruct (CRCZ r1 m rom (0x14334%bv : word) (usp - 112) C (udata + offq) T
                      A1 ltac:(retok) A2 A10 A11 A12
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply (minv_stk m); [exact HM | lia | change (Z.of_nat 80) with 80; lia])
                      ltac:(intros _; lia) ltac:(apply minv_img; exact HM)
                      ltac:(apply (minv_rd_off m offq T HM); lia))
            as (r2 & m2 & M2 & V2 & K2 & F2).
          rewrite (minv_bytes m offq T HM) in V2 by lia. change (bytes_at RSEGS mem (udata + offq) (Z.to_nat T)) with (CH offq T) in V2.
          assert (ECRC : crc32_z_model (udata + offq) C (CH offq T) = crc32_spec 0 (D n)).
          { subst C. replace (D n) with (D (offq + T)) by (f_equal; lia). rewrite D_CH by lia.
            apply harness_crc_stream; [apply D_bytes | apply CH_bytes]. }
          rewrite ECRC in V2. set (CRC := crc32_spec 0 (D n)) in V2.
          assert (HCRC : 0 <= CRC < two32) by (subst CRC; apply crc32_spec_range, D_bytes).
          assert (HM2 : MINV m2) by (eapply (minv_frame m m2); [exact HM | exact F2 | lia | lia | lia]).
          xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A18 B18. xfer K2 A19 B19. xfer K2 A20 B20.
          xfer K2 A21 B21. xfer K2 A22 B22. xfer K2 A26 B26.
          assert (S3 : exists r, msteps RSEGS (mkst r2 (0x14334%bv : word) m2 rom) (mkst r
            (BV 64 Symbols.Plain.s_crc32 : word) m2 rom)
            /\ getr r 1 = (0x1434c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 udata /\ getr r 12 = Z_to_bv 64 n
            /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 (sx32 CRC)
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r2 r).
          { eexists. split.
            - stepz F_142d4 D_142d4. stepz F_142d8 D_142d8. rewrite (mod_small_32 CRC) by lia.
              stepz F_142dc D_142dc. stepz F_142e0 D_142e0. stepz F_142e4 D_142e4. stepz F_142e8 D_142e8.
              apply mst_refl.
            - unfold hk. post. }
          destruct S3 as (r3 & M3 & B1 & B2' & B10 & B11 & B12 & B23 & B24 & B8' & B9' & B18' & B19' & B20' & B21' & B22' & B26' & K3).
          destruct (CRCW r3 m2 rom (0x1434c%bv : word) (usp - 112) 0 udata n n
                      B1 ltac:(retok) B2' B10 B11 B12
                      ltac:(lia) ltac:(rewrite Z.mod_small; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply (minv_stk m2); [exact HM2 | lia | change (Z.of_nat 80) with 80; lia])
                      ltac:(intros _; lia) ltac:(apply minv_img; exact HM2)
                      (minv_rd m2 HM2))
            as (r4 & m4 & M4 & V4 & K4 & F4).
          rewrite <- (Z.add_0_r udata) in V4. rewrite (minv_bytes m2 0 n HM2) in V4 by lia.
          rewrite (Z.add_0_r udata) in V4. change (bytes_at RSEGS mem udata (Z.to_nat n)) with (D n) in V4.
          rewrite (crc32_z_model_spec udata 0 (D n) (D_bytes n)) in V4. fold CRC in V4.
          assert (HM4 : MINV m4) by (eapply (minv_frame m2 m4); [exact HM2 | exact F4 | lia | lia | lia]).
          xfer K4 B2' C2. xfer K4 B8' C8. xfer K4 B9' C9. xfer K4 B18' C18. xfer K4 B19' C19. xfer K4 B20' C20.
          xfer K4 B21' C21. xfer K4 B22' C22. xfer K4 B26' C26. xfer K4 B23 C23. xfer K4 B24 C24.
          assert (S5 : exists r, msteps RSEGS (mkst r4 (0x1434c%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14d18 : word) m4 rom)
            /\ getr r 1 = (0x1436c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r4 r).
          { eexists. split.
            - stepz F_142ec D_142ec. rewrite (mod_small_32 CRC) by lia.
              stepb_ft F_142f0 D_142f0 ltac:(rwR; apply c_eq_refl).
              stepz F_142f4 D_142f4. rewrite <- (mod32_land CRC), (mod_small_32 CRC) by lia.
              stepz F_142f8 D_142f8. rewrite <- (mod32_land CRC), (mod_small_32 CRC) by lia.
              stepz F_142fc D_142fc. stepz F_14300 D_14300. stepz F_14304 D_14304. stepz F_14308 D_14308.
              apply mst_refl.
            - unfold hk. post. }
          destruct S5 as (r5 & M5 & C1 & D2 & D10 & D11 & D12 & D22 & D23 & D8 & D9 & D18 & D19 & D20 & D21 & D26 & K5).
          destruct (comb_run m4 rom (0x1436c%bv : word) ltac:(retok) ltac:(apply minv_img; exact HM4)
                      r5 CRC CRC n C1 D10 D11 D12 HCRC ltac:(lia) ltac:(lia)) as (r6 & M6 & V6 & K6).
          set (X1 := crc32_combine CRC CRC n) in V6.
          xfer K6 D2 E2. xfer K6 D8 E8. xfer K6 D9 E9. xfer K6 D18 E18. xfer K6 D19 E19. xfer K6 D20 E20.
          xfer K6 D21 E21. xfer K6 D22 E22. xfer K6 D23 E23. xfer K6 D26 E26.
          assert (S7 : exists r, msteps RSEGS (mkst r6 (0x1436c%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14d18 : word) m4 rom)
            /\ getr r 1 = (0x14380%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 X1
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r6 r).
          { eexists. split.
            - stepz F_1430c D_1430c. stepz F_14310 D_14310. stepz F_14314 D_14314. stepz F_14318 D_14318.
              stepz F_1431c D_1431c. apply mst_refl.
            - unfold hk. post. }
          destruct S7 as (r7 & M7 & E1 & F2' & F10 & F11 & F12 & F22 & F23 & F24 & F8 & F9 & F18 & F19 & F20 & F21 & F26 & K7).
          destruct (comb_run m4 rom (0x14380%bv : word) ltac:(retok) ltac:(apply minv_img; exact HM4)
                      r7 CRC CRC n E1 F10 F11 F12 HCRC ltac:(lia) ltac:(lia)) as (r8 & M8 & V8 & K8).
          fold X1 in V8.
          xfer K8 F2' G2. xfer K8 F8 G8. xfer K8 F9 G9. xfer K8 F18 G18. xfer K8 F19 G19. xfer K8 F20 G20.
          xfer K8 F21 G21. xfer K8 F22 G22. xfer K8 F23 G23. xfer K8 F24 G24. xfer K8 F26 G26.
          assert (S9 : exists r, msteps RSEGS (mkst r8 (0x14380%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14bf0 : word) m4 rom)
            /\ getr r 1 = (0x1438c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 n
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r8 r).
          { eexists. split.
            - stepb_ft F_14320 D_14320 ltac:(rwR; apply c_eq_refl).
              stepz F_14324 D_14324. stepz F_14328 D_14328. apply mst_refl.
            - unfold hk. post. }
          destruct S9 as (r9 & M9 & G1 & H2' & H10 & H22 & H23 & H8 & H9 & H18 & H19 & H20 & H21 & H26 & K9).
          destruct (gen_run m4 rom (0x1438c%bv : word) ltac:(retok) ltac:(apply minv_img; exact HM4)
                      r9 n G1 H10 ltac:(lia)) as (r10 & M10 & V10 & K10).
          rewrite (gen_fold n ltac:(lia)) in V10. set (OP2 := crc32_combine_gen n) in V10.
          assert (HOP2 : 0 <= OP2 < two32) by (subst OP2; apply crc32_combine_gen_range).
          assert (HOP2nz : OP2 mod two32 <> 0) by (subst OP2; apply crc32_combine_gen_nz; lia).
          xfer K10 H2' I2. xfer K10 H8 I8. xfer K10 H9 I9. xfer K10 H18 I18. xfer K10 H19 I19. xfer K10 H20 I20.
          xfer K10 H21 I21. xfer K10 H22 I22. xfer K10 H23 I23. xfer K10 H26 I26.
          assert (S11 : exists r, msteps RSEGS (mkst r10 (0x1438c%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14ca4 : word) m4 rom)
            /\ getr r 1 = (0x143a0%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r10 r).
          { eexists. split.
            - stepz F_1432c D_1432c. rewrite <- (mod32_land OP2), (mod_small_32 OP2) by lia.
              stepz F_14330 D_14330. stepz F_14334 D_14334. stepz F_14338 D_14338. stepz F_1433c D_1433c.
              apply mst_refl.
            - unfold hk. post. }
          destruct S11 as (r11 & M11 & I1 & J2 & J10 & J11 & J12 & J22 & J23 & J24 & J8 & J9 & J18 & J19 & J20 & J21 & J26 & K11).
          destruct (cop_run m4 rom (0x143a0%bv : word) ltac:(retok) r11 CRC CRC OP2 I1 J10 J11 J12 HCRC ltac:(lia) ltac:(lia) HOP2nz)
            as (r12 & M12 & V12 & K12).
          set (Y := crc32_combine_op CRC CRC OP2) in V12.
          xfer K12 J2 L2. xfer K12 J8 L8. xfer K12 J9 L9. xfer K12 J18 L18. xfer K12 J19 L19. xfer K12 J20 L20.
          xfer K12 J21 L21. xfer K12 J22 L22. xfer K12 J23 L23. xfer K12 J24 L24. xfer K12 J26 L26.
          assert (S13 : exists r, msteps RSEGS (mkst r12 (0x143a0%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14ca4 : word) m4 rom)
            /\ getr r 1 = (0x143b4%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2 /\ getr r 25 = Z_to_bv 64 Y
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r12 r).
          { eexists. split.
            - stepz F_14340 D_14340. stepz F_14344 D_14344. stepz F_14348 D_14348. stepz F_1434c D_1434c.
              stepz F_14350 D_14350. apply mst_refl.
            - unfold hk. post. }
          destruct S13 as (r13 & M13 & L1 & N2 & N10 & N11 & N12 & N22 & N23 & N24 & N25 & N8 & N9 & N18 & N19 & N20 & N21 & N26 & K13).
          destruct (cop_run m4 rom (0x143b4%bv : word) ltac:(retok) r13 CRC CRC OP2 L1 N10 N11 N12 HCRC ltac:(lia) ltac:(lia) HOP2nz)
            as (r14 & M14 & V14 & K14).
          fold Y in V14.
          xfer K14 N2 O2. xfer K14 N8 O8. xfer K14 N9 O9. xfer K14 N18 O18. xfer K14 N19 O19. xfer K14 N20 O20.
          xfer K14 N21 O21. xfer K14 N22 O22. xfer K14 N23 O23. xfer K14 N24 O24. xfer K14 N25 O25. xfer K14 N26 O26.
          assert (S15 : exists r, msteps RSEGS (mkst r14 (0x143b4%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14d18 : word) m4 rom)
            /\ getr r 1 = (0x143c8%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
            /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r14 r).
          { eexists. split.
            - stepb_ft F_14354 D_14354 ltac:(rwR; apply c_eq_refl).
              stepz F_14358 D_14358. stepz F_1435c D_1435c. stepz F_14360 D_14360. stepz F_14364 D_14364.
              apply mst_refl.
            - unfold hk. post. }
          destruct S15 as (r15 & M15 & O1 & P2 & P10 & P11 & P12 & P22 & P23 & P24 & P8 & P9 & P18 & P19 & P20 & P21 & P26 & K15).
          destruct (comb_run m4 rom (0x143c8%bv : word) ltac:(retok) ltac:(apply minv_img; exact HM4)
                      r15 CRC CRC n O1 P10 P11 P12 HCRC ltac:(lia) ltac:(lia)) as (r16 & M16 & V16 & K16).
          fold X1 in V16.
          xfer K16 P2 Q2. xfer K16 P8 Q8. xfer K16 P9 Q9. xfer K16 P18 Q18. xfer K16 P19 Q19. xfer K16 P20 Q20.
          xfer K16 P21 Q21. xfer K16 P22 Q22. xfer K16 P23 Q23. xfer K16 P24 Q24. xfer K16 P26 Q26.
          assert (S17 : exists r, msteps RSEGS (mkst r16 (0x143c8%bv : word) m4 rom) (mkst r
            (BV 64 Symbols.Plain.s_f_14ca4 : word) m4 rom)
            /\ getr r 1 = (0x143dc%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
            /\ getr r 25 = Z_to_bv 64 X1
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r16 r).
          { eexists. split.
            - stepz F_14368 D_14368. stepz F_1436c D_1436c. stepz F_14370 D_14370. stepz F_14374 D_14374.
              stepz F_14378 D_14378. apply mst_refl.
            - unfold hk. post. }
          destruct S17 as (r17 & M17 & Q1 & U2 & U10 & U11 & U12 & U25 & U8 & U9 & U18 & U19 & U20 & U21 & U26 & K17).
          destruct (cop_run m4 rom (0x143dc%bv : word) ltac:(retok) r17 CRC CRC OP2 Q1 U10 U11 U12 HCRC ltac:(lia) ltac:(lia) HOP2nz)
            as (r18 & M18 & V18 & K18).
          fold Y in V18.
          assert (E5 : X1 = Y) by (subst X1 Y OP2; apply harness_assert5; reflexivity).
          xfer K18 U2 Wv2. xfer K18 U8 Wv8. xfer K18 U9 Wv9. xfer K18 U18 Wv18. xfer K18 U19 Wv19. xfer K18 U20 Wv20.
          xfer K18 U21 Wv21. xfer K18 U25 Wv25. xfer K18 U26 Wv26.
          assert (S19 : exists r, msteps RSEGS (mkst r18 (0x143dc%bv : word) m4 rom) (mkst r (0x143e0 : word) m4 rom)
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
            /\ getr r 21 = Z_to_bv 64 T /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk r18 r).
          { eexists. split.
            - stepb_ft F_1437c D_1437c ltac:(rwR; rewrite E5; apply c_eq_refl). apply mst_refl.
            - unfold hk. post. }
          destruct S19 as (r19 & M19 & X2 & X8 & X9 & X18 & X19 & X20 & X21 & X26 & K19).
          exists r19, m4. split.
          { eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
            eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
            eapply msteps_trans; [exact M7|]. eapply msteps_trans; [exact M8|]. eapply msteps_trans; [exact M9|].
            eapply msteps_trans; [exact M10|]. eapply msteps_trans; [exact M11|]. eapply msteps_trans; [exact M12|].
            eapply msteps_trans; [exact M13|]. eapply msteps_trans; [exact M14|]. eapply msteps_trans; [exact M15|].
            eapply msteps_trans; [exact M16|]. eapply msteps_trans; [exact M17|]. eapply msteps_trans; [exact M18|].
            exact M19. }
          split; [exact HM4|]. split.
          { intros x Hx.
            rewrite (K19 x Hx). rewrite (K18 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K17 x Hx).
            rewrite (K16 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K15 x Hx).
            rewrite (K14 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K13 x Hx).
            rewrite (K12 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K11 x Hx).
            rewrite (K10 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K9 x Hx).
            rewrite (K8 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K7 x Hx).
            rewrite (K6 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K5 x Hx).
            rewrite (K4 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K3 x Hx).
            rewrite (K2 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx). }
          repeat split; assumption.
        Qed.
      End LOOPS.
    End WithM0.
  End InRange.
End MAIN.
End FXG.
End S0FuzzH1.

Module S0Fuzz_adlerA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0FuzzBase S0Fuzz_code FuzzAdlerLib.
Import LiaFast.
Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 byte_at.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Definition KA : list reg := [1; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition LD : list reg := [1; 2; 3; 4; 7; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 12; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
Definition LB : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 12; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29]%bv.

Definition AMREF : Z := 73504.
Definition AMREF2 : Z := 73404.

Section ADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof using m adr0 len0 Hrd. ltac2:(PinC.pin_clear [@m; @adr0; @len0; @Hrd]).
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof using m. ltac2:(PinC.pin_clear [@m]). intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof using m Himg. ltac2:(PinC.pin_clear [@m; @Himg]). apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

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
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_adler32_z : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ keeps_cs regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs retw a Hret R1 R10 R11 R12 Ha Hl.
    destruct (rd1 adr0 ltac:(lia)) as (b0 & Hb0 & Eb0).
    pose proof (BA_range adr0) as Hb. pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split; [|split].
    - stepz F_14d68 D_14d68. rewrite (hi16_machine a) by lia.
      stepz F_14d6c D_14d6c.
      stepz F_14d70 D_14d70.
      stepi F_14d74 D_14d74; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_ft F_14d78 D_14d78 ltac:(condZ).
      lbu_pl F_14d7c D_14d7c Hb0 Eb0.
      stepz F_14d80 D_14d80. stepz F_14d84 D_14d84. stepz F_14d88 D_14d88. stepz F_14d8c D_14d8c.
      stepz F_14d90 D_14d90.
      stepi F_14d94 D_14d94; znorm. rewrite (zv_sltu 65520 (lo16 a + BA adr0)) by lia.
      stepz F_14d98 D_14d98.
      stepz F_14d9c D_14d9c. rewrite land_negflag.
      stepz F_14da0 D_14da0.
      stepz F_14da4 D_14da4. rewrite (csub_machine (lo16 a + BA adr0)) by (lia || reflexivity).
      stepz F_14da8 D_14da8.
      pose proof (csub_nonneg (lo16 a + BA adr0) ltac:(lia)) as Hc1.
      stepi F_14dac D_14dac; znorm. rewrite (zv_sltu 65520 (csub (lo16 a + BA adr0) + hi16 a)) by lia.
      stepz F_14db0 D_14db0.
      stepz F_14db4 D_14db4.
      stepz F_14db8 D_14db8.
      stepz F_14dbc D_14dbc. rewrite land_negflag.
      stepz F_14dc0 D_14dc0. rewrite (csub16_machine (csub (lo16 a + BA adr0) + hi16 a)) by (lia || reflexivity).
      stepz F_14dc4 D_14dc4.
      stepret F_14dc8 D_14dc8 retw ltac:(rwR; reflexivity).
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
    exists r, msteps RSEGS (mkst regs (0x1508c : word) m rom) (mkst r (0x150cc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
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
    - lbu_pl F_14fe0 D_14fe0 Hb0 Eb0.
      lbu_pl F_14fe4 D_14fe4 Hb1 Eb1.
      lbu_pl F_14fe8 D_14fe8 Hb2 Eb2.
      lbu_pl F_14fec D_14fec Hb3 Eb3.
      stepz F_14ff0 D_14ff0.
      stepz F_14ff4 D_14ff4.
      stepz F_14ff8 D_14ff8.
      stepz F_14ffc D_14ffc.
      stepz F_15000 D_15000.
      stepz F_15004 D_15004.
      stepz F_15008 D_15008.
      lbu_pl F_1500c D_1500c Hb4 Eb4.
      lbu_pl F_15010 D_15010 Hb5 Eb5.
      lbu_pl F_15014 D_15014 Hb6 Eb6.
      lbu_pl F_15018 D_15018 Hb7 Eb7.
      stepz F_1501c D_1501c.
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
    exists r, msteps RSEGS (mkst regs (0x150cc : word) m rom) (mkst r (0x150fc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_15020 D_15020.
      stepz F_15024 D_15024.
      stepz F_15028 D_15028.
      stepz F_1502c D_1502c.
      stepz F_15030 D_15030.
      stepz F_15034 D_15034.
      stepz F_15038 D_15038.
      lbu_pl F_1503c D_1503c Hb8 Eb8.
      lbu_pl F_15040 D_15040 Hb9 Eb9.
      lbu_pl F_15044 D_15044 Hb10 Eb10.
      lbu_pl F_15048 D_15048 Hb11 Eb11.
      stepz F_1504c D_1504c.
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
    exists r, msteps RSEGS (mkst regs (0x150fc : word) m rom) (mkst r (0x1512c : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_15050 D_15050.
      stepz F_15054 D_15054.
      stepz F_15058 D_15058.
      stepz F_1505c D_1505c.
      stepz F_15060 D_15060.
      stepz F_15064 D_15064.
      stepz F_15068 D_15068.
      lbu_pl F_1506c D_1506c Hb12 Eb12.
      lbu_pl F_15070 D_15070 Hb13 Eb13.
      lbu_pl F_15074 D_15074 Hb14 Eb14.
      lbu_pl F_15078 D_15078 Hb15 Eb15.
      stepz F_1507c D_1507c.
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
    exists r, msteps RSEGS (mkst regs (0x1512c : word) m rom) (mkst r (0x15154 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0]).
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    eexists. split.
    - stepz F_15080 D_15080.
      stepz F_15084 D_15084.
      stepz F_15088 D_15088.
      stepz F_1508c D_1508c.
      stepz F_15090 D_15090.
      stepz F_15094 D_15094.
      stepz F_15098 D_15098.
      stepz F_1509c D_1509c.
      stepz F_150a0 D_150a0.
      stepz F_150a4 D_150a4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg0 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x14f64 : word) m rom) (mkst r (0x14fa4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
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
    - lbu_pl F_14eb8 D_14eb8 Hb0 Eb0.
      lbu_pl F_14ebc D_14ebc Hb1 Eb1.
      lbu_pl F_14ec0 D_14ec0 Hb2 Eb2.
      lbu_pl F_14ec4 D_14ec4 Hb3 Eb3.
      stepz F_14ec8 D_14ec8.
      stepz F_14ecc D_14ecc.
      stepz F_14ed0 D_14ed0.
      stepz F_14ed4 D_14ed4.
      stepz F_14ed8 D_14ed8.
      stepz F_14edc D_14edc.
      stepz F_14ee0 D_14ee0.
      lbu_pl F_14ee4 D_14ee4 Hb4 Eb4.
      lbu_pl F_14ee8 D_14ee8 Hb5 Eb5.
      lbu_pl F_14eec D_14eec Hb6 Eb6.
      lbu_pl F_14ef0 D_14ef0 Hb7 Eb7.
      stepz F_14ef4 D_14ef4.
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
    exists r, msteps RSEGS (mkst regs (0x14fa4 : word) m rom) (mkst r (0x14fd4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_14ef8 D_14ef8.
      stepz F_14efc D_14efc.
      stepz F_14f00 D_14f00.
      stepz F_14f04 D_14f04.
      stepz F_14f08 D_14f08.
      stepz F_14f0c D_14f0c.
      stepz F_14f10 D_14f10.
      lbu_pl F_14f14 D_14f14 Hb8 Eb8.
      lbu_pl F_14f18 D_14f18 Hb9 Eb9.
      lbu_pl F_14f1c D_14f1c Hb10 Eb10.
      lbu_pl F_14f20 D_14f20 Hb11 Eb11.
      stepz F_14f24 D_14f24.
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
    exists r, msteps RSEGS (mkst regs (0x14fd4 : word) m rom) (mkst r (0x15004 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_14f28 D_14f28.
      stepz F_14f2c D_14f2c.
      stepz F_14f30 D_14f30.
      stepz F_14f34 D_14f34.
      stepz F_14f38 D_14f38.
      stepz F_14f3c D_14f3c.
      stepz F_14f40 D_14f40.
      lbu_pl F_14f44 D_14f44 Hb12 Eb12.
      lbu_pl F_14f48 D_14f48 Hb13 Eb13.
      lbu_pl F_14f4c D_14f4c Hb14 Eb14.
      lbu_pl F_14f50 D_14f50 Hb15 Eb15.
      stepz F_14f54 D_14f54.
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
    exists r, msteps RSEGS (mkst regs (0x15004 : word) m rom) (mkst r (0x15028 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0]).
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    eexists. split.
    - stepz F_14f58 D_14f58.
      stepz F_14f5c D_14f5c.
      stepz F_14f60 D_14f60.
      stepz F_14f64 D_14f64.
      stepz F_14f68 D_14f68.
      stepz F_14f6c D_14f6c.
      stepz F_14f70 D_14f70.
      stepz F_14f74 D_14f74.
      stepz F_14f78 D_14f78.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.




  Lemma d16_body : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs (0x1508c : word) m rom) (mkst r (0x15154 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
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
    exists r, msteps RSEGS (mkst regs (0x14f64 : word) m rom) (mkst r (0x15028 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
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
    exists r, msteps RSEGS (mkst regs (0x1508c : word) m rom) (mkst r (0x15158 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 11 = Z_to_bv 64 15
      /\ lkeeps LD regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n rest RC R14 R13 RN R11 Hrest Hq Hfit.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R11).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_150a8 D_150a8 ltac:(condZ).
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
        stepb_tk F_150a8 D_150a8 ltac:(condZ).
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
    exists r, msteps RSEGS (mkst regs (0x14f64 : word) m rom) (mkst r (0x1502c : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 30 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps LB regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n RC R14 R13 RE Hq Hfit.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat 1)) by (rewrite (K1 29%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact RE).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_14f7c D_14f7c ltac:(condZ).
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
        stepb_tk F_14f7c D_14f7c ltac:(condZ).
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
    exists r, msteps RSEGS (mkst regs (0x14e9c : word) m rom) (mkst r (0x14eb4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LS regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n R11 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_14df0 D_14df0 Hb0 Eb0.
        stepz F_14df4 D_14df4. stepz F_14df8 D_14df8. stepz F_14dfc D_14dfc. stepz F_14e00 D_14e00.
        stepb_ft F_14e04 D_14e04 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14e9c : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LS regs r)).
      { eexists. split.
        - lbu_pl F_14df0 D_14df0 Hb0 Eb0.
          stepz F_14df4 D_14df4. stepz F_14df8 D_14df8. stepz F_14dfc D_14dfc. stepz F_14e00 D_14e00.
          stepb_tk F_14e04 D_14e04 ltac:(condZ).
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
    exists r, msteps RSEGS (mkst regs (0x15160 : word) m rom) (mkst r (0x15178 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LT regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n R15 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_150b4 D_150b4 Hb0 Eb0.
        stepz F_150b8 D_150b8. stepz F_150bc D_150bc. stepz F_150c0 D_150c0. stepz F_150c4 D_150c4.
        stepb_ft F_150c8 D_150c8 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x15160 : word) m rom)
               (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LT regs r)).
      { eexists. split.
        - lbu_pl F_150b4 D_150b4 Hb0 Eb0.
          stepz F_150b8 D_150b8. stepz F_150bc D_150bc. stepz F_150c0 D_150c0. stepz F_150c4 D_150c4.
          stepb_tk F_150c8 D_150c8 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S15 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S15 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.


  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof using . ltac2:(PinC.pin_clear []). rewrite AMAGIC_val. lia. Qed.

  Ltac adl_auipc F D := stepi F D; znorm;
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
    exists r, msteps RSEGS (mkst regs (0x14eb4 : word) m rom) (mkst r (0x14f04 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps LM regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_14e08 D_14e08. stepz F_14e0c D_14e0c. adl_auipc F_14e10 D_14e10. stepz F_14e14 D_14e14.
      stepz F_14e18 D_14e18.
      ld_amag F_14e1c D_14e1c.
      stepi F_14e20 D_14e20; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_14e24 D_14e24.
      stepz F_14e28 D_14e28. rewrite land_negflag.
      stepz F_14e2c D_14e2c. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_14e30 D_14e30 B.
      stepz F_14e34 D_14e34.
      srli_z F_14e38 D_14e38 (B - amag_t B).
      stepz F_14e3c D_14e3c.
      srli_z F_14e40 D_14e40 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_14e44 D_14e44.
      stepz F_14e48 D_14e48.
      stepz F_14e4c D_14e4c. rewrite (amag_mod B HB).
      stepz F_14e50 D_14e50.
      stepz F_14e54 D_14e54.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma tmod_run : forall regs (A B : Z),
    getr regs 10 = Z_to_bv 64 AMREF -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs (0x15178 : word) m rom) (mkst r (0x151bc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps LR regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs A B R10 R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - ld_amag F_150cc D_150cc.
      mulhu_z F_150d0 D_150d0 A.
      mulhu_z F_150d4 D_150d4 B.
      stepz F_150d8 D_150d8.
      srli_z F_150dc D_150dc (A - amag_t A).
      stepz F_150e0 D_150e0.
      stepz F_150e4 D_150e4.
      srli_z F_150e8 D_150e8 (B - amag_t B).
      stepz F_150ec D_150ec.
      stepz F_150f0 D_150f0. stepz F_150f4 D_150f4.
      srli_z F_150f8 D_150f8 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_150fc D_150fc (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_15100 D_15100. stepz F_15104 D_15104.
      stepz F_15108 D_15108. rewrite (amag_mod A HA).
      stepz F_1510c D_1510c. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma comb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps RSEGS (mkst regs (0x151bc : word) m rom) (mkst r (0x151c4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps LR regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_15110 D_15110. stepz F_15114 D_15114. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma bmod_run : forall regs (A B bp rem i : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 17 = Z_to_bv 64 4223091239536077 -> getr regs 7 = Z_to_bv 64 65521 ->
    getr regs 15 = Z_to_bv 64 bp -> getr regs 5 = Z_to_bv 64 5552 ->
    getr regs 12 = Z_to_bv 64 rem -> getr regs 16 = Z_to_bv 64 i ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps RSEGS (mkst regs (0x1502c : word) m rom) (mkst r (0x15070 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 15 = Z_to_bv 64 (bp + 5552)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 16 = Z_to_bv 64 (i + 1)
      /\ lkeeps LE regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs A B bp rem i R14 R13 R17 R7 R15 R5 R12 R16 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
    - mulhu_z F_14f80 D_14f80 A.
      mulhu_z F_14f84 D_14f84 B.
      stepz F_14f88 D_14f88.
      srli_z F_14f8c D_14f8c (A - amag_t A).
      stepz F_14f90 D_14f90.
      stepz F_14f94 D_14f94.
      srli_z F_14f98 D_14f98 (B - amag_t B).
      stepz F_14f9c D_14f9c.
      stepz F_14fa0 D_14fa0.
      srli_z F_14fa4 D_14fa4 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_14fa8 D_14fa8.
      stepz F_14fac D_14fac. rewrite (amag_mod A HA).
      srli_z F_14fb0 D_14fb0 rem.
      srli_z F_14fb4 D_14fb4 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_14fb8 D_14fb8.
      stepz F_14fbc D_14fbc. rewrite (amag_mod B HB).
      stepz F_14fc0 D_14fc0.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End ADL.
End FXG.
End S0Fuzz_adlerA.

Module S0Fuzz_adlerB.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0FuzzBase S0Fuzz_code FuzzAdlerLib S0Fuzz_adlerA.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold adler_blocks csub lo16 hi16 byte_at.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Definition KP : list reg := [1; 2; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition LK : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
Definition AMAGICv : Z := 4223091239536077.
Definition NEG5552 : Z := 18446744073709546064.

Section ADLB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BA := (byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).
  #[local] Abbreviation PL := (bytes_at RSEGS m adr0 (Z.to_nat len0)).

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].
  Ltac adl_auipc F D := stepi F D; znorm;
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
    exists r, msteps RSEGS (mkst regs (0x14f50 : word) m rom) (mkst r (0x15074 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks (i + S c) ab PL))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks (i + S c) ab PL))
      /\ getr r 15 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (i + S c))
      /\ getr r 12 = Z_to_bv 64 (rem - 5552 * Z.of_nat (S c))
      /\ getr r 16 = Z_to_bv 64 (Z.of_nat (i + S c))
      /\ lkeeps LK regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0;
    @Himg]).
    induction c as [|c IH]; intros regs i ab rem R11 R5 R6 R17 R7 R28 R16 R15 R12 R14 R13 Hab1 Hab2 Hrem Hc.
    -
      set (q := adr0 + 5552 * Z.of_nat i) in *.
      set (ab1 := adler_blocks i ab PL) in *.
      pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
      rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14f64 : word) m rom)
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
        - stepz F_14ea4 D_14ea4. stepz F_14ea8 D_14ea8. stepz F_14eac D_14eac.
          stepz F_14eb0 D_14eb0.
          match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
            replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
              by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
          stepz F_14eb4 D_14eb4.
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
        stepb_ft F_14fc4 D_14fc4 ltac:(condZ).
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
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14f64 : word) m rom)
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
        - stepz F_14ea4 D_14ea4. stepz F_14ea8 D_14ea8. stepz F_14eac D_14eac.
          stepz F_14eb0 D_14eb0.
          match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
            replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
              by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
          stepz F_14eb4 D_14eb4.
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
        stepb_tk F_14fc4 D_14fc4 ltac:(rwR; rewrite (kept K13 R28 (28%bv : reg)) || idtac; condZ).
        exact M4.
      + rewrite A4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
      + rewrite B4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
      + rewrite C4. zbv.
      + rewrite T4. zbv.
      + rewrite I4. zbv.
      + eapply lkeeps_trans; [exact K13 | exact K4].
  Qed.


  Lemma lkeeps_KP : forall l r1 r2, lkeeps l r1 r2 -> incl KP l -> lkeeps KP r1 r2.
  Proof using . ltac2:(PinC.pin_clear [@Himg]). intros l r1 r2 H Hi x Hx. apply H, Hi, Hx. Qed.
  Ltac toKP H := apply (lkeeps_KP _ _ _ H); incl_dec.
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
    exists r, msteps RSEGS (mkst regs (0x1515c : word) m rom) (mkst r (0x151c4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0]).
    intros regs ab q n rest R10 R15 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x15160 : word) m rom)
             (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat n)
                       /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S (Z.to_nat (rest - 1))))
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n)))
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_150b0 D_150b0. apply mst_refl.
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
    exists r, msteps RSEGS (mkst regs (0x15158 : word) m rom) (mkst r (0x151c4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0]).
    intros regs ab q n rest R10 R15 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    destruct (Z.eq_dec rest 0) as [-> | Hne].
    - pose proof (sums_range64' ab (BS q n) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x15178 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 AMREF
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepb_tk F_150ac D_150ac ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S14 & S13 & K1).
      destruct (tmod_run m rom Himg r1 _ _ S10 S14 S13 HA HB) as (r3 & M3 & A3 & B3 & K3).
      destruct (comb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      + eapply msteps_trans; [exact M3 | exact M4].
      + rewrite V4. replace (n + Z.to_nat 0)%nat with n by lia. reflexivity.
      + kp_chain.
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x1515c : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 AMREF /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n)
                         /\ getr r 12 = Z_to_bv 64 rest
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepb_ft F_150ac D_150ac ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S15 & S12 & S14 & S13 & K1).
      destruct (tail8_run r1 ab q n rest S10 S15 S12 S14 S13 ltac:(lia) Hq Hfit Hab1 Hab2 Hn) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
  Qed.


  Lemma short_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 < 16 -> len0 <> 1 ->
    exists r, msteps RSEGS (mkst regs (0x14e8c : word) m rom) (mkst r (0x14f04 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0]).
    intros regs a R11 R12 R14 R13 H16 H1.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    rewrite <- (adler_short_exit a PL) by (rewrite Zlen_bytes_at; lia). cbv zeta.
    pose proof (short_a_range (lo16 a) (hi16 a) PL Hlo (bytes_at_bytes _ _ _ _) ltac:(rewrite Zlen_bytes_at; lia)) as HA.
    pose proof (sums_range64 (lo16 a) (hi16 a) PL Hlo Hhi (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [_ HB].
    set (ab := (lo16 a, hi16 a)) in *.
    destruct (Z.eq_dec len0 0) as [Hz | Hnz].
    -
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x14eb4 : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab PL))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab PL)) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepz F_14de0 D_14de0.
          stepb_ft F_14de4 D_14de4 ltac:(condZ).
          stepb_tk F_14de8 D_14de8 ltac:(condZ).
          apply mst_refl.
        - rewrite Hz. change (Z.to_nat 0) with 0%nat. rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (smod_run m rom Himg r1 _ _ S14 S13 ltac:(lia) HB) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
    - eapply (runs_trans RSEGS _ (fun r => mkst r (0x14e9c : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                         /\ getr r 12 = Z_to_bv 64 (adr0 + Z.of_nat 0 + Z.of_nat (S (Z.to_nat (len0 - 1))))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0))) /\ lkeeps KP regs r)).
      { eexists. split.
        - stepz F_14de0 D_14de0.
          stepb_ft F_14de4 D_14de4 ltac:(condZ).
          stepb_ft F_14de8 D_14de8 ltac:(condZ).
          stepz F_14dec D_14dec.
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
    exists r, msteps RSEGS (mkst regs (0x14e8c : word) m rom) (mkst r (0x151c4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0]).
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
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x1508c : word) m rom)
             (fun r => getr r 15 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0)))
                       /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + len0 mod 16)
                       /\ getr r 11 = Z_to_bv 64 15
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_14de0 D_14de0.
        stepb_tk F_14de4 D_14de4 ltac:(condZ).
        stepi F_14e6c D_14e6c; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_14e70 D_14e70.
        adl_auipc F_14e74 D_14e74.
        stepb_tk F_14e78 D_14e78 ltac:(condZ).
        stepz F_14fd8 D_14fd8.
        stepz F_14fdc D_14fdc.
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
    exists r, msteps RSEGS (mkst regs (0x14e8c : word) m rom) (mkst r (0x151c4 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0]).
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
    eapply (runs_trans RSEGS _ (fun r => mkst r (0x14f50 : word) m rom)
             (fun r => getr r 11 = Z_to_bv 64 adr0 /\ getr r 5 = Z_to_bv 64 5552 /\ getr r 6 = Z_to_bv 64 NEG5552
                       /\ getr r 17 = Z_to_bv 64 AMAGICv /\ getr r 7 = Z_to_bv 64 65521 /\ getr r 28 = Z_to_bv 64 346
                       /\ getr r 16 = Z_to_bv 64 (Z.of_nat 0) /\ getr r 15 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat 0)
                       /\ getr r 12 = Z_to_bv 64 len0
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks 0 ab PL))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks 0 ab PL))
                       /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP regs r)).
    { eexists. split.
      - stepz F_14de0 D_14de0.
        stepb_tk F_14de4 D_14de4 ltac:(condZ).
        stepi F_14e6c D_14e6c; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_14e70 D_14e70.
        adl_auipc F_14e74 D_14e74.
        stepb_ft F_14e78 D_14e78 ltac:(condZ).
        stepz F_14e7c D_14e7c. stepz F_14e80 D_14e80. stepz F_14e84 D_14e84.
        ld_amag F_14e88 D_14e88.
        stepz F_14e8c D_14e8c. stepz F_14e90 D_14e90. stepz F_14e94 D_14e94. stepz F_14e98 D_14e98.
        stepz F_14e9c D_14e9c. stepz F_14ea0 D_14ea0.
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
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x151bc : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst ab1) /\ getr r 13 = Z_to_bv 64 (snd ab1) /\ lkeeps KP r1 r)).
      { eexists. split.
        - eapply msteps_trans; [exact M2|].
          stepb_tk F_14fc8 D_14fc8 ltac:(condZ). apply mst_refl.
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
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x1515c : word) m rom)
                 (fun r => getr r 10 = Z_to_bv 64 AMREF /\ getr r 15 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 rem
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps KP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_14fc8 D_14fc8 ltac:(condZ).
            stepz F_14fcc D_14fcc.
            stepb_ft F_14fd0 D_14fd0 ltac:(condZ).
            stepz F_14fd4 D_14fd4.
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
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x1508c : word) m rom)
                 (fun r => getr r 15 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0)))
                           /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rem mod 16)
                           /\ getr r 11 = Z_to_bv 64 15
                           /\ getr r 10 = Z_to_bv 64 AMREF /\ lkeeps KP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_14fc8 D_14fc8 ltac:(condZ).
            stepz F_14fcc D_14fcc.
            stepb_tk F_14fd0 D_14fd0 ltac:(condZ).
            stepz F_14fdc D_14fdc.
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
    exists r (pc' : word), msteps RSEGS (mkst regs (0x14e8c : word) m rom) (mkst r pc' m rom)
      /\ (pc' = (0x14f04%bv : word) \/ pc' = (0x151c4%bv : word))
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps KP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0]).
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
End FXG.
End S0Fuzz_adlerB.

Module S0Fuzz_adler.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0FuzzBase S0Fuzz_code S0FuzzIface FuzzAdlerLib S0Fuzz_adlerA S0Fuzz_adlerB.
Import LiaFast.
Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 byte_at.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Definition W8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition M1 (m : word -> option byte) (usp : Z) (s0v s1v s2v : word) : word -> option byte :=
  wbytes (wbytes (wbytes m (Z_to_bv 64 (usp - 8)) (W8 s0v)) (Z_to_bv 64 (usp - 16)) (W8 s1v))
         (Z_to_bv 64 (usp - 24)) (W8 s2v).

Lemma lenW8' : forall v, length (W8 v) = 8%nat.
Proof using . ltac2:(PinC.pin_clear [@a]). intros. apply lenW8. Qed.

Section FRAME.
  Variables (m : word -> option byte) (usp : Z) (s0v s1v s2v : word).
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Himg : img_ok m.

  #[local] Abbreviation MM := (M1 m usp s0v s1v s2v).

  Lemma stk_slot : forall m' z, mem_grows m m' -> usp - 32 <= z -> z + 8 <= usp ->
    store_ok RSEGS m' (Z_to_bv 64 z) 8 = true.
  Proof using m usp Husp Hstk. ltac2:(PinC.pin_clear [@m; @usp; @Husp; @Hstk; @a]).
    intros m' z Hg Hlo Hhi. eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub RSEGS m (Z_to_bv 64 (usp - 32)) _ 32 8);
      [ rewrite u64_lit by lia; change (Z.of_nat 32) with 32; lia | exact Hstk
      | rewrite !u64_lit by lia; lia | rewrite !u64_lit by lia; change (Z.of_nat 8) with 8; change (Z.of_nat 32) with 32; lia ].
  Qed.

  Lemma grows_w : forall m0 (a : word) bs, mem_grows m m0 -> mem_grows m (wbytes m0 a bs).
  Proof using m. ltac2:(PinC.pin_clear [@m; @a]). intros. eapply mem_grows_trans; [eassumption | apply wbytes_grows].
    Qed.

  Lemma frame_off_ro32 : RO_HI <= usp - 32 \/ usp <= RO_LO.
  Proof using m usp Husp Hstk Himg. ltac2:(PinC.pin_clear [@m; @usp; @Husp; @Hstk; @Himg; @a]).
    destruct (store_ok_off_ro m (usp - 32) 32 Hstk ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                ltac:(change (Z.of_nat 32) with 32; lia) Himg); change (Z.of_nat 32) with 32 in *; lia.
  Qed.

  Lemma M1_img : img_ok MM.
  Proof using m usp s0v s1v s2v Husp Hstk Himg. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @Hstk; @Himg;
    @a]).
    pose proof frame_off_ro32 as Hro. unfold M1.
    repeat (apply img_ok_wbytes; [| rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; unfold RO_LO, RO_HI in *; lia
                                  | rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia ]).
    exact Himg.
  Qed.

  Lemma M1_frame : frame_mod m MM [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof using m usp s0v s1v s2v Husp. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @a; @Ha]).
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
  Proof using m usp s0v s1v s2v Husp. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @adr; @Ha; @a]).
    intros adr n Ha Hn. unfold M1.
    rewrite !bytes_at_wbytes; rewrite ?lenW8', ?u64_lit by lia; try (change (Z.of_nat 8) with 8); try lia.
    reflexivity.
  Qed.

  Lemma M1_readable : forall adr len,
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS MM (Z_to_bv 64 (adr + i)) 1 = Some [b]).
  Proof using m usp s0v s1v s2v. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @adr; @len; @a]).
    intros adr len H i Hi. destruct (H i Hi) as [b Hb]. unfold M1.
    edestruct (rdn1_wbytes RSEGS) as [b1 Hb1]; [exact Hb|].
    edestruct (rdn1_wbytes RSEGS) as [b2 Hb2]; [exact Hb1|].
    edestruct (rdn1_wbytes RSEGS) as [b3 Hb3]; [exact Hb2|].
    exists b3. exact Hb3.
  Qed.

  Lemma M1_rd_s0 : rdn RSEGS MM (Z_to_bv 64 (usp - 8)) 8 = Some (W8 s0v).
  Proof using m usp s0v s1v s2v Husp. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @a]).
    unfold M1. rewrite !rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s1 : rdn RSEGS MM (Z_to_bv 64 (usp - 16)) 8 = Some (W8 s1v).
  Proof using m usp s0v s1v s2v Husp. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @a]).
    unfold M1. rewrite rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s2 : rdn RSEGS MM (Z_to_bv 64 (usp - 24)) 8 = Some (W8 s2v).
  Proof using m usp s0v s1v s2v Husp. ltac2:(PinC.pin_clear [@m; @usp; @s0v; @s1v; @s2v; @Husp; @a]). unfold M1. apply
    rdn_wbytes_hit8. rewrite u64_lit by lia. lia. Qed.
End FRAME.

Definition LPRO : list reg := [1; 3; 4; 5; 6; 7; 8; 9; 11; 12; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LEPI : list reg := [1; 3; 4; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Section RUN.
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

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac sd_z F D az oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := Z_to_bv 64 az);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; rwR; reflexivity
      | oktac ]
    | step_simpl ].

  Ltac ld_z F D vv az R :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with az by lia end; exact R
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  Lemma pro_run : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_adler32_z : word) m rom)
                           (mkst r (0x14e8c : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof using fx m rom usp a adr len Ha Hadr Hlen Hnw Husp Hstk Hbelow. ltac2:(PinC.pin_clear [@fx; @m; @rom; @usp; @a;
    @adr; @len; @Ha; @Hadr; @Hlen; @Hnw; @Husp; @Hstk; @Hbelow]).
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_14d68 D_14d68. rewrite (hi16_machine a) by lia.
      stepz F_14d6c D_14d6c.
      stepz F_14d70 D_14d70.
      stepi F_14d74 D_14d74; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_14d78 D_14d78 ltac:(condZ).
      stepb_ft F_14dcc D_14dcc ltac:(condZ).
      stepz F_14dd0 D_14dd0.
      sd_z F_14dd4 D_14dd4 (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_14dd8 D_14dd8 (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_14ddc D_14ddc (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_short : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x14f04 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof using fx m rom retw usp Hret Husp. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @Hret; @Husp; @s0v; @s1v;
    @s2v; @a]).
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_14e58 D_14e58 s0v (usp - 8) E0.
      ld_z F_14e5c D_14e5c s1v (usp - 16) E1.
      ld_z F_14e60 D_14e60 s2v (usp - 24) E2.
      stepz F_14e64 D_14e64.
      stepret F_14e68 D_14e68 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x151c4 : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof using fx m rom retw usp Hret Husp. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @Hret; @Husp; @s0v; @s1v;
    @s2v; @a]).
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_15118 D_15118 s0v (usp - 8) E0.
      ld_z F_1511c D_1511c s1v (usp - 16) E1.
      ld_z F_15120 D_15120 s2v (usp - 24) E2.
      stepz F_15124 D_15124.
      stepret F_15128 D_15128 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Theorem adler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_adler32_z : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof using fx m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd. ltac2:(PinC.pin_clear [@fx;
    @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hlen; @Hnw; @Husp; @Hstk; @Hbelow; @Himg; @Hrd]).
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


Theorem s0_adler32_z : S0_adler32_z_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hlen; @Hnw;
  @Husp; @Hstk; @Hbelow; @Himg; @Hrd]).
  intros regs m rom retw usp a adr len R1 Hret R2 R10 R11 R12 Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd.
  exact (adler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd regs R1 R2 R10 R11 R12).
Qed.

Theorem s0_adler32_z_null : S0_adler32_z_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @a]).
  intros regs m rom retw R1 Hret R11 R12.
  eexists. split; [|split].
  - stepz F_14d68 D_14d68.
    stepz F_14d6c D_14d6c.
    stepz F_14d70 D_14d70.
    stepi F_14d74 D_14d74; znorm.
    stepb_tk F_14d78 D_14d78 ltac:(condZ).
    stepb_tk F_14dcc D_14dcc ltac:(condZ).
    stepret F_14dc8 D_14dc8 retw ltac:(rwR; reflexivity).
    apply mst_refl.
  - gres. reflexivity.
  - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
Qed.

Lemma wrap_run : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_adler32 : word) m rom)
    (mkst r (BV 64 Symbols.Plain.s_adler32_z : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @a]).
  intros regs m rom v R12 Hv.
  eexists. split; [|split].
  - stepz F_1512c D_1512c. stepz F_15130 D_15130. stepz F_15134 D_15134. apply mst_refl.
  - gres. change (2 ^ 32) with two32. reflexivity.
  - reflexivity.
Qed.

Theorem s0_adler32 : S0_adler32_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hnw; @Husp;
  @Hstk; @Hbelow; @Himg; @Hrd; @Hlen]).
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

Theorem s0_adler32_null : S0_adler32_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @a]).
  intros regs m rom retw R1 Hret R11 R12.
  destruct (wrap_run regs m rom 0 R12 ltac:(lia)) as (r0 & M0 & S12 & Er0).
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (s0_adler32_z_null r0 m rom retw ltac:(rewrite G by (intros E; discriminate E); exact R1) Hret
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12) as (r & M & V & K).
  exists r. split; [|split; [exact V|]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
End FXG.
End S0Fuzz_adler.

Module S0Fuzz.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Src_zlib_checksum_fuzzer_repro.
Import S0Fuzz_crc S0Fuzz_adler.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0FuzzBase S0Fuzz_code S0FuzzIface S0FuzzStmt S0Fuzz_cop S0Fuzz_gen S0Fuzz_comb S0Fuzz_adlc S0FuzzH1.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Lemma entry_out_cond : forall n, 0 <= n < 2 ^ 64 -> ~ (1 <= n <= 1048576) ->
  c_ltu (Z_to_bv 64 (n + 18446744073708503039)) (Z_to_bv 64 18446744073708503040) = true.
Proof using . ltac2:(PinC.pin_clear [@n; @data; @sp; @HF; @mem; @Hsp; @Hstk; @Hapart; @M0; @HM0f]).
  intros n Hn Hout. pose proof (entry_test_out n Hn Hout) as E. unfold LIM1, LIM2 in E.
  rewrite zv_add in E. exact E.
Qed.

Lemma D_nil : forall mem data, D mem data 0 = [].
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HF; @mem; @Hsp; @Hstk; @n; @Hapart; @M0; @HM0f]). intros. reflexivity.
  Qed.

End FXG.
Ltac xfer K H H2 :=
  lazymatch type of K with keeps_cs ?ra ?rb =>
    lazymatch type of H with getr _ ?i = ?v =>
      assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
    end
  end.
Ltac retok := apply ret_ok_even; reflexivity.
Ltac post :=
  try unfold hk; repeat split; gres; rwR;
  first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].
Section FXG. Context {fx : FPState}.

Lemma chunk_arith : forall n b q, 1 <= b -> 0 <= n -> q = n / b ->
  (0 + q * b <= n < 0 + (q + 1) * b) /\ n mod b = n - q * b /\ 0 <= q * b.
Proof using . ltac2:(PinC.pin_clear [@n; @data; @sp; @HF; @mem; @Hsp; @Hstk; @Hapart; @M0; @HM0f]).
  intros n b q Hb Hn Hq.
  pose proof (Z.div_mod n b ltac:(lia)) as E. pose proof (Z.mod_pos_bound n b ltac:(lia)) as R.
  assert (Hq0 : 0 <= q) by (rewrite Hq; apply Z.div_pos; lia).
  rewrite <- Hq in E. nia.
Qed.

Section MAIN.
  Variables (mem : word -> option byte) (sp ret : word) (rom : word -> option byte).
  Hypothesis Hret : ret_ok ret.
  Hypothesis Hsp : FR <= bv_unsigned sp.
  Hypothesis Hstk : store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
  #[local] Abbreviation M13r := (M13 mem sp).

  Lemma keeps_cs_of : forall regs r,
    lkeeps hk regs r -> getr r 1 = getr regs 1 -> getr r 2 = getr regs 2 -> getr r 8 = getr regs 8 ->
    getr r 9 = getr regs 9 -> getr r 18 = getr regs 18 -> getr r 19 = getr regs 19 ->
    getr r 20 = getr regs 20 -> getr r 21 = getr regs 21 -> getr r 22 = getr regs 22 ->
    getr r 23 = getr regs 23 -> getr r 24 = getr regs 24 -> getr r 25 = getr regs 25 ->
    getr r 26 = getr regs 26 -> getr r 27 = getr regs 27 -> keeps_cs regs r.
  Proof using sp rom. ltac2:(PinC.pin_clear [@sp; @rom; @data; @HF; @mem; @Hsp; @Hstk; @n; @Hapart; @M0; @HM0f]).
    intros regs r K E1 E2 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 x Hx. cbv [callee_saved In] in Hx.
    repeat (destruct Hx as [<-|Hx]; [ first [ assumption | apply K; cbv [hk In]; (first [solve [liafast_keep_section; tauto] | tauto]) ] |]).
    destruct Hx.
  Qed.

  Lemma M13_slots : forall regs,
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 8)) 8 = Some (W8 (getr regs 1)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 16)) 8 = Some (W8 (getr regs 8)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 24)) 8 = Some (W8 (getr regs 9)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 32)) 8 = Some (W8 (getr regs 18)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 40)) 8 = Some (W8 (getr regs 19)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 48)) 8 = Some (W8 (getr regs 20)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 56)) 8 = Some (W8 (getr regs 21)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 64)) 8 = Some (W8 (getr regs 22)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 72)) 8 = Some (W8 (getr regs 23)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 80)) 8 = Some (W8 (getr regs 24)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 88)) 8 = Some (W8 (getr regs 25)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 96)) 8 = Some (W8 (getr regs 26)) /\
    rdn RSEGS (M13r regs) (Z_to_bv 64 (usp - 104)) 8 = Some (W8 (getr regs 27)).
  Proof using mem sp Hsp. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @data; @HF; @Hstk; @n; @Hapart; @M0; @HM0f]).
    intros regs. pose proof (u64_range sp). unfold FR in Hsp. unfold M13.
    repeat split; rdn_solve.
  Qed.

  Lemma M13_img : forall regs (data : word) (n : Z), fzH mem sp data n -> img_ok (M13r regs).
  Proof using mem sp Hsp. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @data; @n; @HF; @Hstk; @Hapart; @M0; @HM0f]).
    intros regs data n HF i Hri. pose proof (u64_range sp).
    destruct (M13_frame mem sp Hsp regs) as [Ho _]. rewrite Ho; [apply (Fimg _ _ _ _ HF); exact Hri|].
    cbn [outside FRR]. split; [|exact I]. pose proof (frame_off_ro mem sp data n HF).
    unfold in_rng, FR, RO_LO, RO_HI in *. rewrite !u64_lit by lia. lia.
  Qed.

  Lemma fuzz_trivial : forall regs (n : Z),
    getr regs 1 = ret -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 n ->
    0 <= n < 2 ^ 64 -> ~ (1 <= n <= 1048576) ->
    exists regs' mem',
      msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst regs' ret mem' rom)
      /\ keeps_cs regs regs' /\ getr regs' 10 = Z_to_bv 64 0 /\ frame_mod mem mem' (FRR sp).
  Proof using fx mem sp ret rom Hret Hsp Hstk. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @ret; @rom; @Hret; @Hsp; @Hstk;
    @n; @data; @HF; @Hapart; @M0; @HM0f]).
    intros regs n R1 R2 R11 Hn Hout. pose proof (u64_range sp).
    assert (R2' : getr regs 2 = Z_to_bv 64 usp) by (rewrite R2; apply word_zv).
    destruct (prologue_run mem sp rom Hsp Hstk regs (getr regs 10) n R2' eq_refl R11)
      as (r1 & M1 & P1 & P2 & P8 & P9 & P10 & P11 & P12 & K1).
    destruct (s0_crc32_null r1 (M13r regs) rom (0x14240%bv : word) P1 ltac:(retok) P11) as (r2 & M2 & V2 & K2).
    xfer K2 P2 Q2. xfer K2 P8 Q8.
    destruct (segB rom r2 (M13r regs) V2) as (r3 & M3 & A1 & A19 & A10 & A11 & A12 & A2 & A8 & A9 & K3).
    rewrite Q2 in A2. rewrite Q8 in A8.
    destruct (s0_adler32_null r3 (M13r regs) rom (0x14254%bv : word) A1 ltac:(retok) A11 A12) as (r4 & M4 & V4 & K4).
    xfer K4 A2 B2. xfer K4 A8 B8.
    assert (S5 : exists r, msteps RSEGS (mkst r4 (0x14254 : word) (M13r regs) rom) (mkst r (0x14480 : word) (M13r regs) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ lkeeps hk r4 r).
    { eexists. split.
      - unfold FR in Hsp.
        stepz F_141f4 D_141f4. stepz F_141f8 D_141f8. stepz F_141fc D_141fc.
        stepb_tk F_14200 D_14200 ltac:(rwR; apply entry_out_cond; first [exact Hout | lia]).
        apply mst_refl.
      - post. }
    destruct S5 as (r5 & M5 & C2 & K5).
    pose proof (M13_slots regs) as (E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27).
    destruct (epilogue_run sp ret rom Hret r5 (M13r regs) (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18)
                (getr regs 19) (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24)
                (getr regs 25) (getr regs 26) (getr regs 27) C2 R1
                E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27)
      as (r6 & M6 & Q10 & Z1 & Z2 & Z8 & Z9 & Z18 & Z19 & Z20 & Z21 & Z22 & Z23 & Z24 & Z25 & Z26 & Z27 & K6).
    exists r6, (M13r regs). split; [|split; [|split]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. exact M6.
    - apply keeps_cs_of; try assumption.
      + intros x Hx. rewrite (K6 x Hx). rewrite (K5 x Hx). rewrite (K4 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])).
        rewrite (K3 x Hx). rewrite (K2 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
      + rewrite Z2, R2. symmetry. apply word_zv.
    - exact Q10.
    - apply M13_frame. exact Hsp.
  Qed.

  Section InRange.
    Variables (data : word) (n : Z).
    Hypothesis HF : fzH mem sp data n.
    Hypothesis Hapart : bv_unsigned data + n <= bv_unsigned sp - 192.

    #[local] Abbreviation udata := (bv_unsigned data).
    #[local] Abbreviation DD := (D mem data).
    #[local] Abbreviation CC := (CH mem data).

    Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp); pose proof (Fn _ _ _ _ HF);
                   pose proof (Fnw _ _ _ _ HF); pose proof (Fdata _ _ _ _ HF); pose proof (B_range mem data);
                   unfold FR in Hsp.

    Section WithM0.
      Variable M0 : word -> option byte.
      Hypothesis HM0f : frame_mod mem M0 (FRR sp).
      #[local] Abbreviation MI := (MINV sp M0).

      Ltac minvs :=
        pose proof (minv_stk mem sp Hsp Hstk data n HF Hapart M0 HM0f) as Mstk;
        pose proof (minv_rd mem sp data n HF M0 HM0f) as Mrd;
        pose proof (minv_rd_off mem sp data n HF M0 HM0f) as Mrdo;
        pose proof (minv_bytes mem sp Hsp data n HF Hapart M0 HM0f) as Mbytes;
        pose proof (minv_frame mem sp Hsp data n HF Hapart M0) as Mframe;
        pose proof (minv_img sp M0) as Mimg.

      Section LOOPA.
        Variables (Bv Tv : Z).
        Hypothesis HBv : Bv = B mem data.

        Definition ADH (r : bvmap 5 word) (off A : Z) : Prop :=
          getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\
          getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\
          getr r 21 = Z_to_bv 64 Tv /\ getr r 26 = Z_to_bv 64 4294967295 /\
          getr r 22 = Z_to_bv 64 off /\ getr r 10 = Z_to_bv 64 A.
        Definition ADP (r : bvmap 5 word) (off A : Z) : Prop :=
          ADH r off A /\ getr r 11 = Z_to_bv 64 (off + Bv).

        Lemma adl_iter : forall regs m off A,
          ADH regs off A -> MI m -> 0 <= off -> off + Bv <= n -> A = adler_spec 1 (DD off) ->
          exists r m', msteps RSEGS (mkst regs (0x143f8 : word) m rom) (mkst r (0x14418 : word) m' rom)
            /\ ADP r (off + Bv) (adler_spec 1 (DD (off + Bv))) /\ MI m' /\ lkeeps hk regs r.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart M0 HM0f Bv Tv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp;
          @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @M0; @HM0f; @Bv; @Tv; @HBv]).
          intros regs m off A (R2 & R8 & R9 & R18 & R19 & R20 & R21 & R26 & R22 & R10) HM Hoff Hin HA.
          ranges. minvs. pose proof (Bv_range mem data Bv HBv) as HB'.
          assert (HAr : 0 <= A < two32) by (rewrite HA; apply adler_spec_1_range).
          assert (S1 : exists r, msteps RSEGS (mkst regs (0x143f8 : word) m rom) (mkst r
            (BV 64 Symbols.Plain.s_adler32_z : word) m rom)
            /\ getr r 1 = (0x14410%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
            /\ getr r 10 = Z_to_bv 64 A /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
            /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 Tv
            /\ getr r 22 = Z_to_bv 64 off /\ getr r 26 = Z_to_bv 64 4294967295
            /\ lkeeps hk regs r).
          { eexists. split.
            - stepz F_14398 D_14398. rewrite <- (mod32_land A), (mod_small_32 A) by lia.
              stepz F_1439c D_1439c. stepz F_143a0 D_143a0. rewrite (mod_small_32 off) by lia.
              stepz F_143a4 D_143a4. stepz F_143a8 D_143a8. stepz F_143ac D_143ac.
              apply mst_refl.
            - post. }
          destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A20 & A21 & A22 & A26 & K1).
          destruct (s0_adler32_z r1 m rom (0x14410%bv : word) (usp - 112) A (udata + off) Bv
                      A1 ltac:(retok) A2 A10 A11 A12
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply (Mstk m); [exact HM | lia | change (Z.of_nat 32) with 32; lia])
                      ltac:(intros _; lia) ltac:(apply Mimg; exact HM)
                      ltac:(apply (Mrdo m off Bv HM); lia))
            as (r2 & m2 & M2 & V2 & K2 & F2).
          rewrite (Mbytes m off Bv HM) in V2 by lia.
          change (bytes_at RSEGS mem (udata + off) (Z.to_nat Bv)) with (CC off Bv) in V2.
          assert (EA : adler32_z_model A (CC off Bv) = adler_spec 1 (DD (off + Bv))).
          { rewrite HA, D_CH by lia. apply harness_adler_stream; [apply D_bytes | apply CH_bytes]. }
          rewrite EA in V2. set (A' := adler_spec 1 (DD (off + Bv))) in V2.
          assert (HA'r : 0 <= A' < two32) by (subst A'; apply adler_spec_1_range).
          assert (HM2 : MI m2) by (eapply (Mframe m m2); [exact HM | exact F2 | lia | lia | lia]).
          xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A18 B18. xfer K2 A19 B19. xfer K2 A20 B20.
          xfer K2 A21 B21. xfer K2 A22 B22. xfer K2 A26 B26.
          assert (S3 : exists r, msteps RSEGS (mkst r2 (0x14410%bv : word) m2 rom) (mkst r (0x14418 : word) m2 rom)
            /\ ADP r (off + Bv) A' /\ lkeeps hk r2 r).
          { eexists. split.
            - stepz F_143b0 D_143b0.
              stepz F_143b4 D_143b4.
              zval (off + Bv + Bv) ltac:(rewrite mod_small_32 by lia; rewrite sx32_small by lia; f_equal; lia).
              apply mst_refl.
            - unfold ADP, ADH. post. }
          destruct S3 as (r3 & M3 & P3 & K3).
          exists r3, m2. split; [|split; [exact P3 | split; [exact HM2|]]].
          - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. exact M3.
          - intros x Hx. rewrite (K3 x Hx). rewrite (K2 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
        Qed.

        Lemma adl_loop : forall (k : nat) regs m off,
          ADP regs off (adler_spec 1 (DD off)) -> MI m -> 0 <= off ->
          off + Z.of_nat k * Bv <= n < off + (Z.of_nat k + 1) * Bv ->
          exists r m', msteps RSEGS (mkst regs (0x14418 : word) m rom) (mkst r (0x14424 : word) m' rom)
            /\ MI m' /\ lkeeps hk regs r
            /\ getr r 11 = Z_to_bv 64 (off + Z.of_nat k * Bv)
            /\ getr r 10 = Z_to_bv 64 (adler_spec 1 (DD (off + Z.of_nat k * Bv)))
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 21 = Z_to_bv 64 Tv
            /\ getr r 26 = Z_to_bv 64 4294967295.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart M0 HM0f Bv Tv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp;
          @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @M0; @HM0f; @Bv; @Tv; @HBv]).
          induction k as [|k IH]; intros regs m off HP HM Hoff Hk.
          - change (Z.of_nat 0) with 0 in *. rewrite Z.mul_0_l, Z.add_0_r.
            destruct HP as ((R2 & R8 & R9 & R18 & R19 & R20 & R21 & R26 & R22 & R10) & R11).
            ranges. pose proof (Bv_range mem data Bv HBv) as HB'.
            assert (S : exists r, msteps RSEGS (mkst regs (0x14418 : word) m rom) (mkst r (0x14424 : word) m rom)
              /\ getr r 11 = Z_to_bv 64 off /\ getr r 10 = Z_to_bv 64 (adler_spec 1 (DD off))
              /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
              /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 21 = Z_to_bv 64 Tv
              /\ getr r 26 = Z_to_bv 64 4294967295
              /\ lkeeps hk regs r).
            { eexists. split.
              - stepb_ft F_143b8 D_143b8 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
                stepz F_143bc D_143bc. stepz F_143c0 D_143c0. rewrite (mod_small_32 off) by lia.
                apply mst_refl.
              - post. }
            destruct S as (r & M & V11 & V10 & V2 & V8 & V9 & V18 & V19 & V21 & V26 & K).
            exists r, m. split; [exact M|]. split; [exact HM|]. split; [exact K|]. repeat split; assumption.
          - pose proof (Bv_range mem data Bv HBv) as HB'.
            assert (Hk' : off + Bv + Z.of_nat k * Bv <= n < off + Bv + (Z.of_nat k + 1) * Bv)
              by (rewrite Nat2Z.inj_succ in Hk; lia).
            destruct HP as (HH & R11).
            pose proof HH as (R2 & R8 & R9 & R18 & R19 & R20 & R21 & R26 & R22 & R10). ranges.
            destruct (adl_iter regs m off _ HH HM Hoff ltac:(lia) eq_refl) as (r1 & m1 & M1 & HP1 & HM1 & K1).
            destruct (IH r1 m1 (off + Bv) HP1 HM1 ltac:(lia) Hk')
              as (r & m' & M & HM' & K & V11 & V10 & V2 & V8 & V9 & V18 & V19 & V21 & V26).
            exists r, m'. replace (off + Z.of_nat (S k) * Bv) with (off + Bv + Z.of_nat k * Bv) by lia.
            split.
            { stepb_tk F_143b8 D_143b8 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
              eapply msteps_trans; [exact M1 | exact M]. }
            split; [exact HM'|]. split; [eapply lkeeps_trans; [exact K1 | exact K]|].
            repeat split; assumption.
        Qed.

        Lemma phase3a : forall regs m (q : nat),
          getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
          getr regs 18 = Z_to_bv 64 1 -> getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 Bv ->
          getr regs 21 = Z_to_bv 64 Tv -> getr regs 26 = Z_to_bv 64 4294967295 ->
          MI m -> Z.of_nat q * Bv <= n < (Z.of_nat q + 1) * Bv ->
          exists r m', msteps RSEGS (mkst regs (0x143e0 : word) m rom) (mkst r (0x14424 : word) m' rom)
            /\ MI m' /\ lkeeps hk regs r
            /\ getr r 11 = Z_to_bv 64 (Z.of_nat q * Bv)
            /\ getr r 10 = Z_to_bv 64 (adler_spec 1 (DD (Z.of_nat q * Bv)))
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 21 = Z_to_bv 64 Tv
            /\ getr r 26 = Z_to_bv 64 4294967295.
        Proof using fx mem sp rom Hsp Hstk data n HF Hapart M0 HM0f Bv Tv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp;
          @rom; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @M0; @HM0f; @Bv; @Tv; @HBv]).
          intros regs m q R2 R8 R9 R18 R19 R20 R21 R26 HM Hq.
          ranges. pose proof (Bv_range mem data Bv HBv) as HB'.
          pose proof (harness_adler_init) as HI. rewrite <- (D_nil mem data) in HI.
          destruct q as [|k].
          -
            change (Z.of_nat 0) with 0 in *. rewrite Z.mul_0_l in *.
            assert (S : exists r, msteps RSEGS (mkst regs (0x143e0 : word) m rom) (mkst r (0x14424 : word) m rom)
              /\ getr r 11 = Z_to_bv 64 0 /\ getr r 10 = Z_to_bv 64 1
              /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
              /\ getr r 18 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 n /\ getr r 21 = Z_to_bv 64 Tv
              /\ getr r 26 = Z_to_bv 64 4294967295
              /\ lkeeps hk regs r).
            { eexists. split.
              - stepb_ft F_14380 D_14380 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
                stepz F_14384 D_14384. stepz F_14388 D_14388. stepz F_1438c D_1438c.
                apply mst_refl.
              - post. }
            destruct S as (r & M & V11 & V10 & V2 & V8 & V9 & V18 & V19 & V21 & V26 & K).
            exists r, m. rewrite HI. split; [exact M|]. split; [exact HM|]. split; [exact K|].
            repeat split; assumption.
          -
            assert (Hk : 0 + Bv + Z.of_nat k * Bv <= n < 0 + Bv + (Z.of_nat k + 1) * Bv)
              by (rewrite Nat2Z.inj_succ in Hq; lia).
            assert (S : exists r, msteps RSEGS (mkst regs (0x143e0 : word) m rom) (mkst r (0x143f8 : word) m rom)
              /\ ADH r 0 1 /\ lkeeps hk regs r).
            { eexists. split.
              - stepb_tk F_14380 D_14380 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
                stepz F_14390 D_14390. stepz F_14394 D_14394.
                apply mst_refl.
              - unfold ADH. post. }
            destruct S as (r0 & MS0 & HA0 & K0).
            destruct (adl_iter r0 m 0 1 HA0 HM ltac:(lia) ltac:(lia) (eq_sym HI)) as (r1 & m1 & M1 & HP1 & HM1 & K1).
            destruct (adl_loop k r1 m1 (0 + Bv) HP1 HM1 ltac:(lia) Hk)
              as (r & m' & M & HM' & K & V11 & V10 & V2 & V8 & V9 & V18 & V19 & V21 & V26).
            exists r, m'. replace (Z.of_nat (S k) * Bv) with (0 + Bv + Z.of_nat k * Bv) by lia.
            split.
            { eapply msteps_trans; [exact MS0|]. eapply msteps_trans; [exact M1 | exact M]. }
            split; [exact HM'|].
            split; [eapply lkeeps_trans; [exact K0|]; eapply lkeeps_trans; [exact K1 | exact K]|].
            repeat split; assumption.
        Qed.
      End LOOPA.

      Lemma phase3b : forall regs m offq A,
        getr regs 10 = Z_to_bv 64 A -> getr regs 11 = Z_to_bv 64 offq ->
        getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
        getr regs 18 = Z_to_bv 64 1 -> getr regs 19 = Z_to_bv 64 n -> getr regs 21 = Z_to_bv 64 (n - offq) ->
        getr regs 26 = Z_to_bv 64 4294967295 ->
        MI m -> 0 <= offq <= n -> A = adler_spec 1 (DD offq) ->
        exists r m', msteps RSEGS (mkst regs (0x14424 : word) m rom) (mkst r (0x14480 : word) m' rom)
          /\ MI m' /\ lkeeps hk regs r /\ getr r 2 = Z_to_bv 64 (usp - 112).
      Proof using fx mem sp rom Hsp Hstk data n HF Hapart M0 HM0f. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @Hsp;
        @Hstk; @data; @n; @HF; @Hapart; @M0; @HM0f]).
        intros regs m offq A R10 R11 R2 R8 R9 R18 R19 R21 R26 HM Hoff HA.
        ranges. minvs.
        assert (HAr : 0 <= A < two32) by (rewrite HA; apply adler_spec_1_range).
        set (T := n - offq) in *.
        assert (S1 : exists r, msteps RSEGS (mkst regs (0x14424 : word) m rom) (mkst r
          (BV 64 Symbols.Plain.s_adler32_z : word) m rom)
          /\ getr r 1 = (0x14434%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
          /\ getr r 10 = Z_to_bv 64 A /\ getr r 11 = Z_to_bv 64 (udata + offq) /\ getr r 12 = Z_to_bv 64 T
          /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
          /\ getr r 19 = Z_to_bv 64 n /\ getr r 26 = Z_to_bv 64 4294967295
          /\ lkeeps hk regs r).
        { eexists. split.
          - stepz F_143c4 D_143c4. rewrite <- (mod32_land A), (mod_small_32 A) by lia.
            stepz F_143c8 D_143c8. stepz F_143cc D_143cc. stepz F_143d0 D_143d0.
            apply mst_refl.
          - post. }
        destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A26 & K1).
        destruct (s0_adler32_z r1 m rom (0x14434%bv : word) (usp - 112) A (udata + offq) T
                    A1 ltac:(retok) A2 A10 A11 A12
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply (Mstk m); [exact HM | lia | change (Z.of_nat 32) with 32; lia])
                    ltac:(intros _; lia) ltac:(apply Mimg; exact HM)
                    ltac:(apply (Mrdo m offq T HM); lia))
          as (r2 & m2 & M2 & V2 & K2 & F2).
        rewrite (Mbytes m offq T HM) in V2 by lia.
        change (bytes_at RSEGS mem (udata + offq) (Z.to_nat T)) with (CC offq T) in V2.
        assert (EADL : adler32_z_model A (CC offq T) = adler_spec 1 (DD n)).
        { rewrite HA. replace (DD n) with (DD (offq + T)) by (f_equal; lia). rewrite D_CH by lia.
          apply harness_adler_stream; [apply D_bytes | apply CH_bytes]. }
        rewrite EADL in V2. set (ADL := adler_spec 1 (DD n)) in V2.
        assert (HADL : 0 <= ADL < two32) by (subst ADL; apply adler_spec_1_range).
        pose proof (sx32_range ADL HADL) as HsxA.
        assert (HM2 : MI m2) by (eapply (Mframe m m2); [exact HM | exact F2 | lia | lia | lia]).
        xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A18 B18. xfer K2 A19 B19. xfer K2 A26 B26.
        assert (S3 : exists r, msteps RSEGS (mkst r2 (0x14434%bv : word) m2 rom) (mkst r
          (BV 64 Symbols.Plain.s_adler32 : word) m2 rom)
          /\ getr r 1 = (0x1444c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
          /\ getr r 10 = Z_to_bv 64 1 /\ getr r 11 = Z_to_bv 64 udata /\ getr r 12 = Z_to_bv 64 n
          /\ getr r 20 = Z_to_bv 64 ADL /\ getr r 21 = Z_to_bv 64 (sx32 ADL)
          /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 1
          /\ getr r 19 = Z_to_bv 64 n /\ getr r 26 = Z_to_bv 64 4294967295
          /\ lkeeps hk r2 r).
        { eexists. split.
          - stepz F_143d4 D_143d4. stepz F_143d8 D_143d8. rewrite (mod_small_32 ADL) by lia.
            stepz F_143dc D_143dc. stepz F_143e0 D_143e0. stepz F_143e4 D_143e4. stepz F_143e8 D_143e8.
            apply mst_refl.
          - post. }
        destruct S3 as (r3 & M3 & B1 & B2' & B10 & B11 & B12 & B20 & B21 & B8' & B9' & B18' & B19' & B26' & K3).
        destruct (s0_adler32 r3 m2 rom (0x1444c%bv : word) (usp - 112) 1 udata n n
                    B1 ltac:(retok) B2' B10 B11 B12
                    ltac:(lia) ltac:(rewrite Z.mod_small; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply (Mstk m2); [exact HM2 | lia | change (Z.of_nat 32) with 32; lia])
                    ltac:(intros _; lia) ltac:(apply Mimg; exact HM2)
                    (Mrd m2 HM2))
          as (r4 & m4 & M4 & V4 & K4 & F4).
        rewrite <- (Z.add_0_r udata) in V4. rewrite (Mbytes m2 0 n HM2) in V4 by lia.
        rewrite (Z.add_0_r udata) in V4. change (bytes_at RSEGS mem udata (Z.to_nat n)) with (DD n) in V4.
        pose proof (harness_adler_whole (DD n) (D_bytes mem data n)) as EW. unfold adler32_model in EW.
        rewrite EW in V4. fold ADL in V4.
        assert (HM4 : MI m4) by (eapply (Mframe m2 m4); [exact HM2 | exact F4 | lia | lia | lia]).
        xfer K4 B2' C2. xfer K4 B8' C8. xfer K4 B9' C9. xfer K4 B18' C18. xfer K4 B19' C19.
        xfer K4 B20 C20. xfer K4 B21 C21. xfer K4 B26' C26.
        assert (S5 : exists r, msteps RSEGS (mkst r4 (0x1444c%bv : word) m4 rom) (mkst r
          (BV 64 Symbols.Plain.s_f_151e4 : word) m4 rom)
          /\ getr r 1 = (0x14468%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
          /\ getr r 10 = Z_to_bv 64 ADL /\ getr r 11 = Z_to_bv 64 ADL /\ getr r 12 = Z_to_bv 64 n
          /\ getr r 9 = Z_to_bv 64 ADL /\ getr r 8 = Z_to_bv 64 n
          /\ getr r 19 = Z_to_bv 64 n /\ getr r 26 = Z_to_bv 64 4294967295
          /\ lkeeps hk r4 r).
        { eexists. split.
          - stepz F_143ec D_143ec. rewrite (mod_small_32 ADL) by lia.
            stepb_ft F_143f0 D_143f0 ltac:(rwR; apply c_eq_refl).
            stepz F_143f4 D_143f4. rewrite <- (mod32_land ADL), (mod_small_32 ADL) by lia.
            stepz F_143f8 D_143f8. rewrite <- (mod32_land ADL), (mod_small_32 ADL) by lia.
            stepz F_143fc D_143fc. stepz F_14400 D_14400. stepz F_14404 D_14404.
            apply mst_refl.
          - post. }
        destruct S5 as (r5 & M5 & C1 & D2 & D10 & D11 & D12 & D9 & D8 & D19 & D26 & K5).
        destruct (s0_adler32_combine r5 m4 rom (0x14468%bv : word) ADL ADL n C1 ltac:(retok) D10 D11 D12
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply Mimg; exact HM4)) as (r6 & M6 & V6 & K6).
        set (CMB := adler32_combine_model ADL ADL n) in V6.
        xfer K6 D2 E2. xfer K6 D8 E8. xfer K6 D9 E9. xfer K6 D19 E19. xfer K6 D26 E26.
        assert (S7 : exists r, msteps RSEGS (mkst r6 (0x14468%bv : word) m4 rom) (mkst r
          (BV 64 Symbols.Plain.s_f_151e4 : word) m4 rom)
          /\ getr r 1 = (0x1447c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
          /\ getr r 10 = Z_to_bv 64 ADL /\ getr r 11 = Z_to_bv 64 ADL /\ getr r 12 = Z_to_bv 64 n
          /\ getr r 18 = Z_to_bv 64 CMB
          /\ lkeeps hk r6 r).
        { eexists. split.
          - stepz F_14408 D_14408. stepz F_1440c D_1440c. stepz F_14410 D_14410. stepz F_14414 D_14414.
            stepz F_14418 D_14418. apply mst_refl.
          - post. }
        destruct S7 as (r7 & M7 & E1 & F2' & F10 & F11 & F12 & F18 & K7).
        destruct (s0_adler32_combine r7 m4 rom (0x1447c%bv : word) ADL ADL n E1 ltac:(retok) F10 F11 F12
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply Mimg; exact HM4)) as (r8 & M8 & V8 & K8).
        fold CMB in V8.
        xfer K8 F2' G2. xfer K8 F18 G18.
        assert (S9 : exists r, msteps RSEGS (mkst r8 (0x1447c%bv : word) m4 rom) (mkst r (0x14480 : word) m4 rom)
          /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ lkeeps hk r8 r).
        { eexists. split.
          - stepb_ft F_1441c D_1441c ltac:(rwR; apply c_eq_refl). apply mst_refl.
          - post. }
        destruct S9 as (r9 & M9 & X2 & K9).
        exists r9, m4. split.
        { eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
          eapply msteps_trans; [exact M7|]. eapply msteps_trans; [exact M8|]. exact M9. }
        split; [exact HM4|]. split; [|exact X2].
        intros x Hx.
        rewrite (K9 x Hx). rewrite (K8 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K7 x Hx).
        rewrite (K6 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K5 x Hx).
        rewrite (K4 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K3 x Hx).
        rewrite (K2 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
      Qed.
    End WithM0.

    Lemma fuzz_main : forall regs,
      getr regs 1 = ret -> getr regs 2 = sp -> getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
      exists regs' mem',
        msteps RSEGS (mkst regs (BV 64 Symbols.Plain.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst regs' ret mem' rom)
        /\ keeps_cs regs regs' /\ getr regs' 10 = Z_to_bv 64 0 /\ frame_mod mem mem' (FRR sp).
    Proof using fx mem sp ret rom Hret Hsp Hstk data n HF Hapart. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @ret; @rom;
      @Hret; @Hsp; @Hstk; @data; @n; @HF; @Hapart; @Bv; @HBv; @M0; @HM0f]).
      intros regs R1 R2 R10 R11. ranges.
      assert (R2' : getr regs 2 = Z_to_bv 64 usp) by (rewrite R2; apply word_zv).
      set (M := M13r regs).
      pose proof (M13_frame mem sp Hsp regs) as HMf. fold M in HMf.
      pose proof (M13_img regs data n HF) as HMi. fold M in HMi.
      pose proof (minv_M0 sp M HMi) as HM.
      destruct (prologue_run mem sp rom Hsp Hstk regs data n R2' R10 R11)
        as (r1 & M1 & P1 & P2 & P8 & P9 & P10 & P11 & P12 & K1). fold M in M1.
      destruct (s0_crc32_null r1 M rom (0x14240%bv : word) P1 ltac:(retok) P11) as (r2 & M2 & V2 & K2).
      xfer K2 P2 Q2. xfer K2 P8 Q8. xfer K2 P9 Q9.
      destruct (segB rom r2 M V2) as (r3 & M3 & A1 & A19 & A10 & A11 & A12 & A2 & A8 & A9 & K3).
      rewrite Q2 in A2. rewrite Q8 in A8. rewrite Q9 in A9.
      destruct (s0_adler32_null r3 M rom (0x14254%bv : word) A1 ltac:(retok) A11 A12) as (r4 & M4 & V4 & K4).
      xfer K4 A2 B2. xfer K4 A8 B8. xfer K4 A9 B9. xfer K4 A19 B19.
      assert (B9' : getr r4 9 = Z_to_bv 64 udata) by (rewrite B9; apply word_zv).
      destruct (Frd _ _ _ _ HF 0 ltac:(lia)) as [bb Hbb]. rewrite Z.add_0_r in Hbb.
      assert (Hb0 : bv_unsigned bb = b0 mem data) by (unfold b0; symmetry; exact (byte_at_rdn RSEGS mem udata bb Hbb)).
      assert (Hbb' : rdn RSEGS M (Z_to_bv 64 udata) 1 = Some [bb]).
      { rewrite <- Hbb. apply (frame_mod_rdn RSEGS mem M (FRR sp) 1 (Z_to_bv 64 udata) HMf).
        - intros i Hi. cbn [outside FRR]. split; [|exact I]. unfold in_rng, FR.
          rewrite (u64_lit udata) by lia. rewrite !u64_lit by lia. lia.
        - rewrite u64_lit by lia. change (Z.of_nat 1) with 1. lia. }
      remember (B mem data) as Bv eqn:HBv.
      destruct (segC mem sp rom data n HF r4 M bb Bv V4 B8 B9' B19 Hbb' Hb0 HBv)
        as (r5 & M5 & C1 & C10 & C18 & C20 & C22 & C26 & C2 & C8 & C9 & K5).
      rewrite B2 in C2.
      destruct (gen_run M rom (0x1428c%bv : word) ltac:(retok) HMi r5 Bv C1 C10 ltac:(lia)) as (r6 & M6 & V6 & K6).
      rewrite (gen_fold Bv ltac:(lia)) in V6. remember (crc32_combine_gen Bv) as OPv eqn:HOPv.
      pose proof (OPv_range Bv OPv HOPv) as HOPr.
      xfer K6 C2 D2'. xfer K6 C8 D8. xfer K6 C9 D9. xfer K6 C18 D18. xfer K6 C20 D20. xfer K6 C22 D22. xfer K6 C26 D26.
      destruct (segD mem sp rom data n HF r6 M OPv V6 D8 D22 HOPr)
        as (r7 & M7 & E25 & E21 & E19 & E23 & E2 & E8 & E9 & E18 & E20 & E22 & E26 & K7).
      rewrite D2' in E2. rewrite D9 in E9. rewrite D18 in E18. rewrite D20 in E20. rewrite D26 in E26.
      remember (Z.to_nat (n / Bv)) as k eqn:Hkdef.
      assert (Hk : Z.of_nat k = n / Bv) by (rewrite Hkdef, Z2Nat.id; [reflexivity | apply Z.div_pos; lia]).
      destruct (chunk_arith n Bv (Z.of_nat k) ltac:(lia) ltac:(lia) Hk) as (Hkb & Hmod & Hk0).
      pose proof harness_crc_init as HCI. rewrite <- (D_nil mem data) in HCI.
      assert (HCRH : CRH sp data n Bv OPv r7 0 (crc32_spec 0 (DD 0))).
      { rewrite HCI. unfold CRH. repeat split; assumption. }
      destruct (crc_loop mem sp rom Hsp Hstk data n HF Hapart s0_crc32_z M HMf Bv OPv HBv HOPv k r7 M 0 HCRH HM ltac:(lia) Hkb)
        as (r8 & m8 & M8 & HM8 & K8 & F10 & F23 & F2 & F8 & F9 & F18 & F19 & F20 & F22 & F26).
      rewrite Z.add_0_l in F10, F23.
      assert (Hoffq : 0 <= Z.of_nat k * Bv <= n) by lia.
      destruct (phase2 mem sp rom Hsp Hstk data n HF Hapart s0_crc32_z s0_crc32 M HMf Bv HBv r8 m8 (Z.of_nat k * Bv)
                  F10 F23 F2 F8 F9 F18 F19 F20 F22 F26 HM8 Hoffq ltac:(lia) Hmod)
        as (r9 & m9 & M9 & HM9 & K9 & G2 & G8 & G9 & G18 & G19 & G20 & G21 & G26).
      destruct (phase3a M HMf Bv (n - Z.of_nat k * Bv) HBv r9 m9 k G2 G8 G9 G18 G19 G20 G21 G26 HM9 ltac:(lia))
        as (r10 & m10 & M10 & HM10 & K10 & I11 & I10 & I2 & I8 & I9 & I18 & I19 & I21 & I26).
      destruct (phase3b M HMf r10 m10 (Z.of_nat k * Bv) _ I10 I11 I2 I8 I9 I18 I19 I21 I26 HM10 Hoffq eq_refl)
        as (r11 & m11 & M11 & HM11 & K11 & J2).
      pose proof (M13_slots regs) as (E1 & S8 & S9 & S18 & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27).
      fold M in E1, S8, S9, S18, S19, S20, S21, S22, S23, S24, S25, S26, S27.
      pose proof (minv_slot mem sp Hsp data n HF Hapart M m11) as SL.
      destruct (epilogue_run sp ret rom Hret r11 m11 (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18)
                  (getr regs 19) (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24)
                  (getr regs 25) (getr regs 26) (getr regs 27) J2 R1
                  ltac:(rewrite (SL _ HM11) by lia; exact E1) ltac:(rewrite (SL _ HM11) by lia; exact S8)
                  ltac:(rewrite (SL _ HM11) by lia; exact S9) ltac:(rewrite (SL _ HM11) by lia; exact S18)
                  ltac:(rewrite (SL _ HM11) by lia; exact S19) ltac:(rewrite (SL _ HM11) by lia; exact S20)
                  ltac:(rewrite (SL _ HM11) by lia; exact S21) ltac:(rewrite (SL _ HM11) by lia; exact S22)
                  ltac:(rewrite (SL _ HM11) by lia; exact S23) ltac:(rewrite (SL _ HM11) by lia; exact S24)
                  ltac:(rewrite (SL _ HM11) by lia; exact S25) ltac:(rewrite (SL _ HM11) by lia; exact S26)
                  ltac:(rewrite (SL _ HM11) by lia; exact S27))
        as (r12 & M12 & Q10 & Z1 & Z2 & Z8 & Z9 & Z18 & Z19 & Z20 & Z21 & Z22 & Z23 & Z24 & Z25 & Z26 & Z27 & K12).
      exists r12, m11. split; [|split; [|split]].
      - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
        eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
        eapply msteps_trans; [exact M7|]. eapply msteps_trans; [exact M8|]. eapply msteps_trans; [exact M9|].
        eapply msteps_trans; [exact M10|]. eapply msteps_trans; [exact M11|]. exact M12.
      - apply keeps_cs_of; try assumption.
        + intros x Hx.
          rewrite (K12 x Hx). rewrite (K11 x Hx). rewrite (K10 x Hx). rewrite (K9 x Hx). rewrite (K8 x Hx).
          rewrite (K7 x Hx). rewrite (K6 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K5 x Hx).
          rewrite (K4 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K3 x Hx).
          rewrite (K2 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
        + rewrite Z2, R2. symmetry. apply word_zv.
      - exact Q10.
      - destruct HM11 as [Hf11 _].
        eapply frame_mod_trans_same; [exact HMf|].
        eapply frame_mod_weaken; [| exact Hf11].
        intros a [Ha _]. cbn [outside R80]. split; [|exact I].
        unfold R80, FRR, FR, in_rng in *. rewrite !u64_lit in Ha |- * by lia. lia.
    Qed.
  End InRange.
End MAIN.


Theorem s0_fuzz : s0_fuzz_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @mem; @rom; @ret; @sp; @data; @n; @Hret; @Hsp; @Hstk; @Hapart; @HF; @M0;
  @HM0f]).
  intros regs mem rom ret sp data n R1 Hret R2 R10 R11 Hn Hdata Hnw Hsp Hrd Hstk Hapart Himg.
  pose proof (u64_range data).
  assert (Hnr : 0 <= n < 2 ^ 64) by lia.
  change [(Z_to_bv 64 (bv_unsigned sp - 192), 192%Z)] with (FRR sp).
  destruct (Z.le_gt_cases 1 n) as [H1|H1]; [destruct (Z.le_gt_cases n 1048576) as [H2|H2]|].
  -
    assert (HC : fzH mem sp data n).
    { constructor.
      - lia.
      - exact Hdata.
      - exact Hnw.
      - unfold FR; lia.
      - intros i Hi. exact (Hrd ltac:(lia) i Hi).
      - exact Hstk.
      - apply img_ok_of_hyp. exact Himg. }
    exact (fuzz_main mem sp ret rom Hret Hsp Hstk data n HC ltac:(apply Hapart; lia) regs R1 R2 R10 R11).
  - apply (fuzz_trivial mem sp ret rom Hret Hsp Hstk regs n R1 R2 R11); lia.
  - apply (fuzz_trivial mem sp ret rom Hret Hsp Hstk regs n R1 R2 R11); lia.
Qed.
End FXG.
End S0Fuzz.
