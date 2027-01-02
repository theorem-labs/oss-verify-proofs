(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0FuzzStmt.v (lines 1-33),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67. Addresses of this build written as names of its symbol module,
   Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0FuzzA.v (lines 1-372), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 24 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), its comments reworded, from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_cop.v (lines 1-235), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 6 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]; an Import of FuzzMem, for that
   file's #[export] ::= of the flag. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local; FuzzMem's #[export]
   redefinition of the same tactic made Local too, so the Import of FuzzMem no longer brings it. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0FuzzB.v (lines 1-232), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 6 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, x2n_range and x2n_nz named through S0UFuzzBase, U0 names as S0U), module paths pointing at the kept copies
   in asan_agrees_alloc_forced_only (CatSim at AS.CatSim), its comments reworded, from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_comb.v (lines 1-646), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 15 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]; an Import of FuzzMem, for that
   file's #[export] ::= of the flag. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, x2n_range and x2n_nz named through S0UFuzzBase, U0 names as S0U), module paths pointing at the kept copies
   in asan_agrees_alloc_forced_only (CatSim at AS.CatSim), its comments reworded, from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_gen.v (lines 1-437), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 10 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]; an Import of FuzzMem, for that
   file's #[export] ::= of the flag. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0FuzzC.v (lines 1-307), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_adlc.v (lines 1-353),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 28 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]; an Import of FuzzMem, for that
   file's #[export] ::= of the flag. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local; FuzzMem's #[export] redefinition
   of the same tactic made Local too, so the Import of FuzzMem no longer brings it; 1 Local
   redefinition of a tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_adlerA.v (lines
   1-948), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 31 section
   lemmas; its top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_adlerB.v (lines
   1-653), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 13 section
   lemmas; its top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_adler.v (lines
   1-483), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 19 section
   lemmas; its top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0FuzzD.v (lines 1-367), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 5 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz.v (lines 1-350), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 16 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets; its top-level ::= of
   Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local; 1 Local redefinition of a
   tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: 13 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 22 comments are reworded in the modules S0UFuzz_cop (2),
   S0UFuzz_comb (12), S0UFuzz_gen (7), S0UFuzz_adlerA (1); 8 comments are removed in the modules S0UFuzzA (1), S0UFuzzB
   (1), S0UFuzzC (1), S0UFuzz_adlc (1), S0UFuzz_adlerA (1), S0UFuzz_adlerB (1), S0UFuzz_adler (1), S0UFuzzD (1); a new
   comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzzStmt.v,
   sha256 5e94ada027cbef7532b4a0e89105be4d63544f59f45f402437020337b4a204af;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzzA.v,
   sha256 24f95aba406ddec307207140521ee7ea6a5724167453871a10252a1fcac365a2;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_cop.v,
   sha256 eceb6d9253a739d987e057a1ea946154f95c39e425afb17eb2bea82bd6eabe93;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzzB.v,
   sha256 3304ac1b77c39286569915c5c88eba8eee2c9b8f244b421e8151abb944f84128;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_comb.v,
   sha256 40d6fc16636f79353870dd97bda456cb8cab4e21544194fb684d73e61d6fa0e9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_gen.v,
   sha256 5f275c450940a7ab13e09f8c48465a218df59640131aeadafc13249c719b641c;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzzC.v,
   sha256 5944019f7b5b602256e67c1385a654c85fa16a5d6a7843db60d7b9b6b0af3d76;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_adlc.v,
   sha256 7117b8128c0828b5c9fbd5e14c9581fc216eca688cefbd56cbe4a4b6977887f9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_adlerA.v,
   sha256 201d2cd18996ad4d7261e98191a7dc285f0e1e637aef03f44b725bbf559ef3cf;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_adlerB.v,
   sha256 1d88481d691de13dd15797230c82613de77e5a822738060e0f4bac9fa372abf6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_adler.v,
   sha256 8d5ec1f3721f7838fb3785ad59af82c6e5c215e048166f6422358dd18fa12252;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzzD.v,
   sha256 b1723923dd6dc471bd3fe773a1ec0b706ebc7721bc86c5dfbf78d6b71d4cd728;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz.v,
   sha256 e7ddcbe70543e1464f3b9b77ef51627f9946152a7cb31504c697ab96343d1166. *)
(* 13 modules, each named after the file that it was; other files name them UbsanAdlerWalksAndFuzzTarget.<module>.
   What they hold:
   - adler32 and adler32_z in the UBSan image: S0UFuzz_adlerA, S0UFuzz_adlerB, S0UFuzz_adler;
   - the walk of the fuzz target's body in the UBSan image: S0UFuzzA, S0UFuzzB, S0UFuzzC, S0UFuzzD, S0UFuzz;
   - crc32's combine functions in the UBSan image: S0UFuzz_cop, S0UFuzz_comb, S0UFuzz_gen;
   - adler32_combine in the UBSan image: S0UFuzz_adlc;
   - the statement about the fuzz target's function LLVMFuzzerTestOneInput in the UBSan image: S0UFuzzStmt. *)
From LinuxProcessSemantics Require LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia NArith.NArith Bool.Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOk Hoare WalkBasics LiaFast WalkBasicsAndTraceLemmas_StepTac
  WalkBasicsAndChecksumLemmas TraceLemmas_Files FuzzLib FuzzZ FuzzCk FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface
  UbsanCrcWalks S0UFuzz_code14 FuzzAdlerLib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel CkMathCrc
  CkMathAdler CkHarness ChecksumModel CkWalk.

Module S0UFuzzStmt.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import Tgt_checksum_fuzzer_ubsan.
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


Definition u0_fuzz_stmt : Prop := forall regs mem rom (ret sp data : word) (n : Z),
  getr regs 1 = ret -> ret_ok ret -> getr regs 2 = sp ->
  getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
  (0 <= n)%Z ->
  (1 <= bv_unsigned data)%Z ->
  (bv_unsigned data + n < 2 ^ 64)%Z ->
  (240 <= bv_unsigned sp)%Z ->
  ((1 <= n <= 1048576)%Z -> forall i, (0 <= i < n)%Z ->
      exists b, rdn Tgt_checksum_fuzzer_ubsan.M.loaded_segments mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b]) ->
  store_ok Tgt_checksum_fuzzer_ubsan.M.loaded_segments mem (Z_to_bv 64 (bv_unsigned sp - 240)) 240 = true ->
  ((1 <= n <= 1048576)%Z -> (bv_unsigned data + n <= bv_unsigned sp - 240)%Z) ->
  (forall j, (0 <= j < 0x1494)%Z -> mem (Z_to_bv 64 (Symbols.Ubsan.s_crc_table + j)) = None) ->
  exists regs' mem',
    msteps Tgt_checksum_fuzzer_ubsan.M.loaded_segments (mkst regs (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput : word)
      mem rom) (mkst regs' ret mem' rom)
    /\ keeps_cs regs regs'
    /\ getr regs' 10 = Z_to_bv 64 0
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 240), 240%Z)].
End FXG.
End S0UFuzzStmt.

Module S0UFuzzA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface S0UFuzzStmt UbsanCrcWalks.S0UFuzz_crc.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).


Definition hk : list reg := [3; 4]%bv.

Definition R128 (sp : word) : list (word * Z) := [(Z_to_bv 64 (bv_unsigned sp - 240), 128%Z)].

Definition MINV (sp : word) (M0 m : word -> option byte) : Prop := frame_mod M0 m (R128 sp) /\ img_ok m.

Definition HD (mem : word -> option byte) (data : word) (k : Z) : list Z :=
  bytes_at USEGS mem (bv_unsigned data) (Z.to_nat k).
Definition CHK (mem : word -> option byte) (data : word) (off k : Z) : list Z :=
  bytes_at USEGS mem (bv_unsigned data + off) (Z.to_nat k).
Definition hb0 (mem : word -> option byte) (data : word) : Z := byte_at USEGS mem (bv_unsigned data).
Definition hB (mem : word -> option byte) (data : word) : Z := if hb0 mem data =? 0 then 1 else hb0 mem data.

Record u0H (mem : word -> option byte) (sp data : word) (n : Z) (M0 : word -> option byte) : Prop := U0H {
  Un     : 1 <= n <= 1048576;
  Udata  : 1 <= bv_unsigned data;
  Unw    : bv_unsigned data + n < 2 ^ 64;
  Usp    : 240 <= bv_unsigned sp;
  Urd    : forall i, 0 <= i < n -> exists b : byte, rdn USEGS mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b];
  Ustk   : store_ok USEGS mem (Z_to_bv 64 (bv_unsigned sp - 240)) 240 = true;
  Uimg   : img_ok mem;
  Uapart : bv_unsigned data + n <= bv_unsigned sp - 240;
  UM0f   : frame_mod mem M0 (FRR sp);
  UM0i   : img_ok M0;
  UM0s   : rdn USEGS M0 (Z_to_bv 64 (bv_unsigned sp - 112)) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1)) }.

Lemma HD_bytes : forall mem data k, bytes (HD mem data k).
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HU; @mem; @Hstk; @Hsp]). intros. unfold HD, bytes. apply
  bytes_at_range. Qed.
Lemma CHK_bytes : forall mem data off k, bytes (CHK mem data off k).
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HU; @mem; @Hstk; @Hsp]). intros. unfold CHK, bytes. apply
  bytes_at_range. Qed.
Lemma CHK_len : forall mem data off k, 0 <= k -> Zlen (CHK mem data off k) = k.
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HU; @mem; @Hstk; @Hsp]). intros. unfold CHK, Zlen. rewrite
  bytes_at_length. lia. Qed.
Lemma HD_0 : forall mem data, HD mem data 0 = [].
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HU; @mem; @Hstk; @Hsp]). intros. reflexivity. Qed.
Lemma hb0_range : forall mem data, 0 <= hb0 mem data < 256.
Proof using . ltac2:(PinC.pin_clear [@data; @sp; @HU; @mem; @Hstk; @Hsp]). intros. unfold hb0. apply byte_at_range. Qed.
Lemma hB_range : forall mem data, 1 <= hB mem data <= 256.
Proof using . ltac2:(PinC.pin_clear [@mem; @data; @sp; @HU; @Hstk; @Hsp]). intros. unfold hB. pose proof (hb0_range mem
  data). destruct (Z.eqb_spec (hb0 mem data) 0); lia. Qed.



Section INV.
  Variables (mem : word -> option byte) (sp data : word) (n : Z) (M0 : word -> option byte).
  Hypothesis HU : u0H mem sp data n M0.
  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation udata := (bv_unsigned data).

  Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp); destruct HU.

  Lemma minv_M0_ : MINV sp M0 M0.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]). split; [apply
    frame_mod_refl | exact (UM0i _ _ _ _ _ HU)]. Qed.

  Lemma minv_img_ : forall m, MINV sp M0 m -> img_ok m.
  Proof using sp M0. ltac2:(PinC.pin_clear [@sp; @M0; @data; @HU; @mem; @Hstk; @Hsp]). intros m [_ H]; exact H. Qed.

  Lemma minv_grows_ : forall m, MINV sp M0 m -> mem_grows mem m.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m [[_ Hg] _]. destruct (UM0f _ _ _ _ _ HU) as [_ Hg0]. eapply mem_grows_trans; [exact Hg0 | exact Hg].
  Qed.

  Lemma minv_stk_ : forall m z (k : nat), MINV sp M0 m -> usp - 240 <= z -> z + Z.of_nat k <= usp ->
    store_ok USEGS m (Z_to_bv 64 z) k = true.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m z k HM Hlo Hhi. pose proof (minv_grows_ m HM) as Hg. ranges.
    eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub USEGS mem (Z_to_bv 64 (usp - 240)) _ 240 k);
      [ u_norm; lia | exact Ustk0 | u_norm; lia | u_norm; change (Z.of_nat 240) with 240; lia ].
  Qed.

  Lemma minv_rd_ : forall m, MINV sp M0 m -> forall i, 0 <= i < n ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 (udata + i)) 1 = Some [b].
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m HM. pose proof (minv_grows_ m HM) as Hg. ranges.
    apply (readable_grows USEGS mem m udata n); [exact Hg | exact Urd0].
  Qed.

  Lemma minv_rd_off_ : forall m off k, MINV sp M0 m -> 0 <= off -> off + k <= n -> forall i, 0 <= i < k ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 (udata + off + i)) 1 = Some [b].
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m off k HM Hoff Hk i Hi. rewrite <- Z.add_assoc. apply (minv_rd_ m HM). lia.
  Qed.

  Lemma minv_bytes_ : forall m off k, MINV sp M0 m -> 0 <= off -> 0 <= k -> off + k <= n ->
    bytes_at USEGS m (udata + off) (Z.to_nat k) = bytes_at USEGS mem (udata + off) (Z.to_nat k).
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m off k [[Ho _] _] Hoff Hk Hn. ranges. destruct UM0f0 as [Ho0 _].
    apply bytes_at_ext. intros i Hi.
    assert (E1 : m (Z_to_bv 64 (udata + off + i)) = M0 (Z_to_bv 64 (udata + off + i))).
    { apply Ho. cbn [outside R128]. split; [|exact I]. unfold in_rng. rewrite !u64_lit by lia. lia. }
    rewrite E1. apply Ho0. cbn [outside FRR]. split; [|exact I]. unfold in_rng, FR. rewrite !u64_lit by lia. lia.
  Qed.

  Lemma frame_off_ro_ : RO_HI <= usp - 240 \/ usp <= RO_LO.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    ranges.
    destruct (store_ok_off_ro mem (usp - 240) 240%nat Ustk0 ltac:(lia)
                ltac:(change (Z.of_nat 240%nat) with 240; lia) ltac:(change (Z.of_nat 240%nat) with 240; lia) Uimg0);
      change (Z.of_nat 240%nat) with 240 in *; lia.
  Qed.

  Lemma minv_frame_ : forall m m' z k, MINV sp M0 m ->
    frame_mod m m' [(Z_to_bv 64 z, k)] -> usp - 240 <= z -> z + k <= usp - 112 -> 0 <= k -> MINV sp M0 m'.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m m' z k [Hf Hi] Hf' Hlo Hhi Hk. pose proof frame_off_ro_ as Hro. ranges.
    assert (W : forall a, outside a (R128 sp) -> outside a [(Z_to_bv 64 z, k)]).
    { intros a [Ha _]. cbn [outside]. split; [|exact I]. unfold R128, in_rng in *.
      rewrite !u64_lit in Ha |- * by lia. lia. }
    split.
    - eapply frame_mod_trans_same; [exact Hf|]. eapply frame_mod_weaken; [exact W | exact Hf'].
    - intros i Hri. destruct Hf' as [Ho' _]. rewrite Ho'; [apply Hi; exact Hri|].
      cbn [outside]. split; [|exact I]. unfold in_rng, RO_LO, RO_HI in *. rewrite !u64_lit by lia. lia.
  Qed.

  Lemma minv_slot_ : forall m z, MINV sp M0 m -> usp - 112 <= z -> z + 8 <= usp ->
    rdn USEGS m (Z_to_bv 64 z) 8 = rdn USEGS M0 (Z_to_bv 64 z) 8.
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m z [[Ho _] _] Hlo Hhi. ranges.
    apply rdn_ext; [rewrite u64_lit by lia; change (Z.of_nat 8) with 8; lia|].
    intros x Hx. rewrite u64_lit in Hx by lia. change (Z.of_nat 8) with 8 in Hx.
    apply Ho. cbn [outside R128]. split; [|exact I]. unfold in_rng. rewrite u64_lit by lia. lia.
  Qed.

  Lemma minv_ld0_ : forall m, MINV sp M0 m -> rdn USEGS m (Z_to_bv 64 (usp - 112)) 8 = Some (W8 (Z_to_bv 64 1)).
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m HM. rewrite (minv_slot_ m (usp - 112) HM) by lia. exact (UM0s _ _ _ _ _ HU).
  Qed.

  Lemma minv_total_ : forall m, MINV sp M0 m -> frame_mod mem m (FRR sp).
  Proof using mem sp data n M0 HU. ltac2:(PinC.pin_clear [@mem; @sp; @data; @n; @M0; @HU; @Hstk; @Hsp]).
    intros m [Hf _]. ranges.
    eapply frame_mod_trans_same; [exact UM0f0|]. eapply frame_mod_weaken; [| exact Hf].
    intros a [Ha _]. cbn [outside R128]. split; [|exact I]. unfold FRR, FR, R128, in_rng in *.
    rewrite !u64_lit in Ha |- * by lia. lia.
  Qed.
End INV.


Section MAIN.
  Variables (mem : word -> option byte) (sp ret : word) (rom : word -> option byte).
  Hypothesis Hret : ret_ok ret.
  Hypothesis Hsp : FR <= bv_unsigned sp.
  Hypothesis Hstk : store_ok USEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true.

  #[local] Abbreviation usp := (bv_unsigned sp).

  Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).
  Ltac okslot := eapply (stk_ok8 mem); [exact Hstk | exact Hsp | grows | unfold FR; lia | lia].

  Ltac post :=
    repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].

  Lemma prologue_run : forall regs (vdata : word) (n : Z),
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = vdata -> getr regs 11 = Z_to_bv 64 n ->
    exists r, msteps USEGS (mkst regs (0x14210 : word) mem rom) (mkst r (0x14ce4 : word) (m13 mem usp regs) rom)
      /\ getr r 1 = (0x14260%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = vdata
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
      /\ lkeeps hk regs r.
  Proof using fx mem sp rom Hsp Hstk. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @Hsp; @Hstk; @n; @data; @HU]).
    intros regs vdata n R2 R10 R11. pose proof (u64_range sp). unfold FR in Hsp.
    eexists. split.
    - stepz F_141b0 D_141b0.
      stepsd F_141b4 D_141b4 (Z_to_bv 64 (usp - 8)) (getr regs 1) ltac:(okslot).
      stepsd F_141b8 D_141b8 (Z_to_bv 64 (usp - 16)) (getr regs 8) ltac:(okslot).
      stepsd F_141bc D_141bc (Z_to_bv 64 (usp - 24)) (getr regs 9) ltac:(okslot).
      stepsd F_141c0 D_141c0 (Z_to_bv 64 (usp - 32)) (getr regs 18) ltac:(okslot).
      stepsd F_141c4 D_141c4 (Z_to_bv 64 (usp - 40)) (getr regs 19) ltac:(okslot).
      stepsd F_141c8 D_141c8 (Z_to_bv 64 (usp - 48)) (getr regs 20) ltac:(okslot).
      stepsd F_141cc D_141cc (Z_to_bv 64 (usp - 56)) (getr regs 21) ltac:(okslot).
      stepsd F_141d0 D_141d0 (Z_to_bv 64 (usp - 64)) (getr regs 22) ltac:(okslot).
      stepsd F_141d4 D_141d4 (Z_to_bv 64 (usp - 72)) (getr regs 23) ltac:(okslot).
      stepsd F_141d8 D_141d8 (Z_to_bv 64 (usp - 80)) (getr regs 24) ltac:(okslot).
      stepsd F_141dc D_141dc (Z_to_bv 64 (usp - 88)) (getr regs 25) ltac:(okslot).
      stepsd F_141e0 D_141e0 (Z_to_bv 64 (usp - 96)) (getr regs 26) ltac:(okslot).
      stepsd F_141e4 D_141e4 (Z_to_bv 64 (usp - 104)) (getr regs 27) ltac:(okslot).
      stepz F_141e8 D_141e8. stepz F_141ec D_141ec.
      stepz F_141f0 D_141f0. stepz F_141f4 D_141f4. stepz F_141f8 D_141f8.
      stepz F_141fc D_141fc.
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
    rdn USEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 vra) ->
    rdn USEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 v8) ->
    rdn USEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 v9) ->
    rdn USEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 v18) ->
    rdn USEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 v19) ->
    rdn USEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 v20) ->
    rdn USEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 v21) ->
    rdn USEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 v22) ->
    rdn USEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 v23) ->
    rdn USEGS M (Z_to_bv 64 (usp - 80)) 8 = Some (W8 v24) ->
    rdn USEGS M (Z_to_bv 64 (usp - 88)) 8 = Some (W8 v25) ->
    rdn USEGS M (Z_to_bv 64 (usp - 96)) 8 = Some (W8 v26) ->
    rdn USEGS M (Z_to_bv 64 (usp - 104)) 8 = Some (W8 v27) ->
    exists r, msteps USEGS (mkst regs (0x144c4 : word) M rom) (mkst r ret M rom)
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 1 = vra /\ getr r 2 = Z_to_bv 64 usp
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24 /\ getr r 25 = v25
      /\ getr r 26 = v26 /\ getr r 27 = v27
      /\ lkeeps hk regs r.
  Proof using fx sp ret rom Hret. ltac2:(PinC.pin_clear [@fx; @sp; @ret; @rom; @Hret; @Hsp; @data; @HU; @mem; @Hstk]).
    intros regs M vra v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 R2 Hra
           E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
    pose proof (u64_range sp). unfold FR in Hsp.
    eexists. split.
    - stepz F_14464 D_14464.
      ld_slot F_14468 D_14468 (Z_to_bv 64 (usp - 8)) vra E1.
      ld_slot F_1446c D_1446c (Z_to_bv 64 (usp - 16)) v8 E8.
      ld_slot F_14470 D_14470 (Z_to_bv 64 (usp - 24)) v9 E9.
      ld_slot F_14474 D_14474 (Z_to_bv 64 (usp - 32)) v18 E18.
      ld_slot F_14478 D_14478 (Z_to_bv 64 (usp - 40)) v19 E19.
      ld_slot F_1447c D_1447c (Z_to_bv 64 (usp - 48)) v20 E20.
      ld_slot F_14480 D_14480 (Z_to_bv 64 (usp - 56)) v21 E21.
      ld_slot F_14484 D_14484 (Z_to_bv 64 (usp - 64)) v22 E22.
      ld_slot F_14488 D_14488 (Z_to_bv 64 (usp - 72)) v23 E23.
      ld_slot F_1448c D_1448c (Z_to_bv 64 (usp - 80)) v24 E24.
      ld_slot F_14490 D_14490 (Z_to_bv 64 (usp - 88)) v25 E25.
      ld_slot F_14494 D_14494 (Z_to_bv 64 (usp - 96)) v26 E26.
      ld_slot F_14498 D_14498 (Z_to_bv 64 (usp - 104)) v27 E27.
      stepz F_1449c D_1449c.
      stepret F_144a0 D_144a0 ret ltac:(rwR; exact Hra).
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Lemma segB : forall regs m (v : word),
    getr regs 10 = v ->
    exists r, msteps USEGS (mkst regs (0x14260 : word) m rom) (mkst r (0x1545c : word) m rom)
      /\ getr r 1 = (0x14274%bv : word) /\ getr r 19 = v
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
      /\ getr r 2 = getr regs 2 /\ getr r 8 = getr regs 8 /\ getr r 9 = getr regs 9
      /\ lkeeps hk regs r.
  Proof using fx rom. ltac2:(PinC.pin_clear [@fx; @rom; @data; @sp; @HU; @mem; @Hstk; @Hsp]).
    intros regs m v R10. eexists. split.
    - stepz F_14200 D_14200. stepz F_14204 D_14204. stepz F_14208 D_14208. stepz F_1420c D_1420c.
      stepz F_14210 D_14210. apply mst_refl.
    - unfold hk. post.
  Qed.


  Lemma segC_out : forall regs m (udata n : Z),
    getr regs 9 = Z_to_bv 64 udata -> getr regs 8 = Z_to_bv 64 n ->
    1 <= udata < two64 -> 0 <= n < two64 -> (n = 0 \/ 1048576 < n) ->
    exists r, msteps USEGS (mkst regs (0x14274 : word) m rom) (mkst r (0x144c4 : word) m rom)
      /\ getr r 2 = getr regs 2
      /\ lkeeps hk regs r.
  Proof using fx rom. ltac2:(PinC.pin_clear [@fx; @rom; @n; @data; @sp; @HU; @mem; @Hstk; @Hsp]).
    intros regs m udata n R9 R8 Hd Hn Hout.
    eexists. split.
    - stepb_ft F_14214 D_14214 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
      stepz F_14218 D_14218. stepz F_1421c D_1421c. stepz F_14220 D_14220.
      stepb_tk F_14224 D_14224
        ltac:(rwR; rewrite zc_ltu_mod; apply Z.ltb_lt;
              destruct Hout as [-> | Hbig];
              [ reflexivity
              | replace (n + 18446744073708503039) with ((n - 1048577) + 1 * two64) by lia;
                rewrite Z_mod_plus_full, !Z.mod_small by lia; lia ]).
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Ltac lbu_at F D Hb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D | gres; imm_norm; rwR; rewrite ?zv_addi, ?v_addi_0; rdn_at_hyp Hb ]
    | step_simpl; vnorm ].

  Lemma segC_in : forall regs m (udata n : Z) (va0 : word) (bb : byte) (b0v Bv : Z),
    getr regs 9 = Z_to_bv 64 udata -> getr regs 8 = Z_to_bv 64 n -> getr regs 2 = Z_to_bv 64 (usp - 112) ->
    getr regs 10 = va0 -> getr regs 19 = Z_to_bv 64 0 ->
    1 <= udata -> udata + 1 <= usp - 112 -> 1 <= n <= 1048576 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112)) 8 = true ->
    rdn USEGS m (Z_to_bv 64 udata) 1 = Some [bb] -> bv_unsigned bb = b0v -> Bv = (if b0v =? 0 then 1 else b0v) ->
    exists r, msteps USEGS (mkst regs (0x14274 : word) m rom)
                           (mkst r (0x14cf0 : word) (wbytes m (Z_to_bv 64 (usp - 112)) (W8 va0)) rom)
      /\ getr r 1 = (0x142b0%bv : word) /\ getr r 10 = Z_to_bv 64 Bv
      /\ getr r 18 = Z_to_bv 64 0 /\ getr r 19 = Z_to_bv 64 0 /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 26 = Z_to_bv 64 4294967295
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ lkeeps hk regs r.
  Proof using fx sp rom Hsp. ltac2:(PinC.pin_clear [@fx; @sp; @rom; @Hsp; @n; @data; @HU; @mem; @Hstk]).
    intros regs m udata n va0 bb b0v Bv R9 R8 R2 R10 R19 Hd Hdu Hn Hst Hb Hbv HB.
    pose proof (u64_range sp). unfold FR in Hsp. pose proof (u8_rangeZ bb) as Hbb.
    assert (Hb' : rdn USEGS (wbytes m (Z_to_bv 64 (usp - 112)) (W8 va0)) (Z_to_bv 64 udata) 1 = Some [bb]).
    { rewrite rdn_wbytes_out_Z; [exact Hb|]. rewrite lenW8. change (Z.of_nat 8) with 8. change (Z.of_nat 1) with 1. lia. }
    eexists. split.
    - stepb_ft F_14214 D_14214 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
      stepz F_14218 D_14218. stepz F_1421c D_1421c. stepz F_14220 D_14220.
      stepb_ft F_14224 D_14224 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
      stepsd F_14228 D_14228 (Z_to_bv 64 (usp - 112)) va0 ltac:(exact Hst).
      stepz F_1422c D_1422c.
      lbu_at F_14230 D_14230 Hb'.
      stepi F_14234 D_14234; znorm. zval 0 ltac:(rewrite zv_srli by lia; reflexivity).
      stepz F_14238 D_14238.
      stepi F_1423c D_1423c; znorm. zval 4294967295 ltac:(rewrite zv_srli_mod; reflexivity).
      stepi F_14240 D_14240; znorm. zval (if bv_unsigned bb <? 1 then 1 else 0) ltac:(apply zv_sltiu; lia).
      stepz F_14244 D_14244.
      zval Bv ltac:(f_equal; rewrite HB, <- Hbv;
                    destruct (Z.ltb_spec (bv_unsigned bb) 1), (Z.eqb_spec (bv_unsigned bb) 0); lia).
      stepz F_14248 D_14248. stepz F_1424c D_1424c.
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  Lemma segD : forall regs m (OP n : Z),
    getr regs 10 = Z_to_bv 64 OP -> getr regs 8 = Z_to_bv 64 n -> getr regs 19 = Z_to_bv 64 0 ->
    0 <= OP < two32 -> 1 <= n <= 1048576 ->
    exists r, msteps USEGS (mkst regs (0x142b0 : word) m rom) (mkst r (0x142cc : word) m rom)
      /\ getr r 27 = Z_to_bv 64 0 /\ getr r 22 = Z_to_bv 64 0 /\ getr r 19 = Z_to_bv 64 n
      /\ getr r 24 = Z_to_bv 64 OP /\ getr r 21 = Z_to_bv 64 66717
      /\ getr r 2 = getr regs 2 /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = getr regs 9
      /\ getr r 18 = getr regs 18 /\ getr r 20 = getr regs 20 /\ getr r 26 = getr regs 26
      /\ lkeeps hk regs r.
  Proof using fx rom. ltac2:(PinC.pin_clear [@fx; @rom; @n; @data; @sp; @HU; @mem; @Hstk; @Hsp]).
    intros regs m OP n R10 R8 R19 HOP Hn.
    eexists. split.
    - stepz F_14250 D_14250.
      stepi F_14254 D_14254; znorm. zval 0 ltac:(rewrite zv_srli by lia; reflexivity).
      stepz F_14258 D_14258.
      stepz F_1425c D_1425c. rewrite (mod_small_32 n), (sx32_small n) by lia.
      stepi F_14260 D_14260; znorm. fix_auipc.
      stepz F_14264 D_14264. rewrite (mod_small_32 OP) by lia.
      stepz F_14268 D_14268.
      apply mst_refl.
    - unfold hk. post.
  Qed.
End MAIN.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzzA.

Module S0UFuzz_cop.
(* crc32_combine_op at the UBSan image of zlib 1.4 (0x14db0 .. 0x14e24, the plain code at +0x10c). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0UFuzzBase S0UFuzzIface.
Import asan_agrees_alloc_forced_only.FuzzMem.
Import S0UFuzz_code14.
Import LiaFast.
Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section COP.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | solve_cs ].

  (* the shift block: m >>= 1; b := bstep b *)
  Lemma cop_shift : forall regs (b mreg : Z),
    getr regs 14 = Z_to_bv 64 mreg -> getr regs 15 = Z_to_bv 64 b -> getr regs 16 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps USEGS (mkst regs (0x14de0 : word) m rom) (mkst r (0x14df8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 15 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 16 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R14 R15 R16 Hm Hb.
    eexists. split.
    - stepz NF_14d80 ND_14d80. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14d84 ND_14d84.
      stepz NF_14d88 ND_14d88.
      stepz NF_14d8c ND_14d8c. rewrite (zv_srli b 1 Hb).
      stepz NF_14d90 ND_14d90.
      stepz NF_14d94 ND_14d94.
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
    exists r, msteps USEGS (mkst regs (0x14df8 : word) m rom) (mkst r retw m rom)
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
      + stepz NF_14d98 ND_14d98.
        stepb_ft NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite zc_eq by lia; rewrite E1; reflexivity).
        stepz NF_14da0 ND_14da0.
        stepz NF_14da4 ND_14da4.
        stepz NF_14da8 ND_14da8.
        stepb_ft NF_14dac ND_14dac ltac:(rewrite ?getr_zero; rewrite zc_eq by lia; rewrite E2; reflexivity).
        stepz NF_14db0 ND_14db0.
        stepz NF_14db4 ND_14db4.
        stepret NF_14db8 ND_14db8 retw ltac:(rwR; reflexivity).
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
          -- stepz NF_14d98 ND_14d98.
             stepb_ft NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14da0 ND_14da0.
             stepz NF_14da4 ND_14da4.
             stepz NF_14da8 ND_14da8.
             stepb_ft NF_14dac ND_14dac ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14db0 ND_14db0.
             stepz NF_14db4 ND_14db4.
             stepret NF_14db8 ND_14db8 retw ltac:(rwR; reflexivity).
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j a b p Ht Hz). rewrite land_M32. reflexivity.
          -- solve_cs.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans USEGS _ (fun r => mkst r (0x14de0 : word) m rom)
                   (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                             /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 b
                             /\ getr r 13 = Z_to_bv 64 (Z.lxor p b) /\ getr r 11 = Z_to_bv 64 c2
                             /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14d98 ND_14d98.
              stepb_ft NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14da0 ND_14da0.
              stepz NF_14da4 ND_14da4.
              stepz NF_14da8 ND_14da8.
              stepb_tk NF_14dac ND_14dac ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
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
        eapply (runs_trans USEGS _ (fun r => mkst r (0x14de0 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                           /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 b
                           /\ getr r 13 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 c2
                           /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14d98 ND_14d98.
            stepb_tk NF_14d9c ND_14d9c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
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
    exists r, msteps USEGS (mkst regs (0x14db0 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
    intros regs crc1 crc2 op R1 R10 R11 R12 Hc1 Hc2 Hop Hopnz.
    assert (Hop0 : op <> 0) by (intro E; subst op; apply Hopnz; reflexivity).
    eapply (runs_trans USEGS _ (fun r => mkst r (0x14df8 : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 12 = Z_to_bv 64 op /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 16 = Z_to_bv 64 POLY /\ getr r 15 = Z_to_bv 64 (crc1 mod two32)
                       /\ getr r 13 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 crc2
                       /\ getr r 10 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
    { eexists. split.
      - stepb_ft NF_14d50 ND_14d50 ltac:(rewrite R12; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hop0).
        stepz NF_14d54 ND_14d54. stepz NF_14d58 ND_14d58. stepz NF_14d5c ND_14d5c. stepz NF_14d60 ND_14d60.
        stepz NF_14d64 ND_14d64. stepz NF_14d68 ND_14d68. stepz NF_14d6c ND_14d6c. stepz NF_14d70 ND_14d70.
        stepz NF_14d74 ND_14d74. stepz NF_14d78 ND_14d78. stepz NF_14d7c ND_14d7c.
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

Theorem u0_crc32_combine_op : U0_crc32_combine_op_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret]).
  intros regs m rom retw crc1 crc2 op R1 Hret R10 R11 R12 Hc1 Hc2 Hop Hnz.
  exact (cop_run m rom retw Hret regs crc1 crc2 op R1 R10 R11 R12 Hc1 Hc2 Hop Hnz).
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_cop.

Module S0UFuzzB.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface S0UFuzzStmt UbsanCrcWalks.S0UFuzz_crc S0UFuzz_cop S0UFuzzA.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition CRH (sp data : word) (n Bv OPv : Z) (r : bvmap 5 word) (off C : Z) : Prop :=
  getr r 2 = Z_to_bv 64 (bv_unsigned sp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 (bv_unsigned data) /\
  getr r 18 = Z_to_bv 64 C /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\
  getr r 22 = Z_to_bv 64 0 /\ getr r 24 = Z_to_bv 64 OPv /\ getr r 26 = Z_to_bv 64 4294967295 /\
  getr r 27 = Z_to_bv 64 off.

Section LOOPB.
  Variables (mem : word -> option byte) (sp data : word) (n : Z) (M0 rom : word -> option byte).
  Hypothesis HU : u0H mem sp data n M0.
  Variables (Bv OPv : Z).
  Hypothesis HBv : Bv = hB mem data.
  Hypothesis HOPv : OPv = crc32_combine_gen Bv.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation udata := (bv_unsigned data).
  #[local] Abbreviation D k := (HD mem data k).
  #[local] Abbreviation CH off k := (CHK mem data off k).

  Lemma Bv_range : 1 <= Bv <= 256.
  Proof using mem data Bv HBv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @HBv; @sp; @HU]). rewrite HBv. apply hB_range.
    Qed.
  Lemma OPv_range : 0 <= OPv < two32.
  Proof using Bv OPv HOPv. ltac2:(PinC.pin_clear [@Bv; @OPv; @HOPv; @data; @sp; @HU]). rewrite HOPv. apply
    crc32_combine_gen_range. Qed.
  Lemma OPv_nz : OPv mod two32 <> 0.
  Proof using mem data Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @OPv; @HBv; @HOPv; @sp; @HU]). rewrite
    HOPv. pose proof Bv_range. apply crc32_combine_gen_nz. lia. Qed.

  Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp);
                 pose proof (Un _ _ _ _ _ HU); pose proof (Unw _ _ _ _ _ HU); pose proof (Udata _ _ _ _ _ HU);
                 pose proof (Usp _ _ _ _ _ HU); pose proof (Uapart _ _ _ _ _ HU); pose proof Bv_range.

  Ltac post :=
    repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].
  Ltac retok := apply ret_ok_even; reflexivity.

  Ltac xfer K H H2 :=
    lazymatch type of K with keeps_cs ?ra ?rb =>
      lazymatch type of H with getr _ ?i = ?v =>
        assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
      end
    end.

  Lemma crc_exit : forall regs m off C,
    CRH sp data n Bv OPv regs off C -> 0 <= off <= n -> n < off + Bv -> 0 <= C < two32 ->
    exists r, msteps USEGS (mkst regs (0x142cc : word) m rom) (mkst r (0x14350 : word) m rom)
      /\ getr r 11 = Z_to_bv 64 off /\ getr r 18 = Z_to_bv 64 C
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295
      /\ lkeeps hk regs r.
  Proof using fx mem sp data n M0 rom HU Bv OPv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU;
    @Bv; @OPv; @HBv]).
    intros regs m off C (R2 & R8 & R9 & R18 & R19 & R20 & R22 & R24 & R26 & R27) Hoff Hexit HC.
    ranges.
    eexists. split.
    - stepz F_1426c D_1426c. stepz F_14270 D_14270.
      rewrite (mod_small_32 (off + Bv)), (sx32_small (off + Bv)) by lia.
      stepz F_14274 D_14274. rewrite (mod_small_32 off) by lia.
      stepb_tk F_14278 D_14278 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
      apply mst_refl.
    - unfold hk. post.
  Qed.

  Lemma crc_iter : forall regs m off C,
    CRH sp data n Bv OPv regs off C -> MINV sp M0 m -> 0 <= off -> off + Bv <= n -> C = crc32_spec 0 (D off) ->
    exists r m', msteps USEGS (mkst regs (0x142cc : word) m rom) (mkst r (0x142cc : word) m' rom)
      /\ CRH sp data n Bv OPv r (off + Bv) (crc32_spec 0 (D (off + Bv))) /\ MINV sp M0 m' /\ lkeeps hk regs r.
  Proof using fx mem sp data n M0 rom HU Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom;
    @HU; @Bv; @OPv; @HBv; @HOPv]).
    intros regs m off C (R2 & R8 & R9 & R18 & R19 & R20 & R22 & R24 & R26 & R27) HM Hoff Hin HC.
    ranges. pose proof OPv_range as HOP'. pose proof OPv_nz as HOPnz.
    assert (HCr : 0 <= C < two32) by (rewrite HC; apply crc32_spec_range, HD_bytes).
    assert (S1 : exists r, msteps USEGS (mkst regs (0x142cc : word) m rom) (mkst r (0x14568 : word) m rom)
      /\ getr r 1 = (0x142f4%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 C
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 22 = Z_to_bv 64 0
      /\ getr r 24 = Z_to_bv 64 OPv /\ getr r 26 = Z_to_bv 64 4294967295
      /\ getr r 27 = Z_to_bv 64 (off + Bv) /\ getr r 25 = Z_to_bv 64 (udata + off)
      /\ lkeeps hk regs r).
    { eexists. split.
      - stepz F_1426c D_1426c. stepz F_14270 D_14270.
        rewrite (mod_small_32 (off + Bv)), (sx32_small (off + Bv)) by lia.
        stepz F_14274 D_14274. rewrite (mod_small_32 off) by lia.
        stepb_ft F_14278 D_14278 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
        stepz F_1427c D_1427c.
        stepb_ft F_14280 D_14280 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
        stepz F_14284 D_14284. stepz F_14288 D_14288. stepz F_1428c D_1428c. stepz F_14290 D_14290.
        apply mst_refl.
      - unfold hk. post. }
    destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A20 & A22 & A24 & A26 & A27 & A25 & K1).
    destruct (u0_crc32_z r1 m rom (0x142f4%bv : word) (usp - 112) 0 (udata + off) Bv
                A1 ltac:(retok) A2 A10 A11 A12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m); [exact HM | lia | change (Z.of_nat 112) with 112; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM)
                ltac:(apply (minv_rd_off_ mem sp data n M0 HU m off Bv HM); lia))
      as (r2 & m2 & M2 & V2 & K2 & F2).
    rewrite (minv_bytes_ mem sp data n M0 HU m off Bv HM) in V2 by lia.
    change (bytes_at USEGS mem (udata + off) (Z.to_nat Bv)) with (CH off Bv) in V2.
    set (crc3 := crc32_z_model (udata + off) 0 (CH off Bv)) in V2.
    assert (Hc3 : 0 <= crc3 < two32) by (subst crc3; apply crc32_z_model_range, CHK_bytes).
    assert (HM2 : MINV sp M0 m2)
      by (eapply (minv_frame_ mem sp data n M0 HU m m2); [exact HM | exact F2 | lia | lia | lia]).
    xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A18 B18. xfer K2 A19 B19. xfer K2 A20 B20.
    xfer K2 A22 B22. xfer K2 A24 B24. xfer K2 A25 B25. xfer K2 A26 B26. xfer K2 A27 B27.
    assert (S3 : exists r, msteps USEGS (mkst r2 (0x142f4%bv : word) m2 rom) (mkst r (0x14db0 : word) m2 rom)
      /\ getr r 1 = (0x14304%bv : word) /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 crc3
      /\ getr r 12 = Z_to_bv 64 OPv
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 18 = Z_to_bv 64 C /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 22 = Z_to_bv 64 0 /\ getr r 24 = Z_to_bv 64 OPv /\ getr r 26 = Z_to_bv 64 4294967295
      /\ getr r 27 = Z_to_bv 64 (off + Bv) /\ getr r 25 = Z_to_bv 64 (udata + off)
      /\ lkeeps hk r2 r).
    { eexists. split.
      - stepz F_14294 D_14294. rewrite <- (mod32_land crc3), (mod_small_32 crc3) by lia.
        stepz F_14298 D_14298. stepz F_1429c D_1429c. stepz F_142a0 D_142a0.
        apply mst_refl.
      - unfold hk. post. }
    destruct S3 as (r3 & M3 & B1 & B10 & B11 & B12 & B2' & B8' & B9' & B18' & B19' & B20' & B22' & B24' & B26' & B27' & B25' & K3).
    destruct (cop_run m2 rom (0x14304%bv : word) ltac:(retok) r3 C crc3 OPv
                B1 B10 B11 B12 HCr ltac:(lia) ltac:(lia) HOPnz) as (r4 & M4 & V4 & K4).
    set (crc4 := crc32_combine_op C crc3 OPv) in V4.
    assert (Hc4 : 0 <= crc4 < two32) by (subst crc4; apply crc32_combine_op_range; lia).
    xfer K4 B2' C2. xfer K4 B8' C8. xfer K4 B9' C9. xfer K4 B18' C18. xfer K4 B19' C19. xfer K4 B20' C20.
    xfer K4 B22' C22. xfer K4 B24' C24. xfer K4 B25' C25. xfer K4 B26' C26. xfer K4 B27' C27.
    assert (S5 : exists r, msteps USEGS (mkst r4 (0x14304%bv : word) m2 rom) (mkst r (0x14568 : word) m2 rom)
      /\ getr r 1 = (0x14320%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 C
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 22 = Z_to_bv 64 0
      /\ getr r 24 = Z_to_bv 64 OPv /\ getr r 26 = Z_to_bv 64 4294967295
      /\ getr r 27 = Z_to_bv 64 (off + Bv) /\ getr r 23 = Z_to_bv 64 crc4 /\ getr r 25 = Z_to_bv 64 (udata + off)
      /\ lkeeps hk r4 r).
    { eexists. split.
      - stepb_ft F_142a4 D_142a4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
        stepz F_142a8 D_142a8. stepz F_142ac D_142ac. rewrite (mod_small_32 crc4) by lia.
        stepz F_142b0 D_142b0. stepz F_142b4 D_142b4. stepz F_142b8 D_142b8. stepz F_142bc D_142bc.
        apply mst_refl.
      - unfold hk. post. }
    destruct S5 as (r5 & M5 & C1 & C2' & C10 & C11 & C12 & C8' & C9' & C18' & C19' & C20' & C22' & C24' & C26' & C27' & C23 & C25' & K5).
    destruct (u0_crc32_z r5 m2 rom (0x14320%bv : word) (usp - 112) C (udata + off) Bv
                C1 ltac:(retok) C2' C10 C11 C12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m2); [exact HM2 | lia | change (Z.of_nat 112) with 112; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM2)
                ltac:(apply (minv_rd_off_ mem sp data n M0 HU m2 off Bv HM2); lia))
      as (r6 & m6 & M6 & V6 & K6 & F6).
    rewrite (minv_bytes_ mem sp data n M0 HU m2 off Bv HM2) in V6 by lia.
    change (bytes_at USEGS mem (udata + off) (Z.to_nat Bv)) with (CH off Bv) in V6.
    assert (HM6 : MINV sp M0 m6)
      by (eapply (minv_frame_ mem sp data n M0 HU m2 m6); [exact HM2 | exact F6 | lia | lia | lia]).
    assert (E1 : crc32_z_model (udata + off) C (CH off Bv) = crc4).
    { subst crc4 crc3. rewrite HOPv.
      replace (crc32_combine_gen Bv) with (crc32_combine_gen (Zlen (CH off Bv))) by (rewrite CHK_len by lia; reflexivity).
      apply harness_assert1; [apply CHK_bytes | exact HCr | rewrite CHK_len by lia; lia]. }
    rewrite E1 in V6.
    xfer K6 C2' E2. xfer K6 C8' E8. xfer K6 C9' E9. xfer K6 C19' E19. xfer K6 C20' E20.
    xfer K6 C22' E22. xfer K6 C23 E23. xfer K6 C24' E24. xfer K6 C26' E26. xfer K6 C27' E27.
    assert (S7 : exists r, msteps USEGS (mkst r6 (0x14320%bv : word) m6 rom) (mkst r (0x142cc : word) m6 rom)
      /\ CRH sp data n Bv OPv r (off + Bv) crc4 /\ lkeeps hk r6 r).
    { eexists. split.
      - stepz F_142c0 D_142c0. stepz F_142c4 D_142c4. rewrite (mod_small_32 crc4) by lia.
        stepz F_142c8 D_142c8.
        stepb_tk F_142cc D_142cc ltac:(rwR; apply c_eq_refl).
        apply mst_refl.
      - unfold CRH, hk. post. }
    destruct S7 as (r7 & M7 & H7 & K7).
    exists r7, m6. split; [|split; [|split]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3|]. eapply msteps_trans; [exact M4|].
      eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|]. exact M7.
    - replace (crc32_spec 0 (D (off + Bv))) with crc4; [exact H7|].
      subst crc4. rewrite <- E1. rewrite HC. unfold CHK, HD. rewrite (bytes_at_appZ USEGS mem udata off Bv) by lia.
      apply harness_crc_stream; [apply bytes_at_range | apply bytes_at_range].
    - exact HM6.
    - intros x Hx. rewrite (K7 x Hx). rewrite (K6 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])).
      rewrite (K5 x Hx). rewrite (K4 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])).
      rewrite (K3 x Hx). rewrite (K2 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
  Qed.

  Lemma crc_loop : forall (k : nat) regs m off,
    CRH sp data n Bv OPv regs off (crc32_spec 0 (D off)) -> MINV sp M0 m -> 0 <= off ->
    off + Z.of_nat k * Bv <= n < off + (Z.of_nat k + 1) * Bv ->
    exists r m', msteps USEGS (mkst regs (0x142cc : word) m rom) (mkst r (0x14350 : word) m' rom)
      /\ MINV sp M0 m' /\ lkeeps hk regs r
      /\ getr r 11 = Z_to_bv 64 (off + Z.of_nat k * Bv)
      /\ getr r 18 = Z_to_bv 64 (crc32_spec 0 (D (off + Z.of_nat k * Bv)))
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295.
  Proof using fx mem sp data n M0 rom HU Bv OPv HBv HOPv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom;
    @HU; @Bv; @OPv; @HBv; @HOPv]).
    induction k as [|k IH]; intros regs m off HR HM Hoff Hk.
    - change (Z.of_nat 0) with 0 in *. pose proof Bv_range.
      assert (HCr : 0 <= crc32_spec 0 (D off) < two32) by (apply crc32_spec_range, HD_bytes).
      destruct (crc_exit regs m off _ HR ltac:(lia) ltac:(lia) HCr)
        as (r & M & V11 & V18 & V2 & V8 & V9 & V19 & V20 & V22 & V26 & K).
      exists r, m. rewrite Z.mul_0_l, Z.add_0_r.
      split; [exact M|]. split; [exact HM|]. split; [exact K|]. repeat split; assumption.
    - pose proof Bv_range.
      assert (Hk' : off + Bv + Z.of_nat k * Bv <= n < off + Bv + (Z.of_nat k + 1) * Bv) by (rewrite Nat2Z.inj_succ in Hk; lia).
      destruct (crc_iter regs m off _ HR HM Hoff ltac:(lia) eq_refl) as (r1 & m1 & M1 & HR1 & HM1 & K1).
      destruct (IH r1 m1 (off + Bv) HR1 HM1 ltac:(lia) Hk')
        as (r & m' & M & HM' & K & V11 & V18 & V2 & V8 & V9 & V19 & V20 & V22 & V26).
      exists r, m'. replace (off + Z.of_nat (S k) * Bv) with (off + Bv + Z.of_nat k * Bv) by lia.
      split; [eapply msteps_trans; [exact M1 | exact M]|].
      split; [exact HM'|]. split; [eapply lkeeps_trans; [exact K1 | exact K]|].
      repeat split; assumption.
  Qed.
End LOOPB.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzzB.

Module S0UFuzz_comb.
(* crc32_combine at the UBSan image of zlib 1.4 (0x14e24 .. 0x14f2c; crc32_combine64 with crc32_combine_gen64, x2nmodp,
   multmodp and crc32_combine_op all inlined). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0UFuzzBase S0UFuzzIface.
Import asan_agrees_alloc_forced_only.FuzzMem.
Import S0UFuzz_code14.
Import LiaFast.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition X2NTc : Z := 72020.   (* x2n_table, 0x11954 *)
Definition NX2NT : Z := -72021.  (* ~x2n_table, the UBSan pointer-overflow bound *)

(* a branch condition on literals and in-range values *)
Ltac zcond :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  repeat match goal with
    | |- context [?a mod two64] =>
        lazymatch a with
        | Zneg _ => let v := eval vm_compute in (a mod two64) in change (a mod two64) with v
        | _ => rewrite (mod_small_64 a) by lia
        end
    end;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.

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
  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (* the x2nmodp multmodp shift block: t3 >>= 1; t4 := bstep t4 *)
  Lemma comb_shift : forall regs (b mreg : Z),
    getr regs 29 = Z_to_bv 64 mreg -> getr regs 30 = Z_to_bv 64 b -> getr regs 15 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps USEGS (mkst regs (0x14ea0 : word) m rom) (mkst r (0x14eb8 : word) m rom)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 30 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6 /\ getr r 28 = getr regs 28
      /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 16 = getr regs 16
      /\ getr r 17 = getr regs 17 /\ getr r 7 = getr regs 7
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R28 R29 R15 Hm Hb.
    eexists. split.
    - stepz NF_14e40 ND_14e40. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14e44 ND_14e44.
      stepz NF_14e48 ND_14e48.
      stepz NF_14e4c ND_14e4c. rewrite (zv_srli b 1 Hb).
      stepz NF_14e50 ND_14e50.
      stepz NF_14e54 ND_14e54.
      apply mst_refl.
    - post.
  Qed.

  (* the x2nmodp multmodp loop from its test (0x14eb8) to the latch (0x14e68); acc in a6 *)
  Lemma comb_mm : forall (i : nat) regs (x b p mreg : Z),
    getr regs 28 = Z_to_bv 64 x -> getr regs 29 = Z_to_bv 64 mreg -> getr regs 30 = Z_to_bv 64 b ->
    getr regs 16 = Z_to_bv 64 p -> getr regs 15 = Z_to_bv 64 POLY -> getr regs 13 = Z_to_bv 64 M32 ->
    (i <= 31)%nat -> 0 <= x < two32 -> x mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps USEGS (mkst regs (0x14eb8 : word) m rom) (mkst r (0x14e68 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (mm_loop i x b p)
      /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
      /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = Z_to_bv 64 M32 /\ getr r 14 = getr regs 14 /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 17 = getr regs 17 /\ getr r 7 = getr regs 7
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
      + stepz NF_14e58 ND_14e58.
        stepb_ft NF_14e5c ND_14e5c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; rewrite Hmi; cbn; lia).
        stepz NF_14e60 ND_14e60.
        stepz NF_14e64 ND_14e64.
        stepz NF_14e68 ND_14e68.
        stepb_ft NF_14e6c ND_14e6c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
        stepz NF_14e70 ND_14e70.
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
          -- stepz NF_14e58 ND_14e58.
             stepb_ft NF_14e5c ND_14e5c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14e60 ND_14e60.
             stepz NF_14e64 ND_14e64.
             stepz NF_14e68 ND_14e68.
             stepb_ft NF_14e6c ND_14e6c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14e70 ND_14e70.
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j x b p Ht Hz). reflexivity.
          -- post.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans USEGS _ (fun r => mkst r (0x14ea0 : word) m rom)
                   (fun r => getr r 28 = Z_to_bv 64 x /\ getr r 29 = Z_to_bv 64 mreg
                             /\ getr r 30 = Z_to_bv 64 b /\ getr r 16 = Z_to_bv 64 (Z.lxor p b)
                             /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                             /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
                             /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
                             /\ getr r 14 = getr regs 14 /\ getr r 17 = getr regs 17 /\ getr r 7 = getr regs 7 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14e58 ND_14e58.
              stepb_ft NF_14e5c ND_14e5c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14e60 ND_14e60.
              stepz NF_14e64 ND_14e64.
              stepz NF_14e68 ND_14e68.
              stepb_tk NF_14e6c ND_14e6c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S5 & S6 & S10 & S11 & S12 & S14 & S17 & S7x & K1).
          destruct (comb_shift r1 b mreg S28 S29 S15 Hmr ltac:(lia))
            as (r2 & M2 & T28 & T29 & T15 & T1 & T5 & T6 & T7 & T10 & T11 & T12 & T13 & T14 & T16 & T17 & T7x & K2).
          rewrite S1 in T1. rewrite S5 in T5. rewrite S6 in T6. rewrite S7 in T7. rewrite S10 in T10.
          rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S14 in T14. rewrite S16 in T16.
          rewrite S17 in T17. rewrite S7x in T7x. rewrite Hm' in T28. rewrite bstep14c in T29.
          destruct (IH r2 x (bstep b) (Z.lxor p b) (2 ^ Z.of_nat i) T7 T28 T29 T16 T15 T13
                      ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb eq_refl)
            as (r3 & M3 & V3 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & U7x & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i x) by assumption. reflexivity.
          -- rewrite U1, U5, U6, U10, U11, U12, U14, U17, U7x, T1, T5, T6, T10, T11, T12, T14, T17, T7x.
             repeat split; first [reflexivity | exact U13 | exact U15 |
               (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg x = 0) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : x mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hxnz; lia).
        eapply (runs_trans USEGS _ (fun r => mkst r (0x14ea0 : word) m rom)
                 (fun r => getr r 28 = Z_to_bv 64 x /\ getr r 29 = Z_to_bv 64 mreg
                           /\ getr r 30 = Z_to_bv 64 b /\ getr r 16 = Z_to_bv 64 p
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = getr regs 1 /\ getr r 5 = getr regs 5 /\ getr r 6 = getr regs 6
                           /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
                           /\ getr r 14 = getr regs 14 /\ getr r 17 = getr regs 17 /\ getr r 7 = getr regs 7 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14e58 ND_14e58.
            stepb_tk NF_14e5c ND_14e5c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S5 & S6 & S10 & S11 & S12 & S14 & S17 & S7x & K1).
        destruct (comb_shift r1 b mreg S28 S29 S15 Hmr ltac:(lia))
          as (r2 & M2 & T28 & T29 & T15 & T1 & T5 & T6 & T7 & T10 & T11 & T12 & T13 & T14 & T16 & T17 & T7x & K2).
        rewrite S1 in T1. rewrite S5 in T5. rewrite S6 in T6. rewrite S7 in T7. rewrite S10 in T10.
        rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13. rewrite S14 in T14. rewrite S16 in T16.
        rewrite S17 in T17. rewrite S7x in T7x. rewrite Hm' in T28. rewrite bstep14c in T29.
        destruct (IH r2 x (bstep b) p (2 ^ Z.of_nat i) T7 T28 T29 T16 T15 T13
                    ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hp eq_refl)
          as (r3 & M3 & V3 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & U7x & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i x) by assumption. reflexivity.
        -- rewrite U1, U5, U6, U10, U11, U12, U14, U17, U7x, T1, T5, T6, T10, T11, T12, T14, T17, T7x.
           repeat split; first [reflexivity | exact U13 | exact U15 |
             (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
  Qed.

  (* one x2nmodp iteration from its odd test (0x14e74) to the latch (0x14e68); p in a6 *)
  Lemma comb_body : forall regs (n k p : Z),
    getr regs 12 = Z_to_bv 64 n -> getr regs 17 = Z_to_bv 64 k -> getr regs 16 = Z_to_bv 64 p ->
    getr regs 5 = Z_to_bv 64 2147483648 -> getr regs 6 = Z_to_bv 64 X2NTc -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 13 = Z_to_bv 64 M32 -> getr regs 7 = Z_to_bv 64 NX2NT ->
    0 <= n < two64 -> 0 <= k < two64 -> 0 <= p < two32 ->
    exists r, msteps USEGS (mkst regs (0x14e74 : word) m rom) (mkst r (0x14e68 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (if Z.odd n then multmodp (x2n (k mod 32)) p else p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 14 = getr regs 14 /\ getr r 12 = Z_to_bv 64 n /\ getr r 17 = Z_to_bv 64 k
      /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 13 = Z_to_bv 64 M32 /\ getr r 7 = Z_to_bv 64 NX2NT
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs n k p R12 R17 R16 R5 R6 R15 R13 R7x Hn Hk Hp.
    pose proof (land_1_odd n) as Ho.
    destruct (Z.odd n) eqn:Hodd.
    - (* odd: p := multmodp (x2n_table[k & 31], p) *)
      pose proof (Z.mod_pos_bound k 32 ltac:(lia)) as Hk32.
      pose proof (S0UFuzzBase.x2n_range (k mod 32) Hk32) as Hxr.
      eapply (runs_trans USEGS _ (fun r => mkst r (0x14eb8 : word) m rom)
               (fun r => getr r 28 = Z_to_bv 64 (x2n (k mod 32)) /\ getr r 29 = Z_to_bv 64 2147483648
                         /\ getr r 30 = Z_to_bv 64 p /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 POLY
                         /\ getr r 13 = Z_to_bv 64 M32
                         /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
                         /\ getr r 14 = getr regs 14 /\ getr r 12 = Z_to_bv 64 n /\ getr r 17 = Z_to_bv 64 k
                         /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                         /\ getr r 7 = Z_to_bv 64 NX2NT
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepz NF_14e14 ND_14e14.
          stepb_ft NF_14e18 ND_14e18 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
          stepz NF_14e1c ND_14e1c.
          match goal with |- context [Z_to_bv 64 (Z.land k 31)] => rewrite (land_31_mod k) end.
          stepz NF_14e20 ND_14e20.
          stepb_ft NF_14e24 ND_14e24 ltac:(rwR; unfold NX2NT; zcond).   (* the UBSan table-bound check *)
          stepz NF_14e28 ND_14e28.
          chain_step;
          [ reflexivity
          | eapply step_lwu with (v := Z_to_bv 64 (x2n (k mod 32)));
            [ exact NF_14e2c | reflexivity | exact ND_14e2c
            | gres; imm_norm; rewrite zv_addi;
              replace (X2NTc + k mod 32 * 2 ^ 2 + 0) with (X2NT + 4 * (k mod 32)) by (unfold X2NTc, X2NT; lia);
              apply rd_x2n; [exact Himg | lia]
            | apply x2n_bs_v; lia ]
          | step_simpl; gres ].
          stepz NF_14e30 ND_14e30. stepz NF_14e34 ND_14e34. stepz NF_14e38 ND_14e38. stepz NF_14e3c ND_14e3c.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S7 & S28 & S29 & S16 & S15 & S13 & S1 & S10 & S11 & S14 & S12 & S17 & S5 & S6 & S7x & K1).
      destruct (comb_mm 31 r1 (x2n (k mod 32)) p 0 2147483648 S7 S28 S29 S16 S15 S13 ltac:(lia) Hxr
                  ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; apply S0UFuzzBase.x2n_nz; lia) Hp ltac:(lia)
                  ltac:(reflexivity))
        as (r2 & M2 & V2 & U1 & U5 & U6 & U10 & U11 & U12 & U13 & U14 & U15 & U17 & U7x & K2).
      exists r2. split; [exact M2|]. split.
      + rewrite V2. cbv iota. unfold multmodp. reflexivity.
      + rewrite U1, U5, U6, U10, U11, U12, U14, U17, U7x, S1, S5, S6, S10, S11, S12, S14, S17, S7x.
        repeat split; try reflexivity; try assumption.
        eapply keeps_cs_trans; [exact K1 | exact K2].
    - (* even: p unchanged *)
      eexists. split; [|split].
      + stepz NF_14e14 ND_14e14.
        stepb_tk NF_14e18 ND_14e18 ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + post.
      + post.
  Qed.

  (* the x2nmodp latch (0x14e68): n >>= 1; k++; leave to 0x14ed4 on n = 0 *)
  Lemma comb_latch : forall (f : nat) regs (n k p : Z),
    getr regs 12 = Z_to_bv 64 n -> getr regs 17 = Z_to_bv 64 k -> getr regs 16 = Z_to_bv 64 p ->
    getr regs 5 = Z_to_bv 64 2147483648 -> getr regs 6 = Z_to_bv 64 X2NTc -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 13 = Z_to_bv 64 M32 -> getr regs 7 = Z_to_bv 64 NX2NT ->
    0 <= n < two64 -> n < 2 ^ (Z.of_nat f + 1) -> (0 <= k /\ k + Z.of_nat f <= 99) -> 0 <= p < two32 ->
    exists r, msteps USEGS (mkst regs (0x14e68 : word) m rom) (mkst r (0x14ed4 : word) m rom)
      /\ getr r 16 = Z_to_bv 64 (x2n_loop f (Z.shiftr n 1) (k + 1) p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 14 = getr regs 14 /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    induction f as [|f IH]; intros regs n k p R12 R17 R16 R5 R6 R15 R13 R7x Hn64 Hn Hk Hp.
    - (* fuel 0: n < 2, so n >> 1 = 0 *)
      change (2 ^ (Z.of_nat 0 + 1)) with 2 in Hn.
      assert (Hs : Z.shiftr n 1 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
      eexists. split; [|split].
      + stepz NF_14e08 ND_14e08. rewrite (zv_srli n 1 Hn64), Hs.
        stepz NF_14e0c ND_14e0c.
        stepb_tk NF_14e10 ND_14e10 ltac:(reflexivity).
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
        * stepz NF_14e08 ND_14e08. rewrite (zv_srli n 1 Hn64). fold n'. rewrite Hz.
          stepz NF_14e0c ND_14e0c.
          stepb_tk NF_14e10 ND_14e10 ltac:(reflexivity).
          apply mst_refl.
        * gres. rewrite Hz, x2n_loop_done. exact R16.
        * post.
      + eapply (runs_trans USEGS _ (fun r => mkst r (0x14e74 : word) m rom)
                 (fun r => getr r 12 = Z_to_bv 64 n' /\ getr r 17 = Z_to_bv 64 (k + 1) /\ getr r 16 = Z_to_bv 64 p
                           /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
                           /\ getr r 14 = getr regs 14 /\ getr r 7 = Z_to_bv 64 NX2NT /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14e08 ND_14e08. rewrite (zv_srli n 1 Hn64). fold n'.
            stepz NF_14e0c ND_14e0c.
            stepb_ft NF_14e10 ND_14e10 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S12 & S17 & S16 & S5 & S6 & S15 & S13 & S1 & S10 & S11 & S14 & S7x & K1).
        destruct (comb_body r1 n' (k + 1) p S12 S17 S16 S5 S6 S15 S13 S7x ltac:(lia) ltac:(lia) Hp)
          as (r2 & M2 & V2 & U1 & U10 & U11 & U14 & U12 & U17 & U5 & U6 & U15 & U13 & U7x & K2).
        set (p2 := if Z.odd n' then multmodp (x2n ((k + 1) mod 32)) p else p) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. destruct (Z.odd n'); [apply multmodp_range; exact Hp | exact Hp]. }
        destruct (IH r2 n' (k + 1) p2 U12 U17 V2 U5 U6 U15 U13 U7x ltac:(lia) ltac:(lia) ltac:(lia) Hp2)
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
    exists r, msteps USEGS (mkst regs (0x14ee4 : word) m rom) (mkst r (0x14efc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 10 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 15 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 16 = getr regs 16
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R14 R10 R15 Hm Hb.
    eexists. split.
    - stepz NF_14e84 ND_14e84. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14e88 ND_14e88.
      stepz NF_14e8c ND_14e8c.
      stepz NF_14e90 ND_14e90. rewrite (zv_srli b 1 Hb).
      stepz NF_14e94 ND_14e94.
      stepz NF_14e98 ND_14e98.
      apply mst_refl.
    - post.
  Qed.

  (* the crc32_combine_op multmodp loop from its test (0x14efc) to the return *)
  Lemma comb_fin : forall (i : nat) regs (a b p c2 mreg : Z),
    getr regs 1 = retw ->
    getr regs 16 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 mreg -> getr regs 15 = Z_to_bv 64 POLY ->
    getr regs 10 = Z_to_bv 64 b -> getr regs 12 = Z_to_bv 64 p -> getr regs 11 = Z_to_bv 64 c2 ->
    getr regs 13 = Z_to_bv 64 M32 ->
    (i <= 31)%nat -> 0 <= a < two64 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> 0 <= c2 < two64 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps USEGS (mkst regs (0x14efc : word) m rom) (mkst r retw m rom)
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
      + stepz NF_14e9c ND_14e9c.
        stepb_ft NF_14ea0 ND_14ea0 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
        stepz NF_14ea4 ND_14ea4.
        stepz NF_14ea8 ND_14ea8.
        stepz NF_14eac ND_14eac.
        stepb_ft NF_14eb0 ND_14eb0 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
        stepz NF_14eb4 ND_14eb4.
        stepz NF_14eb8 ND_14eb8.
        stepret NF_14ebc ND_14ebc retw ltac:(rwR; reflexivity).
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
          -- stepz NF_14e9c ND_14e9c.
             stepb_ft NF_14ea0 ND_14ea0 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14ea4 ND_14ea4.
             stepz NF_14ea8 ND_14ea8.
             stepz NF_14eac ND_14eac.
             stepb_ft NF_14eb0 ND_14eb0 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14eb4 ND_14eb4.
             stepz NF_14eb8 ND_14eb8.
             stepret NF_14ebc ND_14ebc retw ltac:(rwR; reflexivity).
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j a b p Ht Hz). rewrite land_M32. reflexivity.
          -- solve_cs.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans USEGS _ (fun r => mkst r (0x14ee4 : word) m rom)
                   (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                             /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 b
                             /\ getr r 12 = Z_to_bv 64 (Z.lxor p b) /\ getr r 11 = Z_to_bv 64 c2
                             /\ getr r 13 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14e9c ND_14e9c.
              stepb_ft NF_14ea0 ND_14ea0 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14ea4 ND_14ea4.
              stepz NF_14ea8 ND_14ea8.
              stepz NF_14eac ND_14eac.
              stepb_tk NF_14eb0 ND_14eb0 ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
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
        eapply (runs_trans USEGS _ (fun r => mkst r (0x14ee4 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 mreg
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 b
                           /\ getr r 12 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 c2
                           /\ getr r 13 = Z_to_bv 64 M32 /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14e9c ND_14e9c.
            stepb_tk NF_14ea0 ND_14ea0 ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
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

  (* crc32_combine (0x14e24), at a length that is not negative *)
  Theorem comb_run : forall regs (crc1 crc2 len2 : Z),
    getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < two32 -> 0 <= crc2 < two64 -> 0 <= len2 < 9223372036854775808 ->
    exists r, msteps USEGS (mkst regs (0x14e24 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    intros regs crc1 crc2 len2 R1 R10 R11 R12 Hc1 Hc2 Hn.
    pose proof (x2nmodp_range_any len2 3) as Hxr. change (2 ^ 32) with two32 in Hxr.
    pose proof (x2nmodp_nz_any len2 3 ltac:(lia)) as Hxnz. change (2 ^ 32) with two32 in Hxnz.
    assert (Hx0 : x2nmodp len2 3 <> 0) by (intro E; apply Hxnz; rewrite E; reflexivity).
    (* to 0x14ed8 with op = x2nmodp len2 3 in a6 *)
    eapply (runs_trans USEGS _ (fun r => mkst r (0x14ed8 : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 (x2nmodp len2 3) /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                       /\ getr r 10 = Z_to_bv 64 crc1 /\ getr r 11 = Z_to_bv 64 crc2
                       /\ keeps_cs regs r)).
    { destruct (Z.eq_dec len2 0) as [-> | Hnz].
      - eexists. split.
        + stepb_ft NF_14dc4 ND_14dc4 ltac:(rewrite R12; apply zc_lts_0_false; lia).
          stepz NF_14dc8 ND_14dc8. stepz NF_14dcc ND_14dcc. stepz NF_14dd0 ND_14dd0. stepz NF_14dd4 ND_14dd4.
          stepz NF_14dd8 ND_14dd8. stepz NF_14ddc ND_14ddc. stepz NF_14de0 ND_14de0. stepz NF_14de4 ND_14de4.
          stepb_tk NF_14de8 ND_14de8 ltac:(rwR; reflexivity).
          apply mst_refl.
        + unfold POLY, M32. post.
      - eapply (runs_trans USEGS _ (fun r => mkst r (0x14e74 : word) m rom)
                 (fun r => getr r 12 = Z_to_bv 64 len2 /\ getr r 17 = Z_to_bv 64 3 /\ getr r 16 = Z_to_bv 64 X0
                           /\ getr r 5 = Z_to_bv 64 2147483648 /\ getr r 6 = Z_to_bv 64 X2NTc
                           /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 13 = Z_to_bv 64 M32
                           /\ getr r 1 = retw /\ getr r 10 = Z_to_bv 64 crc1 /\ getr r 11 = Z_to_bv 64 crc2
                           /\ getr r 14 = Z_to_bv 64 2147483648 /\ getr r 7 = Z_to_bv 64 NX2NT
                           /\ keeps_cs regs r)).
        { eexists. split.
          - stepb_ft NF_14dc4 ND_14dc4 ltac:(rewrite R12; apply zc_lts_0_false; lia).
            stepz NF_14dc8 ND_14dc8. stepz NF_14dcc ND_14dcc. stepz NF_14dd0 ND_14dd0. stepz NF_14dd4 ND_14dd4.
            stepz NF_14dd8 ND_14dd8. stepz NF_14ddc ND_14ddc. stepz NF_14de0 ND_14de0. stepz NF_14de4 ND_14de4.
            stepb_ft NF_14de8 ND_14de8 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            stepz NF_14dec ND_14dec. stepz NF_14df0 ND_14df0. stepz NF_14df4 ND_14df4. try fix_auipc.
            stepz NF_14df8 ND_14df8. stepz NF_14dfc ND_14dfc. stepz NF_14e00 ND_14e00. stepz NF_14e04 ND_14e04.
            apply mst_refl.
          - unfold X0, X2NTc, NX2NT, POLY, M32. post. }
        cbv beta. intros r1 (S12 & S17 & S16 & S5 & S6 & S15 & S13 & S1 & S10 & S11 & S14 & S7x & K1).
        destruct (comb_body r1 len2 3 X0 S12 S17 S16 S5 S6 S15 S13 S7x ltac:(lia) ltac:(lia) ltac:(unfold X0; lia))
          as (r2 & M2 & V2 & U1 & U10 & U11 & U14 & U12 & U17 & U5 & U6 & U15 & U13 & U7x & K2).
        set (p2 := if Z.odd len2 then multmodp (x2n (3 mod 32)) X0 else X0) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. destruct (Z.odd len2); [apply multmodp_range; unfold X0; lia | unfold X0; lia]. }
        destruct (comb_latch 63 r2 len2 3 p2 U12 U17 V2 U5 U6 U15 U13 U7x ltac:(lia)
                    ltac:(change (2 ^ (Z.of_nat 63 + 1)) with two64; lia) ltac:(lia) Hp2)
          as (r3 & M3 & V3 & W1 & W10 & W11 & W14 & W15 & W13 & K3).
        assert (Vx : getr r3 16 = Z_to_bv 64 (x2nmodp len2 3)).
        { rewrite V3. unfold x2nmodp. change 64%nat with (S 63).
          rewrite (x2n_loop_step 63 len2 3) by exact Hnz. subst p2. reflexivity. }
        assert (M4 : msteps USEGS (mkst r3 (0x14ed4 : word) m rom) (mkst r3 (0x14ed8 : word) m rom)).
        { stepb_ft NF_14e74 ND_14e74 ltac:(rewrite Vx; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hx0).
          apply mst_refl. }
        exists r3. split; [eapply msteps_trans; [exact M2 | eapply msteps_trans; [exact M3 | exact M4]]|].
        rewrite W1, W10, W11, W14, U1, U10, U11, U14.
        repeat split; first [exact Vx | exact W15 | exact W13 | assumption |
          (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2 | exact K3])]. }
    cbv beta. intros r1 (S1 & S16 & S14 & S15 & S13 & S10 & S11 & K1).
    (* 0x14ed8: p := 0; b := crc1 & M32; on to the crc32_combine_op loop *)
    eapply (runs_trans USEGS _ (fun r => mkst r (0x14efc : word) m rom)
             (fun r => getr r 1 = retw /\ getr r 16 = Z_to_bv 64 (x2nmodp len2 3) /\ getr r 14 = Z_to_bv 64 2147483648
                       /\ getr r 15 = Z_to_bv 64 POLY /\ getr r 10 = Z_to_bv 64 (Z.land crc1 M32)
                       /\ getr r 12 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 crc2 /\ getr r 13 = Z_to_bv 64 M32
                       /\ keeps_cs r1 r)).
    { eexists. split.
      - stepz NF_14e78 ND_14e78. stepz NF_14e7c ND_14e7c. stepz NF_14e80 ND_14e80. apply mst_refl.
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

Theorem u0_crc32_combine : U0_crc32_combine_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
  intros regs m rom retw crc1 crc2 len2 R1 Hret R10 R11 R12 Hc1 Hc2 Hn Himg.
  exact (comb_run m rom retw Hret Himg regs crc1 crc2 len2 R1 R10 R11 R12 Hc1 Hc2 Hn).
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Ltac zcond :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  repeat match goal with
    | |- context [?a mod two64] =>
        lazymatch a with
        | Zneg _ => let v := eval vm_compute in (a mod two64) in change (a mod two64) with v
        | _ => rewrite (mod_small_64 a) by lia
        end
    end;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.
End S0UFuzz_comb.

Module S0UFuzz_gen.
(* crc32_combine_gen64 and its inlined x2nmodp / multmodp at the UBSan image of zlib 1.4 (0x14cf0 .. 0x14db0): the plain
   build's code with other registers and the UBSan check of the table bound. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0UFuzzBase S0UFuzzIface.
Import asan_agrees_alloc_forced_only.FuzzMem.
Import S0UFuzz_code14.
Import LiaFast.
Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition X2NTv : Z := 72020.   (* x2n_table, 0x11954 *)
Definition NX2NT : Z := -72021.  (* ~x2n_table, the UBSan pointer-overflow bound *)

(* a branch condition on literals and in-range values *)
Ltac zcond :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  repeat match goal with
    | |- context [?a mod two64] =>
        lazymatch a with
        | Zneg _ => let v := eval vm_compute in (a mod two64) in change (a mod two64) with v
        | _ => rewrite (mod_small_64 a) by lia
        end
    end;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.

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
  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (* the multmodp shift block: t0 >>= 1; b := bstep b *)
  Lemma gen_shift : forall regs (b mreg : Z),
    getr regs 6 = Z_to_bv 64 mreg -> getr regs 17 = Z_to_bv 64 b -> getr regs 16 = Z_to_bv 64 POLY ->
    0 <= mreg < two64 -> 0 <= b < two64 ->
    exists r, msteps USEGS (mkst regs (0x14d60 : word) m rom) (mkst r (0x14d78 : word) m rom)
      /\ getr r 6 = Z_to_bv 64 (Z.shiftr mreg 1)
      /\ getr r 17 = Z_to_bv 64 (Z.lxor (Z.shiftr b 1) (Z.land (if Z.odd b then ONES64 else 0) POLY))
      /\ getr r 16 = Z_to_bv 64 POLY
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 11 = getr regs 11
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14
      /\ getr r 5 = getr regs 5 /\ getr r 15 = getr regs 15
      /\ keeps_cs regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs b mreg R5 R16 R15 Hm Hb.
    eexists. split.
    - stepz NF_14d00 ND_14d00. rewrite (zv_srli mreg 1 Hm).
      stepz NF_14d04 ND_14d04.
      stepz NF_14d08 ND_14d08.
      stepz NF_14d0c ND_14d0c. rewrite (zv_srli b 1 Hb).
      stepz NF_14d10 ND_14d10.
      stepz NF_14d14 ND_14d14.
      apply mst_refl.
    - post.
  Qed.

  (* the inlined multmodp loop from its test (0x14d78) to the x2nmodp latch (0x14d28) *)
  Lemma gen_mm : forall (i : nat) regs (x b p mreg : Z),
    getr regs 5 = Z_to_bv 64 x -> getr regs 6 = Z_to_bv 64 mreg -> getr regs 17 = Z_to_bv 64 b ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 16 = Z_to_bv 64 POLY ->
    (i <= 31)%nat -> 0 <= x < two32 -> x mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < two32 -> 0 <= p < two32 -> mreg = 2 ^ Z.of_nat i ->
    exists r, msteps USEGS (mkst regs (0x14d78 : word) m rom) (mkst r (0x14d28 : word) m rom)
      /\ getr r 11 = Z_to_bv 64 (mm_loop i x b p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
      /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 16 = Z_to_bv 64 POLY
      /\ getr r 15 = getr regs 15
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
      + stepz NF_14d18 ND_14d18.
        stepb_ft NF_14d1c ND_14d1c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
        stepz NF_14d20 ND_14d20.
        stepz NF_14d24 ND_14d24.
        stepz NF_14d28 ND_14d28.
        stepb_ft NF_14d2c ND_14d2c ltac:(rewrite ?getr_zero; rewrite Z.land_0_l; rewrite zc_eq by lia; reflexivity).
        stepz NF_14d30 ND_14d30.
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
          -- stepz NF_14d18 ND_14d18.
             stepb_ft NF_14d1c ND_14d1c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
             stepz NF_14d20 ND_14d20.
             stepz NF_14d24 ND_14d24.
             stepz NF_14d28 ND_14d28.
             stepb_ft NF_14d2c ND_14d2c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; reflexivity).
             stepz NF_14d30 ND_14d30.
             apply mst_refl.
          -- gres. rewrite (mm_loop_exit j x b p Ht Hz). reflexivity.
          -- post.
        * (* a lower bit left: shift, go on *)
          eapply (runs_trans USEGS _ (fun r => mkst r (0x14d60 : word) m rom)
                   (fun r => getr r 5 = Z_to_bv 64 x /\ getr r 6 = Z_to_bv 64 mreg
                             /\ getr r 17 = Z_to_bv 64 b /\ getr r 11 = Z_to_bv 64 (Z.lxor p b)
                             /\ getr r 16 = Z_to_bv 64 POLY
                             /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
                             /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 15 = getr regs 15
                             /\ keeps_cs regs r)).
          { eexists. split.
            - stepz NF_14d18 ND_14d18.
              stepb_ft NF_14d1c ND_14d1c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
              stepz NF_14d20 ND_14d20.
              stepz NF_14d24 ND_14d24.
              stepz NF_14d28 ND_14d28.
              stepb_tk NF_14d2c ND_14d2c ltac:(rewrite ?getr_zero; rewrite E2; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
              apply mst_refl.
            - post. }
          cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & S15x & K1).
          destruct (gen_shift r1 b mreg S5 S16 S15 Hmr ltac:(lia))
            as (r2 & M2 & T5 & T16 & T15 & T1 & T10 & T11 & T12 & T13 & T14 & T17 & T15x & K2).
          rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
          rewrite S14 in T14. rewrite S17 in T17. rewrite S15x in T15x. rewrite Hm' in T5. rewrite bstep14g in T16.
          destruct (IH r2 x (bstep b) (Z.lxor p b) (2 ^ Z.of_nat i) T17 T5 T16 T11 T15
                      ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hpb eq_refl)
            as (r3 & M3 & V3 & U1 & U10 & U12 & U13 & U14 & U15 & U15x & K3).
          exists r3. split; [|split].
          -- eapply msteps_trans; [exact M2 | exact M3].
          -- rewrite V3. subst j. rewrite (mm_loop_go i x) by assumption. reflexivity.
          -- rewrite U1, U10, U12, U13, U14, U15x, T1, T10, T12, T13, T14, T15x.
             repeat split; first [reflexivity | exact U15 |
               (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
      + (* bit j clear: shift, go on *)
        assert (E1 : Z.land mreg x = 0)
          by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
        assert (Hnz : x mod 2 ^ Z.of_nat j <> 0) by (rewrite Hsplit in Hxnz; lia).
        eapply (runs_trans USEGS _ (fun r => mkst r (0x14d60 : word) m rom)
                 (fun r => getr r 5 = Z_to_bv 64 x /\ getr r 6 = Z_to_bv 64 mreg
                           /\ getr r 17 = Z_to_bv 64 b /\ getr r 11 = Z_to_bv 64 p
                           /\ getr r 16 = Z_to_bv 64 POLY
                           /\ getr r 1 = getr regs 1 /\ getr r 10 = getr regs 10 /\ getr r 12 = getr regs 12
                           /\ getr r 13 = getr regs 13 /\ getr r 14 = getr regs 14 /\ getr r 15 = getr regs 15
                             /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14d18 ND_14d18.
            stepb_tk NF_14d1c ND_14d1c ltac:(rewrite ?getr_zero; rewrite E1; rewrite zc_eq by lia; reflexivity).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & S15x & K1).
        destruct (gen_shift r1 b mreg S5 S16 S15 Hmr ltac:(lia))
          as (r2 & M2 & T5 & T16 & T15 & T1 & T10 & T11 & T12 & T13 & T14 & T17 & T15x & K2).
        rewrite S1 in T1. rewrite S10 in T10. rewrite S11 in T11. rewrite S12 in T12. rewrite S13 in T13.
        rewrite S14 in T14. rewrite S17 in T17. rewrite S15x in T15x. rewrite Hm' in T5. rewrite bstep14g in T16.
        destruct (IH r2 x (bstep b) p (2 ^ Z.of_nat i) T17 T5 T16 T11 T15
                    ltac:(lia) Hx ltac:(rewrite <- Hj; exact Hnz) Hb' Hp eq_refl)
          as (r3 & M3 & V3 & U1 & U10 & U12 & U13 & U14 & U15 & U15x & K3).
        exists r3. split; [|split].
        -- eapply msteps_trans; [exact M2 | exact M3].
        -- rewrite V3. subst j. rewrite (mm_loop_skip i x) by assumption. reflexivity.
        -- rewrite U1, U10, U12, U13, U14, U15x, T1, T10, T12, T13, T14, T15x.
           repeat split; first [reflexivity | exact U15 |
             (eapply keeps_cs_trans; [exact K1|]; eapply keeps_cs_trans; [exact K2| exact K3])].
  Qed.

  (* one x2nmodp iteration from its odd test (0x14d38) to the latch (0x14d28); b = p on entry *)
  Lemma gen_body : forall regs (n k p : Z),
    getr regs 10 = Z_to_bv 64 n -> getr regs 12 = Z_to_bv 64 k -> getr regs 17 = Z_to_bv 64 p ->
    getr regs 13 = Z_to_bv 64 2147483648 -> getr regs 14 = Z_to_bv 64 X2NTv -> getr regs 16 = Z_to_bv 64 POLY ->
    getr regs 15 = Z_to_bv 64 NX2NT ->
    0 <= n < two64 -> 0 <= k < two64 -> 0 <= p < two32 ->
    exists r, msteps USEGS (mkst regs (0x14d38 : word) m rom) (mkst r (0x14d28 : word) m rom)
      /\ getr r 11 = Z_to_bv 64 (if Z.odd n then multmodp (x2n (k mod 32)) p else p)
      /\ getr r 1 = getr regs 1 /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 k
      /\ getr r 13 = Z_to_bv 64 2147483648 /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 16 = Z_to_bv 64 POLY
      /\ getr r 15 = Z_to_bv 64 NX2NT
      /\ keeps_cs regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs n k p R10 R12 R16 R13 R14 R15 R15x Hn Hk Hp.
    pose proof (land_1_odd n) as Ho.
    destruct (Z.odd n) eqn:Hodd.
    - (* odd: p := multmodp (x2n_table[k & 31], p) *)
      pose proof (Z.mod_pos_bound k 32 ltac:(lia)) as Hk32.
      pose proof (S0UFuzzBase.x2n_range (k mod 32) Hk32) as Hxr.
      eapply (runs_trans USEGS _ (fun r => mkst r (0x14d78 : word) m rom)
               (fun r => getr r 5 = Z_to_bv 64 (x2n (k mod 32)) /\ getr r 6 = Z_to_bv 64 2147483648
                         /\ getr r 17 = Z_to_bv 64 p /\ getr r 11 = Z_to_bv 64 0 /\ getr r 16 = Z_to_bv 64 POLY
                         /\ getr r 1 = getr regs 1 /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 k
                         /\ getr r 13 = Z_to_bv 64 2147483648 /\ getr r 14 = Z_to_bv 64 X2NTv
                         /\ getr r 15 = Z_to_bv 64 NX2NT
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepz NF_14cd8 ND_14cd8.
          stepb_ft NF_14cdc ND_14cdc ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
          stepz NF_14ce0 ND_14ce0.
          match goal with |- context [Z_to_bv 64 (Z.land k 31)] => rewrite (land_31_mod k) end.
          stepz NF_14ce4 ND_14ce4.
          stepb_ft NF_14ce8 ND_14ce8 ltac:(rwR; unfold NX2NT; zcond).   (* the UBSan table-bound check *)
          stepz NF_14cec ND_14cec.
          stepz NF_14cf0 ND_14cf0.
          chain_step;
          [ reflexivity
          | eapply step_lwu with (v := Z_to_bv 64 (x2n (k mod 32)));
            [ exact NF_14cf4 | reflexivity | exact ND_14cf4
            | gres; imm_norm; rewrite zv_addi;
              replace (X2NTv + k mod 32 * 2 ^ 2 + 0) with (X2NT + 4 * (k mod 32)) by (unfold X2NTv, X2NT; lia);
              apply rd_x2n; [exact Himg | lia]
            | apply x2n_bs_v; lia ]
          | step_simpl; gres ].
          stepz NF_14cf8 ND_14cf8. stepz NF_14cfc ND_14cfc.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S17 & S5 & S16 & S11 & S15 & S1 & S10 & S12 & S13 & S14 & S15x & K1).
      destruct (gen_mm 31 r1 (x2n (k mod 32)) p 0 2147483648 S17 S5 S16 S11 S15 ltac:(lia) Hxr
                  ltac:(change (2 ^ (Z.of_nat 31 + 1)) with two32; apply S0UFuzzBase.x2n_nz; lia) Hp ltac:(lia)
                  ltac:(reflexivity))
        as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & U15x & K2).
      exists r2. split; [exact M2|]. split.
      + rewrite V2. cbv iota. unfold multmodp. reflexivity.
      + rewrite U1, U10, U12, U13, U14, U15x, S1, S10, S12, S13, S14, S15x.
        repeat split; try reflexivity; try assumption.
        eapply keeps_cs_trans; [exact K1 | exact K2].
    - (* even: p unchanged *)
      eexists. split; [|split].
      + stepz NF_14cd8 ND_14cd8.
        stepb_tk NF_14cdc ND_14cdc ltac:(rewrite Ho; rewrite zc_eq by lia; reflexivity).
        stepz NF_14cc4 ND_14cc4.
        apply mst_refl.
      + post.
      + post.
  Qed.

  (* the x2nmodp latch (0x14d28): n >>= 1; k++; b := p; exit on n = 0 *)
  Lemma gen_latch : forall (f : nat) regs (n k p : Z),
    getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 n -> getr regs 12 = Z_to_bv 64 k -> getr regs 11 = Z_to_bv 64 p ->
    getr regs 13 = Z_to_bv 64 2147483648 -> getr regs 14 = Z_to_bv 64 X2NTv -> getr regs 16 = Z_to_bv 64 POLY ->
    getr regs 15 = Z_to_bv 64 NX2NT ->
    0 <= n < two64 -> n < 2 ^ (Z.of_nat f + 1) -> (0 <= k /\ k + Z.of_nat f <= 99) -> 0 <= p < two32 ->
    exists r, msteps USEGS (mkst regs (0x14d28 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (x2n_loop f (Z.shiftr n 1) (k + 1) p)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    induction f as [|f IH]; intros regs n k p R1 R10 R12 R11 R13 R14 R15 R15x Hn64 Hn Hk Hp.
    - (* fuel 0: n < 2, so n >> 1 = 0 *)
      change (2 ^ (Z.of_nat 0 + 1)) with 2 in Hn.
      assert (Hs : Z.shiftr n 1 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
      eexists. split; [|split].
      + stepz NF_14cc8 ND_14cc8. rewrite (zv_srli n 1 Hn64), Hs.
        stepz NF_14ccc ND_14ccc.
        stepz NF_14cd0 ND_14cd0.
        stepb_tk NF_14cd4 ND_14cd4 ltac:(reflexivity).
        stepz NF_14d34 ND_14d34.
        stepret NF_14d38 ND_14d38 retw ltac:(rwR; reflexivity).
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
        * stepz NF_14cc8 ND_14cc8. rewrite (zv_srli n 1 Hn64). fold n'. rewrite Hz.
          stepz NF_14ccc ND_14ccc.
          stepz NF_14cd0 ND_14cd0.
          stepb_tk NF_14cd4 ND_14cd4 ltac:(reflexivity).
          stepz NF_14d34 ND_14d34.
          stepret NF_14d38 ND_14d38 retw ltac:(rwR; reflexivity).
          apply mst_refl.
        * gres. rewrite Hz, x2n_loop_done. rwR. reflexivity.
        * solve_cs.
      + eapply (runs_trans USEGS _ (fun r => mkst r (0x14d38 : word) m rom)
                 (fun r => getr r 1 = retw /\ getr r 10 = Z_to_bv 64 n' /\ getr r 12 = Z_to_bv 64 (k + 1)
                           /\ getr r 17 = Z_to_bv 64 p /\ getr r 13 = Z_to_bv 64 2147483648
                           /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 16 = Z_to_bv 64 POLY
                           /\ getr r 15 = Z_to_bv 64 NX2NT
                           /\ keeps_cs regs r)).
        { eexists. split.
          - stepz NF_14cc8 ND_14cc8. rewrite (zv_srli n 1 Hn64). fold n'.
            stepz NF_14ccc ND_14ccc.
            stepz NF_14cd0 ND_14cd0.
            stepb_ft NF_14cd4 ND_14cd4 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
            apply mst_refl.
          - post. }
        cbv beta. intros r1 (S1 & S10 & S12 & S16 & S13 & S14 & S15 & S15x & K1).
        destruct (gen_body r1 n' (k + 1) p S10 S12 S16 S13 S14 S15 S15x ltac:(lia) ltac:(lia) Hp)
          as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & U15x & K2).
        rewrite S1 in U1.
        set (p2 := if Z.odd n' then multmodp (x2n ((k + 1) mod 32)) p else p) in V2.
        assert (Hp2 : 0 <= p2 < two32).
        { subst p2. unfold multmodp. destruct (Z.odd n'); [apply mm_loop14g_range; lia | exact Hp]. }
        destruct (IH r2 n' (k + 1) p2 U1 U10 U12 V2 U13 U14 U15 U15x ltac:(lia) ltac:(lia) ltac:(lia) Hp2)
          as (r3 & M3 & V3 & K3).
        exists r3. split; [|split].
        * eapply msteps_trans; [exact M2 | exact M3].
        * rewrite V3. subst g p2. rewrite (x2n_loop_step f n') by exact Hnz. reflexivity.
        * eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2 | exact K3].
  Qed.

  (* crc32_combine_gen64 (0x14cf0), at a length that is not negative *)
  Theorem gen_run : forall regs (n : Z),
    getr regs 1 = retw -> getr regs 10 = Z_to_bv 64 n ->
    0 <= n < 9223372036854775808 ->
    exists r, msteps USEGS (mkst regs (0x14cf0 : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (x2nmodp n 3)
      /\ keeps_cs regs r.
  Proof using fx m rom retw Hret Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
    intros regs n R1 R10 Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split].
      + stepb_ft NF_14c90 ND_14c90 ltac:(rewrite R10; apply zc_lts_0_false; lia).
        stepz NF_14c94 ND_14c94.
        stepb_tk NF_14c98 ND_14c98 ltac:(rewrite R10; reflexivity).
        stepz NF_14d44 ND_14d44.
        stepret NF_14d48 ND_14d48 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      + gres. rwR. unfold x2nmodp. rewrite x2n_loop_done. reflexivity.
      + solve_cs.
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x14d38 : word) m rom)
               (fun r => getr r 1 = retw /\ getr r 10 = Z_to_bv 64 n /\ getr r 12 = Z_to_bv 64 3
                         /\ getr r 17 = Z_to_bv 64 2147483648 /\ getr r 13 = Z_to_bv 64 2147483648
                         /\ getr r 14 = Z_to_bv 64 X2NTv /\ getr r 16 = Z_to_bv 64 POLY
                         /\ getr r 15 = Z_to_bv 64 NX2NT
                         /\ keeps_cs regs r)).
      { eexists. split.
        - stepb_ft NF_14c90 ND_14c90 ltac:(rewrite R10; apply zc_lts_0_false; lia).
          stepz NF_14c94 ND_14c94.
          stepb_ft NF_14c98 ND_14c98 ltac:(rewrite R10; rewrite zc_eq by lia; apply Z.eqb_neq; exact Hnz).
          stepz NF_14c9c ND_14c9c. stepz NF_14ca0 ND_14ca0. stepz NF_14ca4 ND_14ca4. try fix_auipc. stepz NF_14ca8 ND_14ca8.
          stepz NF_14cac ND_14cac. stepz NF_14cb0 ND_14cb0. stepz NF_14cb4 ND_14cb4. stepz NF_14cb8 ND_14cb8.
          stepz NF_14cbc ND_14cbc.
          stepz NF_14cc0 ND_14cc0.
          apply mst_refl.
        - unfold X2NTv, NX2NT, POLY. post. }
      cbv beta. intros r1 (S1 & S10 & S12 & S16 & S13 & S14 & S15 & S15x & K1).
      destruct (gen_body r1 n 3 X0 S10 S12 S16 S13 S14 S15 S15x ltac:(lia) ltac:(lia) ltac:(unfold X0; lia))
        as (r2 & M2 & V2 & U1 & U10 & U12 & U13 & U14 & U15 & U15x & K2).
      rewrite S1 in U1.
      set (p2 := if Z.odd n then multmodp (x2n (3 mod 32)) X0 else X0) in V2.
      assert (Hp2 : 0 <= p2 < two32).
      { subst p2. unfold multmodp, X0. destruct (Z.odd n); [apply mm_loop14g_range; lia | lia]. }
      destruct (gen_latch 63 r2 n 3 p2 U1 U10 U12 V2 U13 U14 U15 U15x ltac:(lia)
                  ltac:(change (2 ^ (Z.of_nat 63 + 1)) with two64; lia) ltac:(lia) Hp2) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + rewrite V3. unfold x2nmodp. change 64%nat with (S 63).
        rewrite (x2n_loop_step 63 n 3) by exact Hnz. subst p2. reflexivity.
      + eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2 | exact K3].
  Qed.
End GEN.

Theorem u0_crc32_combine_gen : U0_crc32_combine_gen_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @Hret; @Himg]).
  intros regs m rom retw len2 R1 Hret R10 Hn Himg.
  (* 1.4: crc32_combine_gen is x2nmodp at a length that is not negative *)
  unfold crc32_combine_gen, crc32_combine_gen64. rewrite (proj2 (Z.ltb_ge len2 0)) by lia.
  exact (gen_run m rom retw Hret Himg regs len2 R1 R10 Hn).
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Ltac zcond :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  repeat match goal with
    | |- context [?a mod two64] =>
        lazymatch a with
        | Zneg _ => let v := eval vm_compute in (a mod two64) in change (a mod two64) with v
        | _ => rewrite (mod_small_64 a) by lia
        end
    end;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.
End S0UFuzz_gen.

Module S0UFuzzC.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface S0UFuzzStmt UbsanCrcWalks.S0UFuzz_crc S0UFuzz_cop S0UFuzz_gen
  S0UFuzz_comb S0UFuzzA.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section PHASE2.
  Variables (mem : word -> option byte) (sp data : word) (n : Z) (M0 rom : word -> option byte).
  Hypothesis HU : u0H mem sp data n M0.
  Variable Bv : Z.
  Hypothesis HBv : Bv = hB mem data.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation udata := (bv_unsigned data).
  #[local] Abbreviation D k := (HD mem data k).
  #[local] Abbreviation CH off k := (CHK mem data off k).

  Lemma Bv_range2 : 1 <= Bv <= 256.
  Proof using mem data Bv HBv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @HBv; @sp; @HU]). rewrite HBv. apply hB_range.
    Qed.

  Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp);
                 pose proof (Un _ _ _ _ _ HU); pose proof (Unw _ _ _ _ _ HU); pose proof (Udata _ _ _ _ _ HU);
                 pose proof (Usp _ _ _ _ _ HU); pose proof (Uapart _ _ _ _ _ HU); pose proof Bv_range2.

  Ltac post :=
    repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].
  Ltac retok := apply ret_ok_even; reflexivity.
  Ltac xfer K H H2 :=
    lazymatch type of K with keeps_cs ?ra ?rb =>
      lazymatch type of H with getr _ ?i = ?v =>
        assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
      end
    end.

  Lemma phase2 : forall regs m offq,
    getr regs 11 = Z_to_bv 64 offq -> getr regs 18 = Z_to_bv 64 (crc32_spec 0 (D offq)) ->
    getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
    getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 Bv ->
    getr regs 22 = Z_to_bv 64 0 -> getr regs 26 = Z_to_bv 64 4294967295 ->
    MINV sp M0 m -> 0 <= offq <= n -> n - offq < Bv -> n mod Bv = n - offq ->
    exists r m', msteps USEGS (mkst regs (0x14350 : word) m rom) (mkst r (0x14418 : word) m' rom)
      /\ MINV sp M0 m' /\ lkeeps hk regs r
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 21 = Z_to_bv 64 (n - offq) /\ getr r 26 = Z_to_bv 64 4294967295
      /\ getr r 27 = Z_to_bv 64 (ONES64 - udata).
  Proof using fx mem sp data n M0 rom HU Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU; @Bv;
    @HBv]).
    intros regs m offq R11 R18 R2 R8 R9 R19 R20 R22 R26 HM Hoff HT Hmod.
    ranges.
    set (C := crc32_spec 0 (D offq)) in R18.
    assert (HCr : 0 <= C < two32) by (subst C; apply crc32_spec_range, HD_bytes).
    set (T := n - offq) in *.
    set (NX := ONES64 - udata).
    assert (S1 : exists r, msteps USEGS (mkst regs (0x14350 : word) m rom) (mkst r (0x14568 : word) m rom)
      /\ getr r 1 = (0x1436c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 C /\ getr r 11 = Z_to_bv 64 (udata + offq) /\ getr r 12 = Z_to_bv 64 T
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 18 = Z_to_bv 64 C
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk regs r).
    { eexists. split.
      - stepi F_142f0 D_142f0; gres; imm_norm; rwR. rewrite zv_not by lia. fold NX.
        stepb_ft F_142f4 D_142f4 ltac:(rwR; rewrite zc_ltu by (unfold NX, ONES64; lia); apply Z.ltb_ge; unfold NX, ONES64; lia).
        stepz F_142f8 D_142f8.
        stepi F_142fc D_142fc. 1: gres; rwR; rewrite u64_lit by lia; lia. znorm.
        zval T ltac:(unfold v_remu; rewrite !u64_lit by lia; rewrite Hmod; reflexivity).
        stepz F_14300 D_14300. stepz F_14304 D_14304. stepz F_14308 D_14308.
        apply mst_refl.
      - unfold hk. post. }
    destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A20 & A21 & A22 & A26 & A27 & K1).
    destruct (u0_crc32_z r1 m rom (0x1436c%bv : word) (usp - 112) C (udata + offq) T
                A1 ltac:(retok) A2 A10 A11 A12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m); [exact HM | lia | change (Z.of_nat 112) with 112; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM)
                ltac:(apply (minv_rd_off_ mem sp data n M0 HU m offq T HM); lia))
      as (r2 & m2 & M2 & V2 & K2 & F2).
    rewrite (minv_bytes_ mem sp data n M0 HU m offq T HM) in V2 by lia.
    change (bytes_at USEGS mem (udata + offq) (Z.to_nat T)) with (CH offq T) in V2.
    assert (ECRC : crc32_z_model (udata + offq) C (CH offq T) = crc32_spec 0 (D n)).
    { subst C. replace (HD mem data n) with (D (offq + T)) by (f_equal; lia).
      unfold HD, CHK. rewrite (bytes_at_appZ USEGS mem udata offq T) by lia.
      apply harness_crc_stream; apply bytes_at_range. }
    rewrite ECRC in V2. set (CRC := crc32_spec 0 (D n)) in V2.
    assert (HCRC : 0 <= CRC < two32) by (subst CRC; apply crc32_spec_range, HD_bytes).
    pose proof (sx32_range CRC HCRC) as HsxCRC.
    assert (HM2 : MINV sp M0 m2)
      by (eapply (minv_frame_ mem sp data n M0 HU m m2); [exact HM | exact F2 | lia | lia | lia]).
    xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A19 B19. xfer K2 A20 B20.
    xfer K2 A21 B21. xfer K2 A22 B22. xfer K2 A26 B26. xfer K2 A27 B27.
    assert (S3 : exists r, msteps USEGS (mkst r2 (0x1436c%bv : word) m2 rom) (mkst r (0x14ce4 : word) m2 rom)
      /\ getr r 1 = (0x14384%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 0 /\ getr r 11 = Z_to_bv 64 udata /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 18 = Z_to_bv 64 (sx32 CRC) /\ getr r 23 = Z_to_bv 64 CRC
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 22 = Z_to_bv 64 0 /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r2 r).
    { eexists. split.
      - stepz F_1430c D_1430c. stepz F_14310 D_14310. rewrite (mod_small_32 CRC) by lia.
        stepz F_14314 D_14314. stepz F_14318 D_14318. stepz F_1431c D_1431c. stepz F_14320 D_14320.
        apply mst_refl.
      - unfold hk. post. }
    destruct S3 as (r3 & M3 & B1 & B2' & B10 & B11 & B12 & B18' & B23 & B8' & B9' & B19' & B20' & B21' & B22' & B26' & B27' & K3).
    destruct (u0_crc32 r3 m2 rom (0x14384%bv : word) (usp - 112) 0 udata n n
                B1 ltac:(retok) B2' B10 B11 B12
                ltac:(lia) ltac:(rewrite Z.mod_small; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m2); [exact HM2 | lia | change (Z.of_nat 112) with 112; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM2)
                (minv_rd_ mem sp data n M0 HU m2 HM2))
      as (r4 & m4 & M4 & V4 & K4 & F4).
    rewrite <- (Z.add_0_r udata) in V4. rewrite (minv_bytes_ mem sp data n M0 HU m2 0 n HM2) in V4 by lia.
    rewrite (Z.add_0_r udata) in V4. change (bytes_at USEGS mem udata (Z.to_nat n)) with (D n) in V4.
    rewrite (crc32_z_model_spec udata 0 (D n) (HD_bytes mem data n)) in V4. fold CRC in V4.
    assert (HM4 : MINV sp M0 m4)
      by (eapply (minv_frame_ mem sp data n M0 HU m2 m4); [exact HM2 | exact F4 | lia | lia | lia]).
    xfer K4 B2' C2. xfer K4 B8' C8. xfer K4 B9' C9. xfer K4 B18' C18. xfer K4 B19' C19. xfer K4 B20' C20.
    xfer K4 B21' C21. xfer K4 B22' C22. xfer K4 B23 C23. xfer K4 B26' C26. xfer K4 B27' C27.
    assert (S5 : exists r, msteps USEGS (mkst r4 (0x14384%bv : word) m4 rom) (mkst r (0x14e24 : word) m4 rom)
      /\ getr r 1 = (0x143a4%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r4 r).
    { eexists. split.
      - stepz F_14324 D_14324. rewrite (mod_small_32 CRC) by lia.
        stepb_ft F_14328 D_14328 ltac:(rwR; apply c_eq_refl).
        stepz F_1432c D_1432c. rewrite <- (mod32_land CRC), (mod_small_32 CRC) by lia.
        stepz F_14330 D_14330. rewrite <- (mod32_land CRC), (mod_small_32 CRC) by lia.
        stepz F_14334 D_14334. stepz F_14338 D_14338. stepz F_1433c D_1433c. stepz F_14340 D_14340.
        apply mst_refl.
      - unfold hk. post. }
    destruct S5 as (r5 & M5 & C1 & D2 & D10 & D11 & D12 & D22 & D23 & D8 & D9 & D19 & D20 & D21 & D26 & D27 & K5).
    destruct (u0_crc32_combine r5 m4 rom (0x143a4%bv : word) CRC CRC n C1 ltac:(retok) D10 D11 D12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (minv_img_ sp M0); exact HM4)) as (r6 & M6 & V6 & K6).
    set (X1 := crc32_combine CRC CRC n) in V6.
    assert (HX1 : 0 <= X1 < two32) by (subst X1; apply crc32_combine_range; lia).
    xfer K6 D2 E2. xfer K6 D8 E8. xfer K6 D9 E9. xfer K6 D19 E19. xfer K6 D20 E20.
    xfer K6 D21 E21. xfer K6 D22 E22. xfer K6 D23 E23. xfer K6 D26 E26. xfer K6 D27 E27.
    assert (S7 : exists r, msteps USEGS (mkst r6 (0x143a4%bv : word) m4 rom) (mkst r (0x14e24 : word) m4 rom)
      /\ getr r 1 = (0x143b8%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 X1
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r6 r).
    { eexists. split.
      - stepz F_14344 D_14344. stepz F_14348 D_14348. stepz F_1434c D_1434c. stepz F_14350 D_14350.
        stepz F_14354 D_14354. apply mst_refl.
      - unfold hk. post. }
    destruct S7 as (r7 & M7 & E1 & F2' & F10 & F11 & F12 & F22 & F23 & F24 & F8 & F9 & F19 & F20 & F21 & F26 & F27 & K7).
    destruct (u0_crc32_combine r7 m4 rom (0x143b8%bv : word) CRC CRC n E1 ltac:(retok) F10 F11 F12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (minv_img_ sp M0); exact HM4)) as (r8 & M8 & V8 & K8).
    fold X1 in V8.
    xfer K8 F2' G2. xfer K8 F8 G8. xfer K8 F9 G9. xfer K8 F19 G19. xfer K8 F20 G20.
    xfer K8 F21 G21. xfer K8 F22 G22. xfer K8 F23 G23. xfer K8 F24 G24. xfer K8 F26 G26. xfer K8 F27 G27.
    assert (S9 : exists r, msteps USEGS (mkst r8 (0x143b8%bv : word) m4 rom) (mkst r (0x14cf0 : word) m4 rom)
      /\ getr r 1 = (0x143c4%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 n
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r8 r).
    { eexists. split.
      - stepb_ft F_14358 D_14358 ltac:(rwR; apply c_eq_refl).
        stepz F_1435c D_1435c. stepz F_14360 D_14360. apply mst_refl.
      - unfold hk. post. }
    destruct S9 as (r9 & M9 & G1 & H2' & H10 & H22 & H23 & H8 & H9 & H19 & H20 & H21 & H26 & H27 & K9).
    destruct (u0_crc32_combine_gen r9 m4 rom (0x143c4%bv : word) n G1 ltac:(retok) H10 ltac:(lia)
                ltac:(apply (minv_img_ sp M0); exact HM4)) as (r10 & M10 & V10 & K10).
    set (OP2 := crc32_combine_gen n) in V10.
    assert (HOP2 : 0 <= OP2 < two32) by (subst OP2; apply crc32_combine_gen_range).
    assert (HOP2nz : OP2 mod two32 <> 0) by (subst OP2; apply crc32_combine_gen_nz; lia).
    xfer K10 H2' I2. xfer K10 H8 I8. xfer K10 H9 I9. xfer K10 H19 I19. xfer K10 H20 I20.
    xfer K10 H21 I21. xfer K10 H22 I22. xfer K10 H23 I23. xfer K10 H26 I26. xfer K10 H27 I27.
    assert (S11 : exists r, msteps USEGS (mkst r10 (0x143c4%bv : word) m4 rom) (mkst r (0x14db0 : word) m4 rom)
      /\ getr r 1 = (0x143d8%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r10 r).
    { eexists. split.
      - stepz F_14364 D_14364. rewrite <- (mod32_land OP2), (mod_small_32 OP2) by lia.
        stepz F_14368 D_14368. stepz F_1436c D_1436c. stepz F_14370 D_14370. stepz F_14374 D_14374.
        apply mst_refl.
      - unfold hk. post. }
    destruct S11 as (r11 & M11 & I1 & J2 & J10 & J11 & J12 & J22 & J23 & J24 & J8 & J9 & J19 & J20 & J21 & J26 & J27 & K11).
    destruct (u0_crc32_combine_op r11 m4 rom (0x143d8%bv : word) CRC CRC OP2 I1 ltac:(retok) J10 J11 J12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(exact HOP2nz)) as (r12 & M12 & V12 & K12).
    set (Y := crc32_combine_op CRC CRC OP2) in V12.
    assert (HY : 0 <= Y < two32) by (subst Y; apply crc32_combine_op_range; lia).
    xfer K12 J2 L2. xfer K12 J8 L8. xfer K12 J9 L9. xfer K12 J19 L19. xfer K12 J20 L20.
    xfer K12 J21 L21. xfer K12 J22 L22. xfer K12 J23 L23. xfer K12 J24 L24. xfer K12 J26 L26. xfer K12 J27 L27.
    assert (S13 : exists r, msteps USEGS (mkst r12 (0x143d8%bv : word) m4 rom) (mkst r (0x14db0 : word) m4 rom)
      /\ getr r 1 = (0x143ec%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2 /\ getr r 25 = Z_to_bv 64 Y
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r12 r).
    { eexists. split.
      - stepz F_14378 D_14378. stepz F_1437c D_1437c. stepz F_14380 D_14380. stepz F_14384 D_14384.
        stepz F_14388 D_14388. apply mst_refl.
      - unfold hk. post. }
    destruct S13 as (r13 & M13 & L1 & N2 & N10 & N11 & N12 & N22 & N23 & N24 & N25 & N8 & N9 & N19 & N20 & N21 & N26 & N27 & K13).
    destruct (u0_crc32_combine_op r13 m4 rom (0x143ec%bv : word) CRC CRC OP2 L1 ltac:(retok) N10 N11 N12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(exact HOP2nz)) as (r14 & M14 & V14 & K14).
    fold Y in V14.
    xfer K14 N2 O2. xfer K14 N8 O8. xfer K14 N9 O9. xfer K14 N19 O19. xfer K14 N20 O20.
    xfer K14 N21 O21. xfer K14 N22 O22. xfer K14 N23 O23. xfer K14 N24 O24. xfer K14 N25 O25. xfer K14 N26 O26. xfer K14 N27 O27.
    assert (S15 : exists r, msteps USEGS (mkst r14 (0x143ec%bv : word) m4 rom) (mkst r (0x14e24 : word) m4 rom)
      /\ getr r 1 = (0x14400%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 22 = Z_to_bv 64 CRC /\ getr r 23 = Z_to_bv 64 CRC /\ getr r 24 = Z_to_bv 64 OP2
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r14 r).
    { eexists. split.
      - stepb_ft F_1438c D_1438c ltac:(rwR; apply c_eq_refl).
        stepz F_14390 D_14390. stepz F_14394 D_14394. stepz F_14398 D_14398. stepz F_1439c D_1439c.
        apply mst_refl.
      - unfold hk. post. }
    destruct S15 as (r15 & M15 & O1 & P2 & P10 & P11 & P12 & P22 & P23 & P24 & P8 & P9 & P19 & P20 & P21 & P26 & P27 & K15).
    destruct (u0_crc32_combine r15 m4 rom (0x14400%bv : word) CRC CRC n O1 ltac:(retok) P10 P11 P12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (minv_img_ sp M0); exact HM4)) as (r16 & M16 & V16 & K16).
    fold X1 in V16.
    xfer K16 P2 Q2. xfer K16 P8 Q8. xfer K16 P9 Q9. xfer K16 P19 Q19. xfer K16 P20 Q20.
    xfer K16 P21 Q21. xfer K16 P22 Q22. xfer K16 P23 Q23. xfer K16 P24 Q24. xfer K16 P26 Q26. xfer K16 P27 Q27.
    assert (S17 : exists r, msteps USEGS (mkst r16 (0x14400%bv : word) m4 rom) (mkst r (0x14db0 : word) m4 rom)
      /\ getr r 1 = (0x14414%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 CRC /\ getr r 11 = Z_to_bv 64 CRC /\ getr r 12 = Z_to_bv 64 OP2
      /\ getr r 25 = Z_to_bv 64 X1
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r16 r).
    { eexists. split.
      - stepz F_143a0 D_143a0. stepz F_143a4 D_143a4. stepz F_143a8 D_143a8. stepz F_143ac D_143ac.
        stepz F_143b0 D_143b0. apply mst_refl.
      - unfold hk. post. }
    destruct S17 as (r17 & M17 & Q1 & U2 & U10 & U11 & U12 & U25 & U8 & U9 & U19 & U20 & U21 & U26 & U27 & K17).
    destruct (u0_crc32_combine_op r17 m4 rom (0x14414%bv : word) CRC CRC OP2 Q1 ltac:(retok) U10 U11 U12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(exact HOP2nz)) as (r18 & M18 & V18 & K18).
    fold Y in V18.
    assert (E5 : X1 = Y) by (subst X1 Y OP2; apply harness_assert5; reflexivity).
    xfer K18 U2 W2. xfer K18 U8 W8. xfer K18 U9 W9. xfer K18 U19 W19. xfer K18 U20 W20.
    xfer K18 U21 W21. xfer K18 U25 W25. xfer K18 U26 W26. xfer K18 U27 W27.
    assert (S19 : exists r, msteps USEGS (mkst r18 (0x14414%bv : word) m4 rom) (mkst r (0x14418 : word) m4 rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv
      /\ getr r 21 = Z_to_bv 64 T /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX
      /\ lkeeps hk r18 r).
    { eexists. split.
      - stepb_ft F_143b4 D_143b4 ltac:(rwR; rewrite E5; apply c_eq_refl). apply mst_refl.
      - unfold hk. post. }
    destruct S19 as (r19 & M19 & X2 & X8 & X9 & X19 & X20 & X21 & X26 & X27 & K19).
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
    subst NX. repeat split; assumption.
  Qed.
End PHASE2.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzzC.

Module S0UFuzz_adlc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  S0UFuzzBase S0UFuzz_code S0UFuzzIface.
Import asan_agrees_alloc_forced_only.FuzzMem.
Import LiaFast.
Import CkTables CkModel CkMathAdler.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition NEGB : Z := 18446744073709486095.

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
    exists r, msteps USEGS (mkst regs (0x15468 : word) m rom) (mkst r (0x154a8 : word) m rom)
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
    - stepb_ft F_153bc D_153bc ltac:(rwR; apply zc_lts_0_false; lia).
      stepz F_153c0 D_153c0. fix_auipc. stepz F_153c4 D_153c4. stepz F_153c8 D_153c8.
      stepz F_153cc D_153cc. stepz F_153d0 D_153d0. stepz F_153d4 D_153d4.
      chain_step;
      [ reflexivity
      | eapply step_ld with (v := Z_to_bv 64 AMAGIC);
        [ exact F_153d8 | reflexivity | exact D_153d8
        | gres; imm_norm; rewrite zv_addi; addr_fold; apply rd_amag; exact Himg
        | apply amag_bs_v ]
      | step_simpl; gres ].
      stepz F_153dc D_153dc. stepz F_153e0 D_153e0. stepz F_153e4 D_153e4. stepz F_153e8 D_153e8.
      stepz F_153ec D_153ec. stepz F_153f0 D_153f0. stepz F_153f4 D_153f4.
      stepi F_153f8 D_153f8; znorm. zval (n * AMAGIC / two64) ltac:(apply zv_mulhu; lia).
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
      exists r, msteps USEGS (mkst regs (0x154a8 : word) m rom) (mkst r (0x15500 : word) m rom)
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
      - stepz F_153fc D_153fc.
        stepi F_15400 D_15400; znorm. zval (Z.shiftr (n - q0 n) 1) ltac:(apply zv_srli; lia).
        stepz F_15404 D_15404. change (Z.shiftr (n - q0 n) 1 + q0 n) with (tq n).
        stepz F_15408 D_15408. stepz F_1540c D_1540c. stepz F_15410 D_15410. stepz F_15414 D_15414.
        stepz F_15418 D_15418.
        stepi F_1541c D_1541c; znorm. zval (Z.shiftr (tq n) 15) ltac:(apply zv_srli; lia).
        change (Z.shiftr (tq n) 15) with (qq n).
        stepz F_15420 D_15420. stepz F_15424 D_15424. change (n - qq n * 65521) with (rem n).
        stepz F_15428 D_15428. change (rem n * lo1 av1) with (pr av1 n).
        stepz F_1542c D_1542c. stepz F_15430 D_15430.
        stepi F_15434 D_15434; znorm. zval (Z.shiftr (pr av1 n * 2147975281) 47) ltac:(apply zv_srli; lia).
        change (Z.shiftr (pr av1 n * 2147975281) 47) with (q2 av1 n).
        stepz F_15438 D_15438. stepz F_1543c D_1543c.
        change (pr av1 n - q2 av1 n * 65521) with (s2m av1 n).
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)), sx32_small by lia; reflexivity).
        stepz F_15440 D_15440. stepz F_15444 D_15444.
        zval (s2m av1 n) ltac:(rewrite (mod_small_32 (s2m av1 n)) by lia; reflexivity).
        stepz F_15448 D_15448. stepz F_1544c D_1544c. stepz F_15450 D_15450.
        apply mst_refl.
      - unfold S1, S2, NEGB. post.
    Qed.

    Lemma adlc_C : forall regs (S1v : Z),
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 S1v -> getr regs 12 = Z_to_bv 64 NEGB ->
      65520 <= S1v < two32 ->
      exists r, msteps USEGS (mkst regs (0x15500 : word) m rom) (mkst r (0x1551c : word) m rom)
        /\ getr r 13 = Z_to_bv 64 (if 65520 <? S1v then S1v - 65521 else S1v)
        /\ getr r 10 = Z_to_bv 64 65520 /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 11 = getr regs 11 /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
      intros regs S1v R10 R13 R12 HS1.
      destruct (Z.ltb_spec 65520 S1v).
      - eexists. split; [|split].
        + stepb_tk F_15454 D_15454 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_1546c D_1546c.
          apply mst_refl.
        + gres. unfold NEGB. apply zv_add_wrap. reflexivity.
        + post.
      - eexists. split; [|split].
        + stepb_ft F_15454 D_15454 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_15458 D_15458. stepz F_1545c D_1545c.
          apply mst_refl.
        + gres. f_equal. lia.
        + post.
    Qed.

    Lemma adlc_D : forall regs (C1 S2v : Z),
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 C1 -> getr regs 11 = Z_to_bv 64 S2v ->
      getr regs 12 = Z_to_bv 64 NEGB ->
      0 <= C1 < two32 -> 0 <= S2v < two32 ->
      exists r, msteps USEGS (mkst regs (0x1551c : word) m rom) (mkst r retw m rom)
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
      - stepi F_15470 D_15470; znorm. zval (if 65520 <? C1 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_15474 D_15474. stepz F_15478 D_15478. stepz F_1547c D_1547c.
        stepz F_15480 D_15480. zval F1 ltac:(rewrite HF1d; apply csel_lemma; reflexivity).
        stepz F_15484 D_15484. stepz F_15488 D_15488. stepz F_1548c D_1548c.
        stepi F_15490 D_15490; znorm. zval (if 131041 <? S2v then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_15494 D_15494. stepz F_15498 D_15498. stepz F_1549c D_1549c.
        stepz F_154a0 D_154a0. zval C2 ltac:(rewrite HC2d; apply csel_lemma; reflexivity).
        stepi F_154a4 D_154a4; znorm. zval (if 65520 <? C2 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_154a8 D_154a8. stepz F_154ac D_154ac. stepz F_154b0 D_154b0. stepz F_154b4 D_154b4.
        stepz F_154b8 D_154b8.
        zval (F2 * 2 ^ 16) ltac:(rewrite (csel_lemma _ _ _ (65521 * 2 ^ 16)) by reflexivity;
                                 rewrite HF2d; destruct (65520 <? C2); f_equal; lia).
        stepz F_154bc D_154bc.
        stepret F_154c0 D_154c0 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      - gres. reflexivity.
      - solve_cs.
    Qed.

    Theorem adlc_run : forall regs,
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 av1 -> getr regs 11 = Z_to_bv 64 av2 -> getr regs 12 = Z_to_bv 64 n ->
      exists r, msteps USEGS (mkst regs (0x15468 : word) m rom) (mkst r retw m rom)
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

Theorem u0_adler32_combine : U0_adler32_combine_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @len2; @Hret; @Ha1; @Ha2; @Hn; @Himg]).
  intros regs m rom retw a1 a2 len2 R1 Hret R10 R11 R12 Ha1 Ha2 Hn Himg.
  exact (adlc_run m rom retw Hret Himg a1 a2 len2 Ha1 Ha2 Hn regs R1 R10 R11 R12).
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_adlc.

Module S0UFuzz_adlerA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzAdlerLib.
Import LiaFast.
Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 byte_at.

Definition ULD : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 21; 26; 27; 28; 29; 30; 31]%bv.
Definition ULB : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
Definition ULS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition ULT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition ULM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition ULR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition ULE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 26; 27; 28; 29; 30; 31]%bv.
Definition ULH : list reg := ULR.

Definition NEG (k : Z) : Z := 18446744073709551616 - k.

Definition CK16 (regs : bvmap 5 word) : Prop :=
  getr regs 10 = Z_to_bv 64 (NEG 1) /\ getr regs 15 = Z_to_bv 64 (NEG 3) /\ getr regs 16 = Z_to_bv 64 (NEG 4)
  /\ getr regs 17 = Z_to_bv 64 (NEG 5) /\ getr regs 5 = Z_to_bv 64 (NEG 6) /\ getr regs 6 = Z_to_bv 64 (NEG 7)
  /\ getr regs 7 = Z_to_bv 64 (NEG 8) /\ getr regs 28 = Z_to_bv 64 (NEG 9) /\ getr regs 29 = Z_to_bv 64 (NEG 10)
  /\ getr regs 30 = Z_to_bv 64 (NEG 11) /\ getr regs 31 = Z_to_bv 64 (NEG 12) /\ getr regs 8 = Z_to_bv 64 (NEG 13)
  /\ getr regs 9 = Z_to_bv 64 (NEG 14) /\ getr regs 18 = Z_to_bv 64 (NEG 15) /\ getr regs 19 = Z_to_bv 64 (NEG 16)
  /\ getr regs 20 = Z_to_bv 64 (NEG 17).

Definition CKR : list reg := [10; 15; 16; 17; 5; 6; 7; 28; 29; 30; 31; 8; 9; 18; 19; 20]%bv.

Lemma CK16_kept : forall l r1 r2, CK16 r1 -> lkeeps l r1 r2 -> incl CKR l -> CK16 r2.
Proof using . ltac2:(PinC.pin_clear []).
  intros l r1 r2 H K Hi. unfold CK16 in *.
  repeat match goal with |- _ /\ _ => split end;
  (rewrite (K _) by (apply Hi; cbv; (first [solve [liafast_keep_section; tauto] | tauto]))); (first [solve [liafast_keep_section; tauto] | tauto]).
Qed.

Lemma ucnt_S : forall k : nat, (1 <= k <= 400)%nat ->
  sx32 ((two64 - Z.of_nat (S k) + 1) mod two32) = two64 - Z.of_nat k.
Proof using . ltac2:(PinC.pin_clear []).
  intros k Hk. unfold sx32.
  replace (two64 - Z.of_nat (S k) + 1) with ((two32 - Z.of_nat k) + 4294967295 * two32) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia.
  destruct (Z.ltb_spec (two32 - Z.of_nat k) 2147483648); lia.
Qed.
Lemma ucnt_O : sx32 ((two64 - Z.of_nat 1 + 1) mod two32) = 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Section UADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof using m adr0 len0 Hrd. ltac2:(PinC.pin_clear [@m; @adr0; @len0; @Hrd]).
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v USEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof using m. ltac2:(PinC.pin_clear [@m]). intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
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
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof using . ltac2:(PinC.pin_clear []). rewrite AMAGIC_val. lia. Qed.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].


  Lemma ua1_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs (0x14f64 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ lkeeps ULH regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    intros regs a R10 R11 R12 Ha Hl Hadr.
    destruct (rd1 adr0 ltac:(lia)) as (b0 & Hb0 & Eb0).
    pose proof (BA_range adr0) as Hb. pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split; [|split].
    - stepz F_14eb8 D_14eb8. rewrite (hi16_machine a) by lia.
      stepz F_14ebc D_14ebc.
      stepz F_14ec0 D_14ec0.
      stepi F_14ec4 D_14ec4; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_ft F_14ec8 D_14ec8 ltac:(condZ).
      stepb_ft F_14ecc D_14ecc ltac:(condZ).
      lbu_pl F_14ed0 D_14ed0 Hb0 Eb0.
      stepz F_14ed4 D_14ed4. stepz F_14ed8 D_14ed8. stepz F_14edc D_14edc. stepz F_14ee0 D_14ee0.
      stepz F_14ee4 D_14ee4.
      stepi F_14ee8 D_14ee8; znorm. rewrite (zv_sltu 65520 (lo16 a + BA adr0)) by lia.
      stepz F_14eec D_14eec.
      stepz F_14ef0 D_14ef0. rewrite land_negflag.
      stepz F_14ef4 D_14ef4.
      stepz F_14ef8 D_14ef8. rewrite (csub_machine (lo16 a + BA adr0)) by (lia || reflexivity).
      stepz F_14efc D_14efc.
      (* the premise of csub_nonneg is proved by lia in the specialize *)
      pose proof (csub_nonneg (lo16 a + BA adr0)) as Hc1. specialize (Hc1 ltac:(lia)).
      stepi F_14f00 D_14f00; znorm. rewrite (zv_sltu 65520 (csub (lo16 a + BA adr0) + hi16 a)) by lia.
      stepz F_14f04 D_14f04.
      stepz F_14f08 D_14f08.
      stepz F_14f0c D_14f0c.
      stepz F_14f10 D_14f10. rewrite land_negflag.
      stepz F_14f14 D_14f14. rewrite (csub16_machine (csub (lo16 a + BA adr0) + hi16 a)) by (lia || reflexivity).
      stepz F_14f18 D_14f18.
      stepz F_14f1c D_14f1c.
      apply mst_refl.
    - gres. rewrite <- (adler_len1_path a (BA adr0)) by lia. cbv zeta.
      rewrite <- !csub_sltu, <- csub_sltu_shift16. reflexivity.
    - solve_ka.
  Qed.

  Lemma uhalves_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    0 <= a < two64 -> 0 <= len0 -> len0 <> 1 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs (0x14f64 : word) m rom) (mkst r (0x14fd0 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a) /\ getr r 10 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
      /\ lkeeps ULH regs r.
  Proof using fx m rom adr0 len0 Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hnw; @Ha0]).
    intros regs a R10 R11 R12 Ha Hl H1 Hadr.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split.
    - stepz F_14eb8 D_14eb8. rewrite (hi16_machine a) by lia.
      stepz F_14ebc D_14ebc.
      stepz F_14ec0 D_14ec0.
      stepi F_14ec4 D_14ec4; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_14ec8 D_14ec8 ltac:(condZ).
      stepb_ft F_14f20 D_14f20 ltac:(condZ).
      apply mst_refl.
    - post.
  Qed.


  Ltac ck16 H := pose proof H as CK; unfold CK16 in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  Lemma ud16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 11 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs (0x15294 : word) m rom) (mkst r (0x152d4 : word) m rom)
      /\ r = regs.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs p HCK R11 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_151e8 D_151e8 ltac:(condZ). stepb_ft F_151ec D_151ec ltac:(condZ).
    stepb_ft F_151f0 D_151f0 ltac:(condZ). stepb_ft F_151f4 D_151f4 ltac:(condZ).
    stepb_ft F_151f8 D_151f8 ltac:(condZ). stepb_ft F_151fc D_151fc ltac:(condZ).
    stepb_ft F_15200 D_15200 ltac:(condZ). stepb_ft F_15204 D_15204 ltac:(condZ).
    stepb_ft F_15208 D_15208 ltac:(condZ). stepb_ft F_1520c D_1520c ltac:(condZ).
    stepb_ft F_15210 D_15210 ltac:(condZ). stepb_ft F_15214 D_15214 ltac:(condZ).
    stepb_ft F_15218 D_15218 ltac:(condZ). stepb_ft F_1521c D_1521c ltac:(condZ).
    stepb_ft F_15220 D_15220 ltac:(condZ). stepb_ft F_15224 D_15224 ltac:(condZ).
    apply mst_refl.
  Qed.

  Lemma ub16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 26 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs (0x150f4 : word) m rom) (mkst r (0x15134 : word) m rom)
      /\ r = regs.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs p HCK R26 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_15048 D_15048 ltac:(condZ). stepb_ft F_1504c D_1504c ltac:(condZ).
    stepb_ft F_15050 D_15050 ltac:(condZ). stepb_ft F_15054 D_15054 ltac:(condZ).
    stepb_ft F_15058 D_15058 ltac:(condZ). stepb_ft F_1505c D_1505c ltac:(condZ).
    stepb_ft F_15060 D_15060 ltac:(condZ). stepb_ft F_15064 D_15064 ltac:(condZ).
    stepb_ft F_15068 D_15068 ltac:(condZ). stepb_ft F_1506c D_1506c ltac:(condZ).
    stepb_ft F_15070 D_15070 ltac:(condZ). stepb_ft F_15074 D_15074 ltac:(condZ).
    stepb_ft F_15078 D_15078 ltac:(condZ). stepb_ft F_1507c D_1507c ltac:(condZ).
    stepb_ft F_15080 D_15080 ltac:(condZ). stepb_ft F_15084 D_15084 ltac:(condZ).
    apply mst_refl.
  Qed.


  Lemma ud16_seg0 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x152d4 : word) m rom) (mkst r (0x15314 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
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
    - lbu_pl F_15228 D_15228 Hb0 Eb0.
      lbu_pl F_1522c D_1522c Hb1 Eb1.
      lbu_pl F_15230 D_15230 Hb2 Eb2.
      lbu_pl F_15234 D_15234 Hb3 Eb3.
      stepz F_15238 D_15238.
      stepz F_1523c D_1523c.
      stepz F_15240 D_15240.
      stepz F_15244 D_15244.
      stepz F_15248 D_15248.
      stepz F_1524c D_1524c.
      stepz F_15250 D_15250.
      lbu_pl F_15254 D_15254 Hb4 Eb4.
      lbu_pl F_15258 D_15258 Hb5 Eb5.
      lbu_pl F_1525c D_1525c Hb6 Eb6.
      lbu_pl F_15260 D_15260 Hb7 Eb7.
      stepz F_15264 D_15264.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg1 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15314 : word) m rom) (mkst r (0x15344 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_15268 D_15268.
      stepz F_1526c D_1526c.
      stepz F_15270 D_15270.
      stepz F_15274 D_15274.
      stepz F_15278 D_15278.
      stepz F_1527c D_1527c.
      stepz F_15280 D_15280.
      lbu_pl F_15284 D_15284 Hb8 Eb8.
      lbu_pl F_15288 D_15288 Hb9 Eb9.
      lbu_pl F_1528c D_1528c Hb10 Eb10.
      lbu_pl F_15290 D_15290 Hb11 Eb11.
      stepz F_15294 D_15294.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg2 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15344 : word) m rom) (mkst r (0x15374 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_15298 D_15298.
      stepz F_1529c D_1529c.
      stepz F_152a0 D_152a0.
      stepz F_152a4 D_152a4.
      stepz F_152a8 D_152a8.
      stepz F_152ac D_152ac.
      stepz F_152b0 D_152b0.
      lbu_pl F_152b4 D_152b4 Hb12 Eb12.
      lbu_pl F_152b8 D_152b8 Hb13 Eb13.
      lbu_pl F_152bc D_152bc Hb14 Eb14.
      lbu_pl F_152c0 D_152c0 Hb15 Eb15.
      stepz F_152c4 D_152c4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg3 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15374 : word) m rom) (mkst r (0x153a0 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof using fx m rom adr0 len0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0]).
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    eexists. split.
    - stepz F_152c8 D_152c8.
      stepz F_152cc D_152cc.
      stepz F_152d0 D_152d0.
      stepz F_152d4 D_152d4.
      stepz F_152d8 D_152d8.
      stepz F_152dc D_152dc.
      stepz F_152e0 D_152e0.
      stepz F_152e4 D_152e4.
      stepz F_152e8 D_152e8.
      stepz F_152ec D_152ec.
      stepz F_152f0 D_152f0.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg0 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15134 : word) m rom) (mkst r (0x15174 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p cnt RC R14 R13 RK Hp1 Hp2.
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
    - lbu_pl F_15088 D_15088 Hb0 Eb0.
      lbu_pl F_1508c D_1508c Hb1 Eb1.
      lbu_pl F_15090 D_15090 Hb2 Eb2.
      lbu_pl F_15094 D_15094 Hb3 Eb3.
      stepz F_15098 D_15098.
      stepz F_1509c D_1509c.
      stepz F_150a0 D_150a0.
      stepz F_150a4 D_150a4.
      stepz F_150a8 D_150a8.
      stepz F_150ac D_150ac.
      stepz F_150b0 D_150b0.
      lbu_pl F_150b4 D_150b4 Hb4 Eb4.
      lbu_pl F_150b8 D_150b8 Hb5 Eb5.
      lbu_pl F_150bc D_150bc Hb6 Eb6.
      lbu_pl F_150c0 D_150c0 Hb7 Eb7.
      stepz F_150c4 D_150c4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg1 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15174 : word) m rom) (mkst r (0x151a4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_150c8 D_150c8.
      stepz F_150cc D_150cc.
      stepz F_150d0 D_150d0.
      stepz F_150d4 D_150d4.
      stepz F_150d8 D_150d8.
      stepz F_150dc D_150dc.
      stepz F_150e0 D_150e0.
      lbu_pl F_150e4 D_150e4 Hb8 Eb8.
      lbu_pl F_150e8 D_150e8 Hb9 Eb9.
      lbu_pl F_150ec D_150ec Hb10 Eb10.
      lbu_pl F_150f0 D_150f0 Hb11 Eb11.
      stepz F_150f4 D_150f4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg2 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x151a4 : word) m rom) (mkst r (0x151d4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0 Hrd. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd]).
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_150f8 D_150f8.
      stepz F_150fc D_150fc.
      stepz F_15100 D_15100.
      stepz F_15104 D_15104.
      stepz F_15108 D_15108.
      stepz F_1510c D_1510c.
      stepz F_15110 D_15110.
      lbu_pl F_15114 D_15114 Hb12 Eb12.
      lbu_pl F_15118 D_15118 Hb13 Eb13.
      lbu_pl F_1511c D_1511c Hb14 Eb14.
      lbu_pl F_15120 D_15120 Hb15 Eb15.
      stepz F_15124 D_15124.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg3 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x151d4 : word) m rom) (mkst r (0x151fc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0]).
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    eexists. split.
    - stepz F_15128 D_15128.
      stepz F_1512c D_1512c.
      stepz F_15130 D_15130.
      stepz F_15134 D_15134.
      stepz F_15138 D_15138.
      stepz F_1513c D_1513c.
      stepz F_15140 D_15140.
      stepz F_15144 D_15144.
      stepz F_15148 D_15148.
      stepz F_1514c D_1514c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.




  Lemma CKR_ULD : incl CKR ULD. Proof using . ltac2:(PinC.pin_clear []). incl_dec. Qed.
  Lemma CKR_ULB : incl CKR ULB. Proof using . ltac2:(PinC.pin_clear []). incl_dec. Qed.

  Lemma ud16_body : forall regs (A B p c : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15294 : word) m rom) (mkst r (0x153a0 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    intros regs A B p c HCK RC R14 R13 RN Hp1 Hp2.
    destruct (ud16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ud16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ud16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ud16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ud16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & S4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma ub16_body : forall regs (A B p cnt : Z),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x150f4 : word) m rom) (mkst r (0x151fc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    intros regs A B p cnt HCK RC R14 R13 RK Hp1 Hp2.
    destruct (ub16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ub16_seg0 regs A B p cnt RC R14 R13 RK Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ub16_seg1 r1 _ _ p cnt C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ub16_seg2 r2 _ _ p cnt C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ub16_seg3 r3 _ _ p cnt C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma ud16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 21 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x15294 : word) m rom) (mkst r (0x153a4 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 22 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 21 = Z_to_bv 64 15
      /\ lkeeps ULD regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n rest HCK RC R14 R13 RN R21 Hrest Hq Hfit.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_152f4 D_152f4 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite S1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E21.
      + solve_ka.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      pose proof (CK16_kept ULD regs r1 HCK K1 CKR_ULD) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest HCK1 C1 A1 B1 N1 E21 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & S2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_152f4 D_152f4 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + rewrite S2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma ub16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 27 = Z_to_bv 64 (two64 - Z.of_nat (S k)) ->
    (S k <= 347)%nat ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x150f4 : word) m rom) (mkst r (0x15200 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 26 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps ULB regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n HCK RC R14 R13 RK Hk Hq Hfit.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite ucnt_O in N1.
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_15150 D_15150 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite (ucnt_S (S k)) in N1 by lia.
      pose proof (CK16_kept ULB regs r1 HCK K1 CKR_ULB) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      destruct (IH r1 ab q (n + 16)%nat HCK1 C1 A1 B1 N1 ltac:(lia) Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_15150 D_15150 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.


  Lemma usb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 12 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 10 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14ff8 : word) m rom) (mkst r (0x15014 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULS regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n R12 R11 R10 R14 R13 Hq Hfit; unfold NEG in R12.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_14f4c D_14f4c ltac:(condZ).
        lbu_pl F_14f50 D_14f50 Hb0 Eb0.
        stepz F_14f54 D_14f54. stepz F_14f58 D_14f58. stepz F_14f5c D_14f5c. stepz F_14f60 D_14f60.
        stepb_ft F_14f64 D_14f64 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r (0x14ff8 : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 10 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULS regs r)).
      { eexists. split.
        - stepb_ft F_14f4c D_14f4c ltac:(condZ).
          lbu_pl F_14f50 D_14f50 Hb0 Eb0.
          stepz F_14f54 D_14f54. stepz F_14f58 D_14f58. stepz F_14f5c D_14f5c. stepz F_14f60 D_14f60.
          stepb_tk F_14f64 D_14f64 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S12 S11 S10 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma utb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 10 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x153b0 : word) m rom) (mkst r (0x153cc : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULT regs r.
  Proof using fx m rom adr0 len0 Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hrd; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs ab q n R10 R11 R12 R14 R13 Hq Hfit; unfold NEG in R10.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_15304 D_15304 ltac:(condZ).
        lbu_pl F_15308 D_15308 Hb0 Eb0.
        stepz F_1530c D_1530c. stepz F_15310 D_15310. stepz F_15314 D_15314. stepz F_15318 D_15318.
        stepb_ft F_1531c D_1531c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r (0x153b0 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULT regs r)).
      { eexists. split.
        - stepb_ft F_15304 D_15304 ltac:(condZ).
          lbu_pl F_15308 D_15308 Hb0 Eb0.
          stepz F_1530c D_1530c. stepz F_15310 D_15310. stepz F_15314 D_15314. stepz F_15318 D_15318.
          stepb_tk F_1531c D_1531c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S10 S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.


  Lemma usmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs (0x15014 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps ULM regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_14f68 D_14f68. stepz F_14f6c D_14f6c. step_auipc F_14f70 D_14f70. stepz F_14f74 D_14f74.
      stepz F_14f78 D_14f78.
      ld_amag F_14f7c D_14f7c.
      stepi F_14f80 D_14f80; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_14f84 D_14f84.
      stepz F_14f88 D_14f88. rewrite land_negflag.
      stepz F_14f8c D_14f8c. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_14f90 D_14f90 B.
      stepz F_14f94 D_14f94.
      srli_z F_14f98 D_14f98 (B - amag_t B).
      stepz F_14f9c D_14f9c.
      srli_z F_14fa0 D_14fa0 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_14fa4 D_14fa4.
      stepz F_14fa8 D_14fa8.
      stepz F_14fac D_14fac. rewrite (amag_mod B HB).
      stepz F_14fb0 D_14fb0.
      stepz F_14fb4 D_14fb4.
      stepz F_14fb8 D_14fb8.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma utmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs (0x153cc : word) m rom) (mkst r (0x15414 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps ULR regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - step_auipc F_15320 D_15320.
      ld_amag F_15324 D_15324.
      mulhu_z F_15328 D_15328 A.
      mulhu_z F_1532c D_1532c B.
      stepz F_15330 D_15330.
      srli_z F_15334 D_15334 (A - amag_t A).
      stepz F_15338 D_15338.
      stepz F_1533c D_1533c.
      srli_z F_15340 D_15340 (B - amag_t B).
      stepz F_15344 D_15344.
      stepz F_15348 D_15348. stepz F_1534c D_1534c.
      srli_z F_15350 D_15350 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_15354 D_15354 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_15358 D_15358. stepz F_1535c D_1535c.
      stepz F_15360 D_15360. rewrite (amag_mod A HA).
      stepz F_15364 D_15364. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma ucomb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs (0x15414 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps ULR regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_15368 D_15368. stepz F_1536c D_1536c. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma ubmod_run : forall regs (A B rem : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 23 = Z_to_bv 64 4223091239536077 -> getr regs 24 = Z_to_bv 64 65521 ->
    getr regs 12 = Z_to_bv 64 rem ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps USEGS (mkst regs (0x15200 : word) m rom) (mkst r (0x15240 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 21 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 22 = Z_to_bv 64 346
      /\ lkeeps ULE regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs A B rem R14 R13 R23 R24 R12 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split]]]].
    - mulhu_z F_15154 D_15154 A.
      mulhu_z F_15158 D_15158 B.
      stepz F_1515c D_1515c.
      srli_z F_15160 D_15160 (A - amag_t A).
      stepz F_15164 D_15164.
      stepz F_15168 D_15168.
      srli_z F_1516c D_1516c (B - amag_t B).
      stepz F_15170 D_15170.
      srli_z F_15174 D_15174 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_15178 D_15178.
      stepz F_1517c D_1517c. rewrite (amag_mod A HA).
      srli_z F_15180 D_15180 rem.
      srli_z F_15184 D_15184 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_15188 D_15188.
      stepz F_1518c D_1518c. rewrite (amag_mod B HB).
      stepz F_15190 D_15190.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End UADL.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_adlerA.

Module S0UFuzz_adlerB.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzAdlerLib S0UFuzz_adlerA.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold adler_blocks csub lo16 hi16 byte_at.

Definition UKP : list reg := [2; 3; 4]%bv.
Definition ULK : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
Definition UCK : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 22; 23; 24; 25; 26; 27]%bv.
Definition ULH1 : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 24; 25; 26; 27]%bv.
Definition AMAGICv : Z := 4223091239536077.
Definition NEG5552 : Z := 18446744073709546064.

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

Lemma zv_not : forall a, 0 <= a < two64 -> Z_to_bv 64 (Z.lxor a (-1)) = Z_to_bv 64 (two64 - 1 - a).
Proof using . ltac2:(PinC.pin_clear [@Himg]).
  intros a Ha. apply zv_eq. rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- a)) with ((two64 - 1 - a) + (-1) * two64) by lia.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

Lemma CKR_ULE : incl CKR ULE. Proof using . ltac2:(PinC.pin_clear [@Himg]). incl_dec. Qed.
Lemma CKR_ULB' : incl CKR ULB. Proof using . ltac2:(PinC.pin_clear [@Himg]). incl_dec. Qed.

Section UADLB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BA := (byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).
  #[local] Abbreviation PL := (bytes_at USEGS m adr0 (Z.to_nat len0)).

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.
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
  Ltac ld_slot F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  Ltac kept K H r := rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H.
  Ltac ck16 H := pose proof H as CK; unfold CK16, NEG in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  Lemma lkeeps_UKP : forall l r1 r2, lkeeps l r1 r2 -> incl UKP l -> lkeeps UKP r1 r2.
  Proof using . ltac2:(PinC.pin_clear [@Himg]). intros l r1 r2 H Hi x Hx. apply H, Hi, Hx. Qed.
  Ltac toKP H := apply (lkeeps_UKP _ _ _ H); incl_dec.
  Ltac kp_chain := repeat match goal with
    | |- lkeeps UKP ?a ?a => apply lkeeps_refl
    | |- lkeeps UKP _ (regupd _ _ _) => solve_lkeeps
    | H : lkeeps _ ?a ?b |- lkeeps UKP ?a ?c =>
        first [ constr_eq b c; toKP H
              | apply (lkeeps_trans UKP a b c); [toKP H|] ] end.
  Ltac postK := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka | kp_chain ].


  Lemma uck_run : forall regs (p c A B : Z),
    getr regs 11 = Z_to_bv 64 p -> getr regs 12 = Z_to_bv 64 c ->
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs (0x15250 : word) m rom) (mkst r (0x15294 : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 15
      /\ getr r 11 = Z_to_bv 64 p /\ getr r 12 = Z_to_bv 64 c
      /\ getr r 14 = Z_to_bv 64 A /\ getr r 13 = Z_to_bv 64 B
      /\ lkeeps UCK regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs p c A B R11 R12 R14 R13.
    eexists. split.
    - stepz F_151a4 D_151a4. negz.
      stepz F_151a8 D_151a8. negz.
      stepz F_151ac D_151ac. negz.
      stepz F_151b0 D_151b0. negz.
      stepz F_151b4 D_151b4. negz.
      stepz F_151b8 D_151b8. negz.
      stepz F_151bc D_151bc. negz.
      stepz F_151c0 D_151c0. negz.
      stepz F_151c4 D_151c4. negz.
      stepz F_151c8 D_151c8. negz.
      stepz F_151cc D_151cc. negz.
      stepz F_151d0 D_151d0. negz.
      stepz F_151d4 D_151d4. negz.
      stepz F_151d8 D_151d8. negz.
      stepz F_151dc D_151dc. negz.
      stepz F_151e0 D_151e0. negz.
      stepz F_151e4 D_151e4.
      apply mst_refl.
    - unfold CK16, NEG. post.
  Qed.


  Section BLK.
    Variable spv : Z.
    Hypothesis Hspv : 0 <= spv /\ spv + 24 <= two64.
    Hypothesis Hs16 : rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)).
    Hypothesis Hs8 : rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)).

    Lemma ublk_loop : forall (c : nat) regs (i : nat) (ab : Z * Z) (rem : Z),
      CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
      getr regs 23 = Z_to_bv 64 AMAGICv -> getr regs 24 = Z_to_bv 64 65521 ->
      getr regs 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat i) -> getr regs 12 = Z_to_bv 64 rem ->
      getr regs 14 = Z_to_bv 64 (fst (adler_blocks i ab PL)) ->
      getr regs 13 = Z_to_bv 64 (snd (adler_blocks i ab PL)) ->
      0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 ->
      rem = len0 - 5552 * Z.of_nat i -> 5552 * Z.of_nat (S c) <= rem < 5552 * Z.of_nat (S c) + 5552 ->
      exists r, msteps USEGS (mkst regs (0x150dc : word) m rom) (mkst r (0x15244 : word) m rom)
        /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks (i + S c) ab PL))
        /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks (i + S c) ab PL))
        /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (i + S c))
        /\ getr r 12 = Z_to_bv 64 (rem - 5552 * Z.of_nat (S c))
        /\ lkeeps ULK regs r.
    Proof using fx m rom adr0 len0 Hrd Hnw Ha0 spv Hspv Hs16 Hs8. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0;
      @Hrd; @Hnw; @Ha0; @spv; @Hspv; @Hs16; @Hs8; @Himg]).
      induction c as [|c IH]; intros regs i ab rem HCK R2 R23 R24 R11 R12 R14 R13 Hab1 Hab2 Hrem Hc; ck16 HCK.
      -
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        eapply (runs_trans USEGS _ (fun r => mkst r (0x150f4 : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_15030 D_15030.
            ld_slot F_15034 D_15034 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_15038 D_15038.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_1503c D_1503c (Z_to_bv 64 5552 : word) Hs8.
            stepz F_15040 D_15040.
            stepz F_15044 D_15044. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (q + 5552)) by (rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S11).
        assert (Hsh : Z.shiftr (rem - 5552) 4 < 347).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (Hsh0 : 0 <= Z.shiftr (rem - 5552) 4) by (apply Z.shiftr_nonneg; lia).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_ft F_15194 D_15194 ltac:(condZ).
          apply mst_refl.
        + gres. rewrite A3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite B3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite E11. zbv.
        + gres. rewrite E12. zbv.
        + eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]).
      -
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        eapply (runs_trans USEGS _ (fun r => mkst r (0x150f4 : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_15030 D_15030.
            ld_slot F_15034 D_15034 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_15038 D_15038.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_1503c D_1503c (Z_to_bv 64 5552 : word) Hs8.
            stepz F_15040 D_15040.
            stepz F_15044 D_15044. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (K13 : lkeeps ULK regs r3).
        { eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]). }
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (S i))).
        { rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite S11. zbv. }
        assert (HCK3 : CK16 r3).
        { apply (CK16_kept ULE r2 r3); [| exact K3 | exact CKR_ULE].
          apply (CK16_kept ULB r1 r2); [exact HCK1 | exact K2 | exact CKR_ULB']. }
        assert (Hsh : 347 <= Z.shiftr (rem - 5552) 4).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
        assert (Hsh2 : Z.shiftr (rem - 5552) 4 < two64).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (A3' : getr r3 14 = Z_to_bv 64 (fst (adler_blocks (S i) ab PL))).
        { rewrite A3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        assert (B3' : getr r3 13 = Z_to_bv 64 (snd (adler_blocks (S i) ab PL))).
        { rewrite B3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        destruct (IH r3 (S i) ab (rem - 5552) HCK3
                    ltac:(kept K13 R2 (2%bv : reg)) ltac:(kept K13 R23 (23%bv : reg)) ltac:(kept K13 R24 (24%bv : reg))
                    E11 E12 A3' B3' Hab1 Hab2 ltac:(lia) ltac:(lia))
          as (r4 & M4 & A4 & B4 & C4 & T4 & K4).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_tk F_15194 D_15194 ltac:(condZ).
          exact M4.
        + rewrite A4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite B4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite C4. zbv.
        + rewrite T4. zbv.
        + eapply lkeeps_trans; [exact K13 | exact K4].
    Qed.
  End BLK.


  Lemma utail8_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 < rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs (0x153ac : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0]).
    intros regs ab q n rest R11 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    eapply (runs_trans USEGS _ (fun r => mkst r (0x153b0 : word) m rom)
             (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                       /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                       /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S (Z.to_nat (rest - 1))))
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_15300 D_15300. negz. apply mst_refl.
      - unfold NEG. post. }
    cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
    destruct (utb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (rest - 1)) r1 ab q n S10 S11 S12 S14 S13 Hq ltac:(lia))
      as (r2 & M2 & A2 & B2 & K2).
    pose proof (sums_range64' ab (BS q (n + S (Z.to_nat (rest - 1)))) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
    destruct (utmod_run m rom Himg r2 _ _ A2 B2 HA HB) as (r3 & M3 & A3 & B3 & K3).
    destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
    exists r4. split; [|split].
    - eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3 | exact M4].
    - rewrite V4. replace (n + Z.to_nat rest)%nat with (n + S (Z.to_nat (rest - 1)))%nat by lia. reflexivity.
    - kp_chain.
  Qed.

  Lemma utail_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 22 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs (0x153a4 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0]).
    intros regs ab q n rest R22 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    destruct (Z.eq_dec rest 0) as [-> | Hne].
    - pose proof (sums_range64' ab (BS q n) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
      eapply (runs_trans USEGS _ (fun r => mkst r (0x153cc : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_152f8 D_152f8.
          stepb_tk F_152fc D_152fc ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (utmod_run m rom Himg r1 _ _ S14 S13 HA HB) as (r3 & M3 & A3 & B3 & K3).
      destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      + eapply msteps_trans; [exact M3 | exact M4].
      + rewrite V4. replace (n + Z.to_nat 0)%nat with n by lia. reflexivity.
      + kp_chain.
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x153ac : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                         /\ getr r 12 = Z_to_bv 64 rest
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_152f8 D_152f8.
          stepb_ft F_152fc D_152fc ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (utail8_run r1 ab q n rest S11 S12 S14 S13 ltac:(lia) Hq Hfit Hab1 Hab2 Hn) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
  Qed.


  Lemma ushort_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 < 16 -> len0 <> 1 ->
    exists r, msteps USEGS (mkst regs (0x14fd0 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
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
      eapply (runs_trans USEGS _ (fun r => mkst r (0x15014 : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab PL))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab PL)) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_14f24 D_14f24.
          stepb_ft F_14f28 D_14f28 ltac:(condZ).
          stepb_tk F_14f2c D_14f2c ltac:(condZ).
          apply mst_refl.
        - rewrite Hz. change (Z.to_nat 0) with 0%nat. rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (usmod_run m rom Himg r1 _ _ S14 S13 ltac:(lia) HB) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x14ff8 : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                         /\ getr r 10 = Z_to_bv 64 (adr0 + Z.of_nat 0 + Z.of_nat (S (Z.to_nat (len0 - 1))))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_14f24 D_14f24.
          stepb_ft F_14f28 D_14f28 ltac:(condZ).
          stepb_ft F_14f2c D_14f2c ltac:(condZ).
          stepz F_14f30 D_14f30. rewrite (zv_not adr0) by lia.
          stepz F_14f34 D_14f34.
          stepb_ft F_14f38 D_14f38 ltac:(condZ).
          stepz F_14f3c D_14f3c.
          stepz F_14f40 D_14f40.
          stepz F_14f44 D_14f44.
          stepz F_14f48 D_14f48. negz.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. subst ab. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (usb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (len0 - 1)) r1 ab adr0 0 S12 S11 S10 S14 S13 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & K2).
      replace (0 + S (Z.to_nat (len0 - 1)))%nat with (Z.to_nat len0) in A2, B2 by lia.
      destruct (usmod_run m rom Himg r2 _ _ A2 B2 ltac:(lia) HB) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + exact V3.
      + kp_chain.
  Qed.

  Lemma umid_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    16 <= len0 < NMAX ->
    exists r, msteps USEGS (mkst regs (0x14fd0 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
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
    eapply (runs_trans USEGS _ (fun r => mkst r (0x15250 : word) m rom)
             (fun r => getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                       /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + len0 mod 16)
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_14f24 D_14f24.
        stepb_tk F_14f28 D_14f28 ltac:(condZ).
        stepi F_14fbc D_14fbc; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_14fc0 D_14fc0.
        stepb_tk F_14fc4 D_14fc4 ltac:(condZ).
        apply mst_refl.
      - rewrite adler_fold_bytes_0. subst ab. post. }
    cbv beta. intros r0 (T11 & T12 & T14 & T13 & K0).
    destruct (uck_run r0 _ _ _ _ T11 T12 T14 T13) as (r1 & M1 & HCK1 & S21 & S11 & S12 & S14 & S13 & K1).
    destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r1 ab adr0 0 (len0 mod 16) HCK1 S11 S14 S13 S12 S21
                ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & D2 & N2 & E2 & K2).
    destruct (utail_run r2 ab adr0 (0 + 16 * S k) (len0 mod 16)
                ltac:(rewrite D2; zbv) N2 A2 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(unfold NMAX; lia))
      as (r3 & M3 & V3 & K3).
    exists r3. split; [|split].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite V3. replace (0 + 16 * S k + Z.to_nat (len0 mod 16))%nat with (Z.to_nat len0) by lia. reflexivity.
    - kp_chain.
  Qed.

  Theorem ubody_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 <> 1 -> len0 < NMAX ->
    exists r, msteps USEGS (mkst regs (0x14fd0 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0]).
    intros regs a R11 R12 R14 R13 H1 Hn.
    destruct (Z.lt_ge_cases len0 16) as [Hs | Hl].
    - exact (ushort_run regs a R11 R12 R14 R13 Hs H1).
    - exact (umid_run regs a R11 R12 R14 R13 ltac:(lia)).
  Qed.


  Lemma ulong_head : forall regs,
    getr regs 12 = Z_to_bv 64 len0 -> NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs (0x14fd0 : word) m rom) (mkst r (0x150c4 : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 NEG5552 /\ getr r 22 = Z_to_bv 64 4096 /\ getr r 23 = Z_to_bv 64 73916
      /\ lkeeps ULH1 regs r.
  Proof using fx m rom adr0 len0 Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Hnw; @Ha0; @Hl0;
    @Himg]).
    intros regs R12 Hlen. unfold NMAX in Hlen.
    assert (Hsh : 347 <= Z.shiftr len0 4).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
    assert (Hsh2 : Z.shiftr len0 4 < two64).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    eexists. split.
    - stepz F_14f24 D_14f24.
      stepb_tk F_14f28 D_14f28 ltac:(condZ).
      stepi F_14fbc D_14fbc; znorm. rewrite (zv_srli len0 4) by lia.
      stepz F_14fc0 D_14fc0.
      stepb_ft F_14fc4 D_14fc4 ltac:(condZ).
      stepz F_14fc8 D_14fc8.
      stepz F_14fcc D_14fcc.
      stepz F_14fd0 D_14fd0. negz.
      stepz F_14fd4 D_14fd4. negz.
      stepz F_14fd8 D_14fd8. negz.
      stepz F_14fdc D_14fdc. negz.
      stepz F_14fe0 D_14fe0. negz.
      stepz F_14fe4 D_14fe4. negz.
      stepz F_14fe8 D_14fe8. negz.
      stepz F_14fec D_14fec. negz.
      stepz F_14ff0 D_14ff0. negz.
      stepz F_14ff4 D_14ff4. negz.
      stepz F_14ff8 D_14ff8. negz.
      stepz F_14ffc D_14ffc. negz.
      stepz F_15000 D_15000. negz.
      stepz F_15004 D_15004. negz.
      stepz F_15008 D_15008. negz.
      stepz F_1500c D_1500c. negz.
      step_auipc F_15010 D_15010.
      stepz F_15014 D_15014.
      apply mst_refl.
    - unfold CK16, NEG, NEG5552. post.
  Qed.

  Lemma ulong_body : forall regs (a spv : Z),
    CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= spv /\ spv + 24 <= two64 ->
    rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)) ->
    rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)) ->
    getr regs 23 = Z_to_bv 64 73916 ->
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs (0x150d0 : word) m rom) (mkst r (0x1541c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0 Hl0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @adr0; @len0; @Himg; @Hrd;
    @Hnw; @Ha0; @Hl0; @spv; @Hspv; @Hs16; @Hs8]).
    intros regs a spv HCK R2 Hspv Hs16 Hs8 R23 R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    ck16 HCK.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 5552 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 5552 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 5552) by (apply Z.div_le_lower_bound; lia).
    set (nb := len0 / 5552) in *.
    set (c := Z.to_nat (nb - 1)).
    assert (Hc : Z.of_nat (S c) = nb) by (subst c; lia).
    assert (Hnbl : Zlen PL / NMAX = nb) by (rewrite Zlen_bytes_at; unfold NMAX; subst nb; f_equal; lia).
    eapply (runs_trans USEGS _ (fun r => mkst r (0x150dc : word) m rom)
             (fun r => CK16 r /\ getr r 2 = Z_to_bv 64 spv
                       /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                       /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat 0) /\ getr r 12 = Z_to_bv 64 len0
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks 0 ab PL))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks 0 ab PL))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - ld_amag F_15024 D_15024.
        stepz F_15028 D_15028. stepz F_1502c D_1502c.
        apply mst_refl.
      - rewrite adler_blocks_0. subst ab. unfold CK16, NEG, AMAGICv. post. }
    cbv beta. intros r1 (HCK1 & S2 & S23 & S24 & S11 & S12 & S14 & S13 & K1).
    destruct (ublk_loop spv Hspv Hs16 Hs8 c r1 0 ab len0 HCK1 S2 S23 S24 S11 S12 S14 S13
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(lia) ltac:(lia))
      as (r2 & M2 & A2 & B2 & C2 & N2 & K2).
    cbn [Nat.add] in A2, B2, C2.
    set (ab1 := adler_blocks (S c) ab PL) in *.
    pose proof (adler_blocks_bound16 (S c) (lo16 a) (hi16 a) PL Hlo Hhi) as Hb16. fold ab ab1 in Hb16.
    destruct Hb16 as [Hb1 Hb2].
    set (p := adr0 + 5552 * Z.of_nat (S c)) in *.
    set (rem := len0 - 5552 * Z.of_nat (S c)) in *.
    assert (Hrem : 0 <= rem < 5552) by (subst rem; lia).
    replace (len0 - 5552 * Z.of_nat (S c)) with rem in N2 by reflexivity.
    assert (Hrest : skipn (Z.to_nat (NMAX * nb)) PL = BS p (Z.to_nat rem)).
    { rewrite <- Hc. rewrite (adler_rest_bytes USEGS m adr0 (Z.to_nat len0) (S c)) by lia.
      subst p rem. f_equal. unfold NMAX. lia. }
    destruct (Z.eq_dec rem 0) as [Hz | Hnz].
    -
      rewrite <- (adler_long_exit_nil a PL); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl, Hrest, Hz. reflexivity. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      eapply (runs_trans USEGS _ (fun r => mkst r (0x15414 : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst ab1) /\ getr r 13 = Z_to_bv 64 (snd ab1) /\ lkeeps UKP r1 r)).
      { eexists. split.
        - eapply msteps_trans; [exact M2|].
          stepb_tk F_15198 D_15198 ltac:(condZ). apply mst_refl.
        - postK. }
      cbv beta. intros r3 (T14 & T13 & K3).
      destruct (ucomb_run m rom r3 _ _ T14 T13) as (r4 & M4 & V4 & K4).
      exists r4. split; [exact M4 | split; [exact V4 | kp_chain]].
    - rewrite <- (adler_long_exit_cons a PL (BS p (Z.to_nat rem))); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl. exact Hrest. }
      { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      destruct (Z.lt_ge_cases rem 16) as [Hsmall | Hbig].
      +
        eapply (runs_trans USEGS _ (fun r => mkst r (0x153ac : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 rem
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_15198 D_15198 ltac:(condZ).
            stepz F_1519c D_1519c.
            stepb_tk F_151a0 D_151a0 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (utail8_run r3 ab1 p 0 rem T11 T12 T14 T13 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r4 & M4 & V4 & K4).
        exists r4. split; [exact M4 | split; [rewrite V4; reflexivity | kp_chain]].
      +
        pose proof (Z.div_mod rem 16 ltac:(lia)) as Hdm2. pose proof (Z.mod_pos_bound rem 16 ltac:(lia)) as Hmb2.
        assert (Hq2 : 1 <= rem / 16) by (apply Z.div_le_lower_bound; lia).
        set (k := Z.to_nat (rem / 16 - 1)).
        assert (Hk : Z.of_nat (S k) = rem / 16) by (subst k; lia).
        eapply (runs_trans USEGS _ (fun r => mkst r (0x15250 : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rem mod 16)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_15198 D_15198 ltac:(condZ).
            stepz F_1519c D_1519c.
            stepb_ft F_151a0 D_151a0 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (uck_run r3 _ _ _ _ T11 T12 T14 T13) as (r4 & M4 & HCK4 & S21 & U11 & U12 & U14 & U13 & K4).
        destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r4 ab1 p 0 (rem mod 16) HCK4 U11 U14 U13 U12 S21
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (r5 & M5 & A5 & B5 & P5 & D5 & N5 & E5 & K5).
        destruct (utail_run r5 ab1 p (0 + 16 * S k) (rem mod 16)
                    ltac:(rewrite D5; zbv) N5 A5 B5 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r6 & M6 & V6 & K6).
        exists r6. split; [|split].
        * eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5 | exact M6].
        * rewrite V6. replace (0 + 16 * S k + Z.to_nat (rem mod 16))%nat with (Z.to_nat rem) by lia. reflexivity.
        * kp_chain.
  Qed.
End UADLB.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_adlerB.

Module S0UFuzz_adler.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface FuzzAdlerLib S0UFuzz_adlerA S0UFuzz_adlerB.
Import LiaFast.
Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 byte_at.

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).


Definition am13 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m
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

Definition aM2 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (am13 m usp regs)
    (Z_to_bv 64 (usp - 112)) (W8 (Z_to_bv 64 NEG5552)))
    (Z_to_bv 64 (usp - 120)) (W8 (Z_to_bv 64 5552)).

Lemma austk8 : forall (m m' : word -> option byte) (usp z : Z),
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> 128 <= usp < two64 -> mem_grows m m' ->
  usp - 128 <= z -> z + 8 <= usp -> store_ok USEGS m' (Z_to_bv 64 z) 8 = true.
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Hstk; @Husp; @a; @Ha]).
  intros m m' usp z Hstk Husp Hg Hlo Hhi.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub USEGS m (Z_to_bv 64 (usp - 128)) _ 128 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 128%nat) with 128%Z; lia].
Qed.

Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).

Lemma am13_grows : forall m usp regs, mem_grows m (am13 m usp regs).
Proof using . ltac2:(PinC.pin_clear [@a; @Ha]). intros. unfold am13. grows. Qed.

Lemma aM2_grows : forall m usp regs, mem_grows m (aM2 m usp regs).
Proof using . ltac2:(PinC.pin_clear [@a; @Ha]). intros. unfold aM2, am13. grows. Qed.

Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].

Lemma am13_frame : forall m usp regs, 128 <= usp < two64 ->
  frame_mod m (am13 m usp regs) [(Z_to_bv 64 (usp - 128), 128%Z)].
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @a; @Ha]).
  intros m usp regs Husp. unfold am13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma aM2_frame : forall m usp regs, 128 <= usp < two64 ->
  frame_mod m (aM2 m usp regs) [(Z_to_bv 64 (usp - 128), 128%Z)].
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @a; @Ha]).
  intros m usp regs Husp. unfold aM2, am13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma aframe_ro : forall m usp, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> RO_HI <= usp - 128 \/ usp <= RO_LO.
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @Hstk; @a; @Ha]).
  intros m usp Husp Hstk Hi.
  pose proof (store_ok_off_ro m (usp - 128) 128%nat Hstk ltac:(lia) ltac:(change (Z.of_nat 128%nat) with 128%Z; lia)
                ltac:(change (Z.of_nat 128%nat) with 128%Z; lia) Hi) as Hro.
  change (Z.of_nat 128%nat) with 128%Z in Hro. lia.
Qed.

Lemma am13_img : forall m usp regs, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> img_ok (am13 m usp regs).
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @Hstk; @a; @Ha]).
  intros m usp regs Husp Hstk Hi.
  pose proof (aframe_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold am13.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  exact Hi.
Qed.

Lemma aM2_img : forall m usp regs, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> img_ok (aM2 m usp regs).
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @Hstk; @a; @Ha]).
  intros m usp regs Husp Hstk Hi.
  pose proof (aframe_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold aM2.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  first [ exact Hi | apply am13_img; assumption ].
Qed.

Lemma aM2_s16 : forall m usp regs, 128 <= usp < two64 ->
  rdn USEGS (aM2 m usp regs) (Z_to_bv 64 (usp - 128 + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)).
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @a; @Ha]).
  intros m usp regs Husp. replace (usp - 128 + 16) with (usp - 112) by lia. unfold aM2. rdn_solve.
Qed.

Lemma aM2_s8 : forall m usp regs, 128 <= usp < two64 ->
  rdn USEGS (aM2 m usp regs) (Z_to_bv 64 (usp - 128 + 8)) 8 = Some (W8 (Z_to_bv 64 5552)).
Proof using . ltac2:(PinC.pin_clear [@m; @usp; @Husp; @a; @Ha]).
  intros m usp regs Husp. replace (usp - 128 + 8) with (usp - 120) by lia. unfold aM2. rdn_solve.
Qed.


Section TOP.
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Ltac sdz F D aa oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := aa);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; reflexivity
      | oktac ]
    | step_simpl ].

  Ltac ldz F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  Definition UPK : list reg := [1; 3; 4; 8; 9; 10; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

  Lemma upro_run : forall regs m rom (usp : Z),
    getr regs 2 = Z_to_bv 64 usp ->
    128 <= usp < two64 -> store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r, msteps USEGS (mkst regs (0x14f2c : word) m rom) (mkst r (0x14f64 : word) (am13 m usp regs) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 128)
      /\ lkeeps UPK regs r.
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @usp; @Husp; @Hstk; @a; @Ha]).
    intros regs m rom usp R2 Husp Hstk.
    eexists. split.
    - stepz F_14e80 D_14e80.
      sdz F_14e84 D_14e84 (Z_to_bv 64 (usp - 8)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e88 D_14e88 (Z_to_bv 64 (usp - 16)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e8c D_14e8c (Z_to_bv 64 (usp - 24)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e90 D_14e90 (Z_to_bv 64 (usp - 32)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e94 D_14e94 (Z_to_bv 64 (usp - 40)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e98 D_14e98 (Z_to_bv 64 (usp - 48)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14e9c D_14e9c (Z_to_bv 64 (usp - 56)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14ea0 D_14ea0 (Z_to_bv 64 (usp - 64)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14ea4 D_14ea4 (Z_to_bv 64 (usp - 72)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14ea8 D_14ea8 (Z_to_bv 64 (usp - 80)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14eac D_14eac (Z_to_bv 64 (usp - 88)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14eb0 D_14eb0 (Z_to_bv 64 (usp - 96)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14eb4 D_14eb4 (Z_to_bv 64 (usp - 104)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      apply mst_refl.
    - unfold UPK. post.
  Qed.

  Definition UKE : list reg := [3; 4; 10]%bv.

  Lemma uepi_run : forall regs M rom (retw : word) (usp : Z) (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word),
    v1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 (usp - 128) -> 128 <= usp < two64 ->
    rdn USEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 v1) ->
    rdn USEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 v8) ->
    rdn USEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 v9) ->
    rdn USEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 v18) ->
    rdn USEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 v19) ->
    rdn USEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 v20) ->
    rdn USEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 v21) ->
    rdn USEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 v22) ->
    rdn USEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 v23) ->
    rdn USEGS M (Z_to_bv 64 (usp - 80)) 8 = Some (W8 v24) ->
    rdn USEGS M (Z_to_bv 64 (usp - 88)) 8 = Some (W8 v25) ->
    rdn USEGS M (Z_to_bv 64 (usp - 96)) 8 = Some (W8 v26) ->
    rdn USEGS M (Z_to_bv 64 (usp - 104)) 8 = Some (W8 v27) ->
    exists r, msteps USEGS (mkst regs (0x1541c : word) M rom) (mkst r retw M rom)
      /\ getr r 10 = getr regs 10 /\ getr r 2 = Z_to_bv 64 usp /\ getr r 1 = v1
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24
      /\ getr r 25 = v25 /\ getr r 26 = v26 /\ getr r 27 = v27
      /\ lkeeps UKE regs r.
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @rom; @retw; @usp; @Hret; @Husp; @a; @Ha]).
    intros regs M rom retw usp v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 Hv1 Hret R2 Husp
           E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
    eexists. split.
    - ldz F_15370 D_15370 v1 E1.
      ldz F_15374 D_15374 v8 E8.
      ldz F_15378 D_15378 v9 E9.
      ldz F_1537c D_1537c v18 E18.
      ldz F_15380 D_15380 v19 E19.
      ldz F_15384 D_15384 v20 E20.
      ldz F_15388 D_15388 v21 E21.
      ldz F_1538c D_1538c v22 E22.
      ldz F_15390 D_15390 v23 E23.
      ldz F_15394 D_15394 v24 E24.
      ldz F_15398 D_15398 v25 E25.
      ldz F_1539c D_1539c v26 E26.
      ldz F_153a0 D_153a0 v27 E27.
      stepz F_153a4 D_153a4.
      stepret F_153a8 D_153a8 retw ltac:(rwR; subst v1; reflexivity).
      apply mst_refl.
    - unfold UKE. post.
  Qed.

  Lemma ust2_run : forall regs m rom r0 (usp : Z),
    getr regs 2 = Z_to_bv 64 (usp - 128) -> getr regs 21 = Z_to_bv 64 NEG5552 -> getr regs 22 = Z_to_bv 64 4096 ->
    128 <= usp < two64 -> store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r, msteps USEGS (mkst regs (0x150c4 : word) (am13 m usp r0) rom) (mkst r (0x150d0 : word) (aM2 m usp r0) rom)
      /\ r = regupd regs 21 (Z_to_bv 64 5552).
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @usp; @Husp; @Hstk; @a; @Ha]).
    intros regs m rom r0 usp R2 R21 R22 Husp Hstk.
    eexists. split.
    - sdz F_15018 D_15018 (Z_to_bv 64 (usp - 112))
          ltac:(apply (austk8 m _ usp); [exact Hstk | lia | unfold am13; grows | lia | lia]).
      rewrite R21.
      stepz F_1501c D_1501c.
      sdz F_15020 D_15020 (Z_to_bv 64 (usp - 120))
          ltac:(apply (austk8 m _ usp); [exact Hstk | lia | unfold am13; grows | lia | lia]).
      apply mst_refl.
    - reflexivity.
  Qed.
End TOP.


Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.

Ltac slots13 := unfold aM2, am13; rdn_solve.

Section RUNZ.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 128 <= usp < two64.
  Hypothesis Hstk : store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 128.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  Lemma uepi_any : forall regs r2 M,
    (M = am13 m usp regs \/ M = aM2 m usp regs) ->
    getr regs 1 = retw -> getr r2 2 = Z_to_bv 64 (usp - 128) ->
    exists r3, msteps USEGS (mkst r2 (0x1541c : word) M rom) (mkst r3 retw M rom)
      /\ getr r3 10 = getr r2 10 /\ getr r3 2 = Z_to_bv 64 usp /\ getr r3 1 = getr regs 1
      /\ getr r3 8 = getr regs 8 /\ getr r3 9 = getr regs 9 /\ getr r3 18 = getr regs 18
      /\ getr r3 19 = getr regs 19 /\ getr r3 20 = getr regs 20 /\ getr r3 21 = getr regs 21
      /\ getr r3 22 = getr regs 22 /\ getr r3 23 = getr regs 23 /\ getr r3 24 = getr regs 24
      /\ getr r3 25 = getr regs 25 /\ getr r3 26 = getr regs 26 /\ getr r3 27 = getr regs 27
      /\ lkeeps UKE r2 r3.
  Proof using fx m rom retw usp Hret Husp. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @Hret; @Husp; @a; @Ha]).
    intros regs r2 M HM R1 T2.
    apply (uepi_run r2 M rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
             (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
             (getr regs 26) (getr regs 27) R1 Hret T2 Husp);
      (destruct HM as [-> | ->]; slots13).
  Qed.

  Theorem uadler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps USEGS (mkst regs (0x14f2c : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].
  Proof using fx m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd. ltac2:(PinC.pin_clear [@fx;
    @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hlen; @Hnw; @Husp; @Hstk; @Hbelow; @Himg; @Hrd]).
    intros regs R1 R2 R10 R11 R12.
    set (M := am13 m usp regs).
    assert (HMi : img_ok M) by (apply am13_img; [exact Husp | exact Hstk | exact Himg]).
    assert (HMr : forall i, 0 <= i < len -> exists b : byte, rdn USEGS M (Z_to_bv 64 (adr + i)) 1 = Some [b])
      by (apply (readable_grows USEGS m M adr len (am13_grows m usp regs) Hrd)).
    assert (Hfm : frame_mod m M [(Z_to_bv 64 (usp - 128), 128%Z)]) by (apply am13_frame; exact Husp).
    assert (EB : forall M', frame_mod m M' [(Z_to_bv 64 (usp - 128), 128%Z)] ->
                 bytes_at USEGS M' adr (Z.to_nat len) = bytes_at USEGS m adr (Z.to_nat len)).
    { intros M' Hf. destruct (Z.eq_dec len 0) as [-> | Hz]; [reflexivity|].
      apply (bytes_at_frame1 USEGS m M' (Z.to_nat len) adr (usp - 128) 128 Hf); lia. }
    destruct (upro_run regs m rom usp R2 Husp Hstk) as (r1 & M1 & S2 & K1). fold M in M1.
    assert (S10 : getr r1 10 = Z_to_bv 64 a) by (kb_chain; exact R10).
    assert (S11 : getr r1 11 = Z_to_bv 64 adr) by (kb_chain; exact R11).
    assert (S12 : getr r1 12 = Z_to_bv 64 len) by (kb_chain; exact R12).
    destruct (Z.eq_dec len 1) as [H1 | H1].
    -
      rewrite H1 in S12.
      destruct (ua1_run M rom adr len HMr ltac:(lia) ltac:(lia) r1 a S10 S11 S12 Ha ltac:(lia) Hadr)
        as (r2 & M2 & V2 & K2).
      assert (T2 : getr r2 2 = Z_to_bv 64 (usp - 128)) by (kb_chain; exact S2).
      destruct (uepi_any regs r2 M ltac:(left; reflexivity) R1 T2)
        as (r3 & M3 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K3).
      exists r3, M. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
      + rewrite W10, V2, <- (EB M Hfm), H1. reflexivity.
      + intros rr Hin. cbv [callee_saved In] in Hin.
        repeat (destruct Hin as [<- | Hin]);
          first [ rewrite W2; symmetry; exact R2
                | assumption
                | kb_chain; first [ reflexivity | assumption ]
                | destruct Hin ].
      + exact Hfm.
    - destruct (uhalves_run M rom adr len ltac:(lia) ltac:(lia) r1 a S10 S11 S12 Ha Hlen H1 Hadr)
        as (r2 & M2 & T14 & T13 & T10 & T11 & T12 & K2).
      assert (T2 : getr r2 2 = Z_to_bv 64 (usp - 128)) by (kb_chain; exact S2).
      destruct (Z.lt_ge_cases len NMAX) as [Hlt | Hge].
      +
        destruct (ubody_run M rom adr len HMi HMr ltac:(lia) ltac:(lia) Hlen r2 a T11 T12 T14 T13 H1 Hlt)
          as (r3 & M3 & V3 & K3).
        assert (U2 : getr r3 2 = Z_to_bv 64 (usp - 128)) by (kb_chain; exact S2).
        destruct (uepi_any regs r3 M ltac:(left; reflexivity) R1 U2)
          as (r4 & M4 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K4).
        exists r4, M. split; [|split; [|split]].
        * eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
          eapply msteps_trans; [exact M3 | exact M4].
        * rewrite W10, V3, <- (EB M Hfm). reflexivity.
        * intros rr Hin. cbv [callee_saved In] in Hin.
          repeat (destruct Hin as [<- | Hin]);
            first [ rewrite W2; symmetry; exact R2
                  | assumption
                  | kb_chain; first [ reflexivity | assumption ]
                  | destruct Hin ].
        * exact Hfm.
      +
        destruct (ulong_head M rom adr len ltac:(lia) ltac:(lia) Hlen r2 T12 Hge)
          as (r3 & M3 & HCK3 & T21 & T22 & T23 & K3).
        assert (U2 : getr r3 2 = Z_to_bv 64 (usp - 128)) by (kb_chain; exact S2).
        destruct (ust2_run r3 m rom regs usp U2 T21 T22 Husp Hstk) as (r4 & M4 & Er4).
        set (M' := aM2 m usp regs) in *.
        assert (HMi' : img_ok M') by (apply aM2_img; [exact Husp | exact Hstk | exact Himg]).
        assert (HMr' : forall i, 0 <= i < len -> exists b : byte, rdn USEGS M' (Z_to_bv 64 (adr + i)) 1 = Some [b])
          by (apply (readable_grows USEGS m M' adr len (aM2_grows m usp regs) Hrd)).
        assert (Hfm' : frame_mod m M' [(Z_to_bv 64 (usp - 128), 128%Z)]) by (apply aM2_frame; exact Husp).
        assert (G4 : forall x : reg, x <> 21%bv -> getr r4 x = getr r3 x).
        { intros x Hx. rewrite Er4. rewrite getr_other by (exact Hx). reflexivity. }
        assert (HCK4 : CK16 r4).
        { apply (CK16_kept [10; 15; 16; 17; 5; 6; 7; 28; 29; 30; 31; 8; 9; 18; 19; 20]%bv r3 r4 HCK3); [|incl_dec].
          intros x Hx. apply G4. intros ->. revert Hx. cbv. intuition discriminate. }
        destruct (ulong_body M' rom adr len HMi' HMr' ltac:(lia) ltac:(lia) Hlen r4 a (usp - 128) HCK4
                    ltac:(rewrite G4 by (intros E; discriminate E); exact U2) ltac:(lia)
                    (aM2_s16 m usp regs Husp) (aM2_s8 m usp regs Husp)
                    ltac:(rewrite G4 by (intros E; discriminate E); exact T23)
                    ltac:(rewrite G4 by (intros E; discriminate E); kb_chain; exact T11)
                    ltac:(rewrite G4 by (intros E; discriminate E); kb_chain; exact T12)
                    ltac:(rewrite G4 by (intros E; discriminate E); kb_chain; exact T14)
                    ltac:(rewrite G4 by (intros E; discriminate E); kb_chain; exact T13) Hge)
          as (r5 & M5 & V5 & K5).
        assert (W2' : getr r5 2 = Z_to_bv 64 (usp - 128)).
        { rewrite (K5 (2%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite G4 by (intros E; discriminate E). exact U2. }
        destruct (uepi_any regs r5 M' ltac:(right; reflexivity) R1 W2')
          as (r6 & M6 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K6).
        exists r6, M'. split; [|split; [|split]].
        * eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
          eapply msteps_trans; [exact M3|]. eapply msteps_trans; [exact M4|].
          eapply msteps_trans; [exact M5 | exact M6].
        * rewrite W10, V5, <- (EB M' Hfm'). reflexivity.
        * intros rr Hin. cbv [callee_saved In] in Hin.
          repeat (destruct Hin as [<- | Hin]);
            first [ rewrite W2; symmetry; exact R2
                  | assumption
                  | rewrite (K6 _), (K5 _) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); rewrite G4 by (intros E; discriminate E);
                    kb_chain; first [ reflexivity | assumption ]
                  | destruct Hin ].
        * exact Hfm'.
  Qed.
End RUNZ.

Theorem u0_adler32_z : U0_adler32_z_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hlen; @Hnw;
  @Husp; @Hstk; @Hbelow; @Himg; @Hrd]).
  unfold U0_adler32_z_stmt.
  intros regs m rom retw usp a adr len R1 Hret R2 R10 R11 R12 Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd.
  change (2 ^ 64) with two64 in Ha, Hnw, Husp.
  exact (uadler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd regs R1 R2 R10 R11 R12).
Qed.

Theorem u0_adler32_z_null : U0_adler32_z_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @Hret; @Husp; @Hstk; @a; @Ha]).
  unfold U0_adler32_z_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 R12 Husp Hstk.
  change (2 ^ 64) with two64 in Husp.
  set (M := am13 m usp regs).
  destruct (upro_run regs m rom usp R2 Husp Hstk) as (r1 & M1 & S2 & K1). fold M in M1.
  assert (S11 : getr r1 11 = Z_to_bv 64 0) by (kb_chain; exact R11).
  assert (S12 : getr r1 12 = Z_to_bv 64 0) by (kb_chain; exact R12).
  assert (PRE : exists r, msteps USEGS (mkst r1 (0x14f64 : word) M rom) (mkst r (0x1541c : word) M rom)
           /\ getr r 10 = Z_to_bv 64 1 /\ getr r 2 = Z_to_bv 64 (usp - 128) /\ lkeeps ULH r1 r).
  { eexists. split.
    - stepi F_14eb8 D_14eb8.
      stepi F_14ebc D_14ebc.
      stepz F_14ec0 D_14ec0.
      stepi F_14ec4 D_14ec4.
      stepb_tk F_14ec8 D_14ec8 ltac:(condZ).
      stepb_tk F_14f20 D_14f20 ltac:(condZ).
      apply mst_refl.
    - repeat split; gres; rwR; first [reflexivity | assumption | solve_lkeeps]. }
  destruct PRE as (r2 & M2 & T10 & T2 & K2).
  destruct (uepi_run r2 M rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
              (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
              (getr regs 26) (getr regs 27) R1 Hret T2 Husp)
    as (r3 & M3 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K3).
  1-13: subst M; slots13.
  exists r3, M. split; [|split; [|split]].
  - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
  - rewrite W10. exact T10.
  - intros rr Hin. cbv [callee_saved In] in Hin.
    repeat (destruct Hin as [<- | Hin]);
      first [ rewrite W2; symmetry; exact R2
            | assumption
            | kb_chain; first [ reflexivity | assumption ]
            | destruct Hin ].
  - subst M. apply am13_frame. exact Husp.
Qed.

Theorem u0_adler32 : U0_adler32_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @a; @adr; @len; @Hret; @Ha; @Hadr; @Hnw; @Husp;
  @Hstk; @Hbelow; @Himg; @Hrd]).
  unfold U0_adler32_stmt.
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  pose proof (mod32_range v) as Hl. change (2 ^ 32) with two32 in Hvl. rewrite Hvl in Hl.
  assert (PRE : exists r, msteps USEGS (mkst regs (0x1545c : word) m rom) (mkst r (0x14f2c : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 10 = Z_to_bv 64 a
               /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ keeps_cs regs r)).
  { eexists. split.
    - stepz F_153b0 D_153b0. stepz F_153b4 D_153b4. rewrite Hvl.
      stepz F_153b8 D_153b8.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity. apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps. }
  destruct PRE as (r1 & M1 & S1 & S2 & S10 & S11 & S12 & K1).
  destruct (u0_adler32_z r1 m rom retw usp a adr len S1 Hret S2 S10 S11 S12 Ha Hadr ltac:(lia) Hnw Husp Hstk Hbelow Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.

Theorem u0_adler32_null : U0_adler32_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @retw; @usp; @Hret; @Husp; @Hstk; @a; @Ha]).
  unfold U0_adler32_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 R12 Husp Hstk.
  assert (PRE : exists r, msteps USEGS (mkst regs (0x1545c : word) m rom) (mkst r (0x14f2c : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
               /\ keeps_cs regs r)).
  { eexists. split.
    - stepi F_153b0 D_153b0. stepi F_153b4 D_153b4.
      stepz F_153b8 D_153b8.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity;
        first [ apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps | apply bv_eq; vm_compute; reflexivity ]. }
  destruct PRE as (r1 & M1 & S1 & S2 & S11 & S12 & K1).
  destruct (u0_adler32_z_null r1 m rom retw usp S1 Hret S2 S11 S12 Husp Hstk) as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split.
  - eapply keeps_cs_trans; [exact K1 | exact K2].
  - exact F2.
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).
Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].
Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.
Ltac slots13 := unfold aM2, am13; rdn_solve.
End S0UFuzz_adler.

Module S0UFuzzD.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface S0UFuzzStmt S0UFuzz_adler S0UFuzz_adlc UbsanCrcWalks.S0UFuzz_crc
  S0UFuzzA.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

Definition ARH (sp data : word) (n Bv T NX : Z) (r : bvmap 5 word) (off A : Z) : Prop :=
  getr r 2 = Z_to_bv 64 (bv_unsigned sp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 (bv_unsigned data) /\
  getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T /\
  getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX /\
  getr r 22 = Z_to_bv 64 off /\ getr r 10 = Z_to_bv 64 A.

Section PHASE3.
  Variables (mem : word -> option byte) (sp data : word) (n : Z) (M0 rom : word -> option byte).
  Hypothesis HU : u0H mem sp data n M0.
  Variable Bv : Z.
  Hypothesis HBv : Bv = hB mem data.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation udata := (bv_unsigned data).
  #[local] Abbreviation D k := (HD mem data k).
  #[local] Abbreviation CH off k := (CHK mem data off k).
  #[local] Abbreviation NX := (ONES64 - bv_unsigned data).

  Lemma Bv_range3 : 1 <= Bv <= 256.
  Proof using mem data Bv HBv. ltac2:(PinC.pin_clear [@mem; @data; @Bv; @HBv; @sp; @HU]). rewrite HBv. apply hB_range.
    Qed.

  Ltac ranges := pose proof (u64_range data); pose proof (u64_range sp);
                 pose proof (Un _ _ _ _ _ HU); pose proof (Unw _ _ _ _ _ HU); pose proof (Udata _ _ _ _ _ HU);
                 pose proof (Usp _ _ _ _ _ HU); pose proof (Uapart _ _ _ _ _ HU); pose proof Bv_range3.

  Ltac post :=
    repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | f_equal; lia | bveq | solve_lkeeps ].
  Ltac retok := apply ret_ok_even; reflexivity.
  Ltac xfer K H H2 :=
    lazymatch type of K with keeps_cs ?ra ?rb =>
      lazymatch type of H with getr _ ?i = ?v =>
        assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
      end
    end.

  Ltac ld0 F D Hrd :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 1);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite zv_addi; rdn_at (Z_to_bv 64 (bv_unsigned sp - 112)); exact Hrd
      | apply bytes_le_to_Z_8 ]
    | step_simpl; vnorm ].

  Lemma adl_body : forall T regs m off A,
    ARH sp data n Bv T NX regs off A -> MINV sp M0 m -> 0 <= off -> off + Bv <= n ->
    A = adler_spec 1 (D off) ->
    exists r m', msteps USEGS (mkst regs (0x14430 : word) m rom) (mkst r (0x14454 : word) m' rom)
      /\ (getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\
          getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T /\
          getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX /\
          getr r 22 = Z_to_bv 64 (off + Bv) /\ getr r 11 = Z_to_bv 64 (off + Bv + Bv) /\
          getr r 10 = Z_to_bv 64 (adler_spec 1 (D (off + Bv))))
      /\ MINV sp M0 m' /\ lkeeps hk regs r.
  Proof using fx mem sp data n M0 rom HU Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU; @Bv;
    @HBv]).
    intros T regs m off A (R2 & R8 & R9 & R19 & R20 & R21 & R26 & R27 & R22 & R10) HM Hoff Hin HA.
    ranges.
    assert (HAr : 0 <= A < two32) by (rewrite HA; apply adler_spec_1_range).
    assert (S1 : exists r, msteps USEGS (mkst regs (0x14430 : word) m rom) (mkst r (0x14f2c : word) m rom)
      /\ getr r 1 = (0x1444c%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 A /\ getr r 11 = Z_to_bv 64 (udata + off) /\ getr r 12 = Z_to_bv 64 Bv
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 19 = Z_to_bv 64 n
      /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX /\ getr r 22 = Z_to_bv 64 off
      /\ lkeeps hk regs r).
    { eexists. split.
      - stepz F_143d0 D_143d0. stepz F_143d4 D_143d4. rewrite (mod_small_32 off) by lia.
        stepb_ft F_143d8 D_143d8 ltac:(rwR; rewrite zc_ltu by (unfold ONES64; lia); apply Z.ltb_ge; unfold ONES64; lia).
        stepz F_143dc D_143dc.
        stepz F_143e0 D_143e0. rewrite <- (mod32_land A), (mod_small_32 A) by lia.
        stepz F_143e4 D_143e4. stepz F_143e8 D_143e8.
        apply mst_refl.
      - unfold hk. post. }
    destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A19 & A20 & A21 & A26 & A27 & A22 & K1).
    destruct (u0_adler32_z r1 m rom (0x1444c%bv : word) (usp - 112) A (udata + off) Bv
                A1 ltac:(retok) A2 A10 A11 A12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m); [exact HM | lia | change (Z.of_nat 128) with 128; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM)
                ltac:(apply (minv_rd_off_ mem sp data n M0 HU m off Bv HM); lia))
      as (r2 & m2 & M2 & V2 & K2 & F2).
    rewrite (minv_bytes_ mem sp data n M0 HU m off Bv HM) in V2 by lia.
    assert (EA : adler32_z_model A (bytes_at USEGS mem (udata + off) (Z.to_nat Bv)) = adler_spec 1 (D (off + Bv))).
    { rewrite HA. unfold HD. rewrite (bytes_at_appZ USEGS mem udata off Bv) by lia.
      apply harness_adler_stream; apply bytes_at_range. }
    rewrite EA in V2. set (A' := adler_spec 1 (D (off + Bv))) in V2.
    assert (HM2 : MINV sp M0 m2)
      by (eapply (minv_frame_ mem sp data n M0 HU m m2); [exact HM | exact F2 | lia | lia | lia]).
    xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A19 B19. xfer K2 A20 B20. xfer K2 A21 B21.
    xfer K2 A22 B22. xfer K2 A26 B26. xfer K2 A27 B27.
    assert (S3 : exists r, msteps USEGS (mkst r2 (0x1444c%bv : word) m2 rom) (mkst r (0x14454 : word) m2 rom)
      /\ (getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\
          getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T /\
          getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX /\
          getr r 22 = Z_to_bv 64 (off + Bv) /\ getr r 11 = Z_to_bv 64 (off + Bv + Bv) /\
          getr r 10 = Z_to_bv 64 A')
      /\ lkeeps hk r2 r).
    { eexists. split.
      - stepz F_143ec D_143ec.
        stepz F_143f0 D_143f0. rewrite (mod_small_32 (Bv + (off + Bv))), (sx32_small (Bv + (off + Bv))) by lia.
        apply mst_refl.
      - unfold hk. post. }
    destruct S3 as (r3 & M3 & Q3 & K3).
    exists r3, m2. split; [|split; [exact Q3 | split; [exact HM2|]]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - intros x Hx. rewrite (K3 x Hx). rewrite (K2 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
  Qed.

  Lemma adl_loop : forall T (k : nat) regs m off,
    ARH sp data n Bv T NX regs off (adler_spec 1 (D off)) -> MINV sp M0 m -> 0 <= off ->
    off + Bv + Z.of_nat k * Bv <= n < off + Bv + (Z.of_nat k + 1) * Bv ->
    exists r m', msteps USEGS (mkst regs (0x14430 : word) m rom) (mkst r (0x14464 : word) m' rom)
      /\ MINV sp M0 m' /\ lkeeps hk regs r
      /\ getr r 11 = Z_to_bv 64 (off + Bv + Z.of_nat k * Bv)
      /\ getr r 10 = Z_to_bv 64 (adler_spec 1 (D (off + Bv + Z.of_nat k * Bv)))
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
      /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
      /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX.
  Proof using fx mem sp data n M0 rom HU Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU; @Bv;
    @HBv]).
    intros T. induction k as [|k IH]; intros regs m off HR HM Hoff Hk.
    - change (Z.of_nat 0) with 0 in *. ranges.
      destruct (adl_body T regs m off _ HR HM Hoff ltac:(lia) eq_refl)
        as (r1 & m1 & M1 & (B2 & B8 & B9 & B19 & B20 & B21 & B26 & B27 & B22 & B11 & B10) & HM1 & K1).
      set (A' := adler_spec 1 (D (off + Bv))) in B10.
      assert (S2 : exists r, msteps USEGS (mkst r1 (0x14454 : word) m1 rom) (mkst r (0x14464 : word) m1 rom)
        /\ (getr r 11 = Z_to_bv 64 (off + Bv) /\ getr r 10 = Z_to_bv 64 A'
            /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
            /\ getr r 19 = Z_to_bv 64 n /\ getr r 20 = Z_to_bv 64 Bv /\ getr r 21 = Z_to_bv 64 T
            /\ getr r 26 = Z_to_bv 64 4294967295 /\ getr r 27 = Z_to_bv 64 NX)
        /\ lkeeps hk r1 r).
      { eexists. split.
        - stepb_ft F_143f4 D_143f4 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_143f8 D_143f8. stepz F_143fc D_143fc. rewrite (mod_small_32 (off + Bv)) by lia.
          stepb_ft F_14400 D_14400 ltac:(rwR; rewrite zc_ltu by (unfold ONES64; lia); apply Z.ltb_ge; unfold ONES64; lia).
          apply mst_refl.
        - unfold hk. post. }
      destruct S2 as (r2 & M2 & (C11 & C10 & C2 & C8 & C9 & C19 & C20 & C21 & C26 & C27) & K2).
      exists r2, m1. rewrite Z.mul_0_l, Z.add_0_r.
      split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact HM1|].
      split; [eapply lkeeps_trans; [exact K1 | exact K2]|].
      repeat split; assumption.
    - ranges.
      assert (Hk' : off + Bv + Bv + Z.of_nat k * Bv <= n < off + Bv + Bv + (Z.of_nat k + 1) * Bv)
        by (rewrite Nat2Z.inj_succ in Hk; lia).
      destruct (adl_body T regs m off _ HR HM Hoff ltac:(lia) eq_refl)
        as (r1 & m1 & M1 & (B2 & B8 & B9 & B19 & B20 & B21 & B26 & B27 & B22 & B11 & B10) & HM1 & K1).
      assert (S2 : exists r, msteps USEGS (mkst r1 (0x14454 : word) m1 rom) (mkst r (0x14430 : word) m1 rom)
        /\ ARH sp data n Bv T NX r (off + Bv) (adler_spec 1 (D (off + Bv))) /\ lkeeps hk r1 r).
      { eexists. split.
        - stepb_tk F_143f4 D_143f4 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          apply mst_refl.
        - unfold ARH, hk. post. }
      destruct S2 as (r2 & M2 & HR2 & K2).
      destruct (IH r2 m1 (off + Bv) HR2 HM1 ltac:(lia) Hk')
        as (r & m' & M & HM' & K & V11 & V10 & V2 & V8 & V9 & V19 & V20 & V21 & V26 & V27).
      exists r, m'. replace (off + Bv + Z.of_nat (S k) * Bv) with (off + Bv + Bv + Z.of_nat k * Bv) by lia.
      split; [eapply msteps_trans; [exact M1 |]; eapply msteps_trans; [exact M2 | exact M]|].
      split; [exact HM'|]. split; [eapply lkeeps_trans; [exact K1 |]; eapply lkeeps_trans; [exact K2 | exact K]|].
      repeat split; assumption.
  Qed.

  Lemma adl_tail : forall regs m offq,
    getr regs 11 = Z_to_bv 64 offq -> getr regs 10 = Z_to_bv 64 (adler_spec 1 (D offq)) ->
    getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
    getr regs 19 = Z_to_bv 64 n -> getr regs 21 = Z_to_bv 64 (n - offq) -> getr regs 26 = Z_to_bv 64 4294967295 ->
    MINV sp M0 m -> 0 <= offq <= n -> n - offq < Bv ->
    exists r m', msteps USEGS (mkst regs (0x14464 : word) m rom) (mkst r (0x144c4 : word) m' rom)
      /\ MINV sp M0 m' /\ lkeeps hk regs r /\ getr r 2 = Z_to_bv 64 (usp - 112).
  Proof using fx mem sp data n M0 rom HU Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU; @Bv;
    @HBv]).
    intros regs m offq R11 R10 R2 R8 R9 R19 R21 R26 HM Hoff HT.
    ranges.
    set (Aq := adler_spec 1 (D offq)) in R10.
    assert (HAq : 0 <= Aq < two32) by (subst Aq; apply adler_spec_1_range).
    set (T := n - offq) in *.
    assert (S1 : exists r, msteps USEGS (mkst regs (0x14464 : word) m rom) (mkst r (0x14f2c : word) m rom)
      /\ getr r 1 = (0x14474%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 Aq /\ getr r 11 = Z_to_bv 64 (udata + offq) /\ getr r 12 = Z_to_bv 64 T
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 19 = Z_to_bv 64 n
      /\ getr r 26 = Z_to_bv 64 4294967295
      /\ lkeeps hk regs r).
    { eexists. split.
      - stepz F_14404 D_14404.
        stepz F_14408 D_14408. rewrite <- (mod32_land Aq), (mod_small_32 Aq) by lia.
        stepz F_1440c D_1440c. stepz F_14410 D_14410.
        apply mst_refl.
      - unfold hk. post. }
    destruct S1 as (r1 & M1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A19 & A26 & K1).
    destruct (u0_adler32_z r1 m rom (0x14474%bv : word) (usp - 112) Aq (udata + offq) T
                A1 ltac:(retok) A2 A10 A11 A12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m); [exact HM | lia | change (Z.of_nat 128) with 128; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM)
                ltac:(apply (minv_rd_off_ mem sp data n M0 HU m offq T HM); lia))
      as (r2 & m2 & M2 & V2 & K2 & F2).
    rewrite (minv_bytes_ mem sp data n M0 HU m offq T HM) in V2 by lia.
    assert (EADL : adler32_z_model Aq (bytes_at USEGS mem (udata + offq) (Z.to_nat T)) = adler_spec 1 (D n)).
    { subst Aq. replace (HD mem data n) with (D (offq + T)) by (f_equal; lia).
      unfold HD. rewrite (bytes_at_appZ USEGS mem udata offq T) by lia.
      apply harness_adler_stream; apply bytes_at_range. }
    rewrite EADL in V2. set (ADL := adler_spec 1 (D n)) in V2.
    assert (HADL : 0 <= ADL < two32) by (subst ADL; apply adler_spec_1_range).
    pose proof (sx32_range ADL HADL) as HsxADL.
    assert (HM2 : MINV sp M0 m2)
      by (eapply (minv_frame_ mem sp data n M0 HU m m2); [exact HM | exact F2 | lia | lia | lia]).
    pose proof (minv_ld0_ mem sp data n M0 HU m2 HM2) as L2.
    xfer K2 A2 B2. xfer K2 A8 B8. xfer K2 A9 B9. xfer K2 A19 B19. xfer K2 A26 B26.
    assert (S3 : exists r, msteps USEGS (mkst r2 (0x14474%bv : word) m2 rom) (mkst r (0x1545c : word) m2 rom)
      /\ getr r 1 = (0x14490%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 1 /\ getr r 11 = Z_to_bv 64 udata /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 18 = Z_to_bv 64 (sx32 ADL) /\ getr r 20 = Z_to_bv 64 ADL
      /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata /\ getr r 19 = Z_to_bv 64 n
      /\ getr r 26 = Z_to_bv 64 4294967295
      /\ lkeeps hk r2 r).
    { eexists. split.
      - stepz F_14414 D_14414. stepz F_14418 D_14418. rewrite (mod_small_32 ADL) by lia.
        ld0 F_1441c D_1441c L2.
        stepz F_14420 D_14420.
        stepz F_14424 D_14424. stepz F_14428 D_14428. stepz F_1442c D_1442c.
        apply mst_refl.
      - unfold hk. post. }
    destruct S3 as (r3 & M3 & B1 & B2' & B10 & B11 & B12 & B18 & B20 & B8' & B9' & B19' & B26' & K3).
    destruct (u0_adler32 r3 m2 rom (0x14490%bv : word) (usp - 112) 1 udata n n
                B1 ltac:(retok) B2' B10 B11 B12
                ltac:(lia) ltac:(rewrite Z.mod_small; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (minv_stk_ mem sp data n M0 HU m2); [exact HM2 | lia | change (Z.of_nat 128) with 128; lia])
                ltac:(intros _; lia) ltac:(apply (minv_img_ sp M0); exact HM2)
                (minv_rd_ mem sp data n M0 HU m2 HM2))
      as (r4 & m4 & M4 & V4 & K4 & F4).
    rewrite <- (Z.add_0_r udata) in V4. rewrite (minv_bytes_ mem sp data n M0 HU m2 0 n HM2) in V4 by lia.
    rewrite (Z.add_0_r udata) in V4. change (bytes_at USEGS mem udata (Z.to_nat n)) with (D n) in V4.
    rewrite (adler32_z_model_spec 1 (D n) adler_ok_1 (HD_bytes mem data n)) in V4. fold ADL in V4.
    assert (HM4 : MINV sp M0 m4)
      by (eapply (minv_frame_ mem sp data n M0 HU m2 m4); [exact HM2 | exact F4 | lia | lia | lia]).
    xfer K4 B2' C2. xfer K4 B8' C8. xfer K4 B18 C18. xfer K4 B19' C19. xfer K4 B20 C20. xfer K4 B26' C26.
    assert (S5 : exists r, msteps USEGS (mkst r4 (0x14490%bv : word) m4 rom) (mkst r (0x15468 : word) m4 rom)
      /\ getr r 1 = (0x144ac%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 ADL /\ getr r 11 = Z_to_bv 64 ADL /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 9 = Z_to_bv 64 ADL /\ getr r 8 = Z_to_bv 64 n
      /\ lkeeps hk r4 r).
    { eexists. split.
      - stepz F_14430 D_14430. rewrite (mod_small_32 ADL) by lia.
        stepb_ft F_14434 D_14434 ltac:(rwR; apply c_eq_refl).
        stepz F_14438 D_14438. rewrite <- (mod32_land ADL), (mod_small_32 ADL) by lia.
        stepz F_1443c D_1443c. rewrite <- (mod32_land ADL), (mod_small_32 ADL) by lia.
        stepz F_14440 D_14440. stepz F_14444 D_14444. stepz F_14448 D_14448.
        apply mst_refl.
      - unfold hk. post. }
    destruct S5 as (r5 & M5 & C1 & D2 & D10 & D11 & D12 & D9 & D8 & K5).
    destruct (u0_adler32_combine r5 m4 rom (0x144ac%bv : word) ADL ADL n C1 ltac:(retok) D10 D11 D12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (minv_img_ sp M0); exact HM4)) as (r6 & M6 & V6 & K6).
    set (Z1 := adler32_combine_model ADL ADL n) in V6.
    xfer K6 D2 E2. xfer K6 D8 E8. xfer K6 D9 E9.
    assert (S7 : exists r, msteps USEGS (mkst r6 (0x144ac%bv : word) m4 rom) (mkst r (0x15468 : word) m4 rom)
      /\ getr r 1 = (0x144c0%bv : word) /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ getr r 10 = Z_to_bv 64 ADL /\ getr r 11 = Z_to_bv 64 ADL /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 18 = Z_to_bv 64 Z1
      /\ lkeeps hk r6 r).
    { eexists. split.
      - stepz F_1444c D_1444c. stepz F_14450 D_14450. stepz F_14454 D_14454. stepz F_14458 D_14458.
        stepz F_1445c D_1445c. apply mst_refl.
      - unfold hk. post. }
    destruct S7 as (r7 & M7 & E1 & F2' & F10 & F11 & F12 & F18 & K7).
    destruct (u0_adler32_combine r7 m4 rom (0x144c0%bv : word) ADL ADL n E1 ltac:(retok) F10 F11 F12
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (minv_img_ sp M0); exact HM4)) as (r8 & M8 & V8 & K8).
    fold Z1 in V8.
    xfer K8 F2' G2. xfer K8 F18 G18.
    assert (S9 : exists r, msteps USEGS (mkst r8 (0x144c0%bv : word) m4 rom) (mkst r (0x144c4 : word) m4 rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ lkeeps hk r8 r).
    { eexists. split.
      - stepb_ft F_14460 D_14460 ltac:(rwR; apply c_eq_refl). apply mst_refl.
      - unfold hk. post. }
    destruct S9 as (r9 & M9 & X2 & K9).
    exists r9, m4. split.
    { eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
      eapply msteps_trans; [exact M7|]. eapply msteps_trans; [exact M8|]. exact M9. }
    split; [exact HM4|]. split; [|exact X2].
    intros x Hx.
    rewrite (K9 x Hx). rewrite (K8 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K7 x Hx).
    rewrite (K6 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K5 x Hx).
    rewrite (K4 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K3 x Hx).
    rewrite (K2 x) by (revert Hx; unfold hk; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx).
  Qed.

  Lemma phase3 : forall (K : nat) regs m,
    getr regs 2 = Z_to_bv 64 (usp - 112) -> getr regs 8 = Z_to_bv 64 n -> getr regs 9 = Z_to_bv 64 udata ->
    getr regs 19 = Z_to_bv 64 n -> getr regs 20 = Z_to_bv 64 Bv ->
    getr regs 21 = Z_to_bv 64 (n - Z.of_nat K * Bv) -> getr regs 26 = Z_to_bv 64 4294967295 ->
    getr regs 27 = Z_to_bv 64 NX ->
    MINV sp M0 m -> Z.of_nat K * Bv <= n < (Z.of_nat K + 1) * Bv ->
    exists r m', msteps USEGS (mkst regs (0x14418 : word) m rom) (mkst r (0x144c4 : word) m' rom)
      /\ MINV sp M0 m' /\ lkeeps hk regs r /\ getr r 2 = Z_to_bv 64 (usp - 112).
  Proof using fx mem sp data n M0 rom HU Bv HBv. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @data; @n; @M0; @rom; @HU; @Bv;
    @HBv]).
    intros K regs m R2 R8 R9 R19 R20 R21 R26 R27 HM HK.
    ranges. pose proof (minv_ld0_ mem sp data n M0 HU m HM) as L0.
    destruct K as [|k].
    -
      change (Z.of_nat 0) with 0 in *. rewrite Z.mul_0_l, Z.sub_0_r in R21.
      assert (S1 : exists r, msteps USEGS (mkst regs (0x14418 : word) m rom) (mkst r (0x14464 : word) m rom)
        /\ getr r 11 = Z_to_bv 64 0 /\ getr r 10 = Z_to_bv 64 1
        /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 udata
        /\ getr r 19 = Z_to_bv 64 n /\ getr r 21 = Z_to_bv 64 n /\ getr r 26 = Z_to_bv 64 4294967295
        /\ lkeeps hk regs r).
      { eexists. split.
        - stepb_ft F_143b8 D_143b8 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_143bc D_143bc.
          ld0 F_143c0 D_143c0 L0.
          stepz F_143c4 D_143c4.
          apply mst_refl.
        - unfold hk. post. }
      destruct S1 as (r1 & M1 & A11 & A10 & A2 & A8 & A9 & A19 & A21 & A26 & K1).
      rewrite <- harness_adler_init in A10. change (@nil Z) with (D 0) in A10.
      destruct (adl_tail r1 m 0 A11 A10 A2 A8 A9 A19 ltac:(rewrite Z.sub_0_r; exact A21) A26 HM ltac:(lia) ltac:(lia))
        as (r2 & m2 & M2 & HM2 & K2 & X2).
      exists r2, m2. split; [eapply msteps_trans; [exact M1 | exact M2]|].
      split; [exact HM2|]. split; [eapply lkeeps_trans; [exact K1 | exact K2] | exact X2].
    -
      assert (Hk : 0 + Bv + Z.of_nat k * Bv <= n < 0 + Bv + (Z.of_nat k + 1) * Bv) by (rewrite Nat2Z.inj_succ in HK; lia).
      assert (S1 : exists r, msteps USEGS (mkst regs (0x14418 : word) m rom) (mkst r (0x14430 : word) m rom)
        /\ ARH sp data n Bv (n - Z.of_nat (S k) * Bv) NX r 0 1 /\ lkeeps hk regs r).
      { eexists. split.
        - stepb_tk F_143b8 D_143b8 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_143c8 D_143c8.
          ld0 F_143cc D_143cc L0.
          apply mst_refl.
        - unfold ARH, hk. post. }
      destruct S1 as (r1 & M1 & HR1 & K1).
      rewrite <- harness_adler_init in HR1. change (@nil Z) with (D 0) in HR1.
      destruct (adl_loop (n - Z.of_nat (S k) * Bv) k r1 m 0 HR1 HM ltac:(lia) Hk)
        as (r2 & m2 & M2 & HM2 & K2 & V11 & V10 & V2 & V8 & V9 & V19 & V20 & V21 & V26 & V27).
      replace (0 + Bv + Z.of_nat k * Bv) with (Z.of_nat (S k) * Bv) in V11, V10 by lia.
      destruct (adl_tail r2 m2 (Z.of_nat (S k) * Bv) V11 V10 V2 V8 V9 V19 V21 V26 HM2 ltac:(lia) ltac:(lia))
        as (r3 & m3 & M3 & HM3 & K3 & X3).
      exists r3, m3. split; [eapply msteps_trans; [exact M1 |]; eapply msteps_trans; [exact M2 | exact M3]|].
      split; [exact HM3|]. split; [| exact X3].
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2 | exact K3].
  Qed.
End PHASE3.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzzD.

Module S0UFuzz.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import Tgt_checksum_fuzzer_ubsan.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac FuzzLib FuzzZ FuzzCk
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface S0UFuzzStmt S0UFuzz_adler UbsanCrcWalks.S0UFuzz_crc S0UFuzz_cop
  S0UFuzz_gen S0UFuzz_comb S0UFuzz_adlc S0UFuzzA S0UFuzzB S0UFuzzC S0UFuzzD.
Import LiaFast.
Import CkTables CkModel CkMathCrc CkMathAdler CkHarness.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac xfer K H H2 :=
  lazymatch type of K with keeps_cs ?ra ?rb =>
    lazymatch type of H with getr _ ?i = ?v =>
      assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
    end
  end.
Ltac retok := apply ret_ok_even; reflexivity.

Lemma chunk_arith : forall n b q, 1 <= b -> 0 <= n -> q = n / b ->
  (0 + q * b <= n < 0 + (q + 1) * b) /\ n mod b = n - q * b /\ 0 <= q * b.
Proof using . ltac2:(PinC.pin_clear []).
  intros n b q Hb Hn Hq.
  pose proof (Z.div_mod n b ltac:(lia)) as E. pose proof (Z.mod_pos_bound n b ltac:(lia)) as R.
  assert (Hq0 : 0 <= q) by (rewrite Hq; apply Z.div_pos; lia).
  rewrite <- Hq in E. nia.
Qed.

Section MAIN.
  Variables (mem : word -> option byte) (sp ret : word) (rom : word -> option byte).
  Hypothesis Hret : ret_ok ret.
  Hypothesis Hsp : FR <= bv_unsigned sp.
  Hypothesis Hstk : store_ok USEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true.
  Hypothesis Himg : img_ok mem.

  #[local] Abbreviation usp := (bv_unsigned sp).
  #[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
  #[local] Abbreviation M13r := (m13 mem (bv_unsigned sp)).

  Lemma keeps_cs_of : forall regs r,
    lkeeps hk regs r -> getr r 1 = getr regs 1 -> getr r 2 = getr regs 2 -> getr r 8 = getr regs 8 ->
    getr r 9 = getr regs 9 -> getr r 18 = getr regs 18 -> getr r 19 = getr regs 19 ->
    getr r 20 = getr regs 20 -> getr r 21 = getr regs 21 -> getr r 22 = getr regs 22 ->
    getr r 23 = getr regs 23 -> getr r 24 = getr regs 24 -> getr r 25 = getr regs 25 ->
    getr r 26 = getr regs 26 -> getr r 27 = getr regs 27 -> keeps_cs regs r.
  Proof using sp rom. ltac2:(PinC.pin_clear [@sp; @rom]).
    intros regs r K E1 E2 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 x Hx. cbv [callee_saved In] in Hx.
    repeat (destruct Hx as [<-|Hx]; [ first [ assumption | apply K; cbv [hk In]; (first [solve [liafast_keep_section; tauto] | tauto]) ] |]).
    destruct Hx.
  Qed.

  Lemma M13_slots : forall regs,
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 8)) 8 = Some (W8 (getr regs 1)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 16)) 8 = Some (W8 (getr regs 8)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 24)) 8 = Some (W8 (getr regs 9)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 32)) 8 = Some (W8 (getr regs 18)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 40)) 8 = Some (W8 (getr regs 19)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 48)) 8 = Some (W8 (getr regs 20)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 56)) 8 = Some (W8 (getr regs 21)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 64)) 8 = Some (W8 (getr regs 22)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 72)) 8 = Some (W8 (getr regs 23)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 80)) 8 = Some (W8 (getr regs 24)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 88)) 8 = Some (W8 (getr regs 25)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 96)) 8 = Some (W8 (getr regs 26)) /\
    rdn USEGS (M13r regs) (Z_to_bv 64 (usp - 104)) 8 = Some (W8 (getr regs 27)).
  Proof using mem sp Hsp. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp]).
    intros regs. pose proof (u64_range sp). unfold FR in Hsp. unfold m13.
    repeat split; rdn_solve.
  Qed.

  Lemma ro_apart : RO_HI <= usp - 240 \/ usp <= RO_LO.
  Proof using mem sp Hsp Hstk Himg. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk; @Himg]).
    pose proof (u64_range sp). unfold FR in Hsp, Hstk.
    destruct (store_ok_off_ro mem (usp - 240) (Z.to_nat 240) Hstk ltac:(lia)
                ltac:(change (Z.of_nat (Z.to_nat 240)) with 240; lia) ltac:(change (Z.of_nat (Z.to_nat 240)) with 240; lia) Himg);
      change (Z.of_nat (Z.to_nat 240)) with 240 in *; lia.
  Qed.

  Lemma stk112 : store_ok USEGS mem (Z_to_bv 64 (usp - 112)) 112 = true.
  Proof using mem sp Hsp Hstk. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk]).
    pose proof (u64_range sp). unfold FR in Hsp, Hstk.
    eapply (store_ok_sub USEGS mem (Z_to_bv 64 (usp - 240)) _ (Z.to_nat 240) 112%nat);
      [ u_norm; change (Z.of_nat (Z.to_nat 240)) with 240; lia | exact Hstk | u_norm; lia
      | u_norm; change (Z.of_nat (Z.to_nat 240)) with 240; change (Z.of_nat 112) with 112; lia ].
  Qed.

  Lemma M13_img : forall regs, img_ok (M13r regs).
  Proof using mem sp Hsp Hstk Himg. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk; @Himg]).
    intros regs. pose proof (u64_range sp). unfold FR in Hsp.
    apply m13_img; [lia | apply stk112 | exact Himg].
  Qed.

  Lemma M13_frame : forall regs, frame_mod mem (M13r regs) (FRR sp).
  Proof using mem sp Hsp. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp]).
    intros regs. pose proof (u64_range sp). unfold FR in Hsp.
    eapply frame_mod_weaken; [| apply m13_frame; lia].
    intros a [Ha _]. cbn [outside]. split; [|exact I]. unfold FRR, FR, in_rng in *. rewrite !u64_lit in Ha |- * by lia. lia.
  Qed.

  Lemma fm_sub : forall m m' z k, frame_mod m m' [(Z_to_bv 64 z, k)] -> usp - 240 <= z -> z + k <= usp -> 0 <= k ->
    frame_mod m m' (FRR sp).
  Proof using sp Hsp. ltac2:(PinC.pin_clear [@sp; @Hsp]).
    intros m m' z k Hf Hlo Hhi Hk. pose proof (u64_range sp). unfold FR in Hsp.
    eapply frame_mod_weaken; [| exact Hf].
    intros a [Ha _]. cbn [outside]. split; [|exact I]. unfold FRR, FR, in_rng in *. rewrite !u64_lit in Ha |- * by lia. lia.
  Qed.

  Lemma slot_ok : forall m z, mem_grows mem m -> usp - 240 <= z -> z + 8 <= usp -> store_ok USEGS m (Z_to_bv 64 z) 8 = true.
  Proof using mem sp Hsp Hstk. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk]).
    intros m z Hg Hlo Hhi. eapply (stk_ok8 mem); [exact Hstk | exact Hsp | exact Hg | unfold FR; lia | lia].
  Qed.

  Lemma callee_ok : forall m (k : nat), mem_grows mem m -> Z.of_nat k <= 128 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112 - Z.of_nat k)) k = true.
  Proof using mem sp Hsp Hstk. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk]).
    intros m k Hg Hk. pose proof (u64_range sp). unfold FR in Hsp, Hstk.
    eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub USEGS mem (Z_to_bv 64 (usp - 240)) _ (Z.to_nat 240) k);
      [ u_norm; change (Z.of_nat (Z.to_nat 240)) with 240; lia | exact Hstk | u_norm; lia
      | u_norm; change (Z.of_nat (Z.to_nat 240)) with 240; lia ].
  Qed.

  Lemma img_frame : forall m m', img_ok m -> frame_mod m m' (FRR sp) -> img_ok m'.
  Proof using mem sp Hsp Hstk Himg. ltac2:(PinC.pin_clear [@mem; @sp; @Hsp; @Hstk; @Himg]).
    intros m m' Hi [Ho _] i Hri. pose proof (u64_range sp). pose proof ro_apart. unfold FR in Hsp.
    rewrite Ho; [apply Hi; exact Hri|].
    cbn [outside FRR]. split; [|exact I]. unfold FRR, FR, in_rng, RO_LO, RO_HI in *. rewrite !u64_lit by lia. lia.
  Qed.

  Lemma slot_frame : forall m m' z k s, frame_mod m m' [(Z_to_bv 64 z, k)] -> usp - 240 <= z -> z + k <= usp - 112 -> 0 <= k ->
    usp - 112 <= s -> s + 8 <= usp -> rdn USEGS m' (Z_to_bv 64 s) 8 = rdn USEGS m (Z_to_bv 64 s) 8.
  Proof using sp Hsp. ltac2:(PinC.pin_clear [@sp; @Hsp]).
    intros m m' z k s Hf Hlo Hhi Hk Hs1 Hs2. pose proof (u64_range sp). unfold FR in Hsp.
    apply (frame_mod_rdn USEGS m m' _ 8 (Z_to_bv 64 s) Hf).
    - intros i Hi. cbn [outside]. split; [|exact I]. unfold in_rng. rewrite (u64_lit s) by lia. rewrite !u64_lit by lia.
      change (Z.of_nat 8) with 8 in Hi. lia.
    - rewrite u64_lit by lia. change (Z.of_nat 8) with 8. lia.
  Qed.

  Lemma prefix_run : forall regs (data : word) (n : Z),
    getr regs 2 = sp -> getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
    exists r m4,
      msteps USEGS (mkst regs (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst r (BV 64
        Symbols.Ubsan.s_LLVMFuzzerTestOneInput_p64 : word) m4 rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ getr r 8 = Z_to_bv 64 n /\ getr r 9 = Z_to_bv 64 (bv_unsigned data)
      /\ getr r 10 = Z_to_bv 64 1 /\ getr r 19 = Z_to_bv 64 0
      /\ lkeeps hk regs r
      /\ frame_mod (M13r regs) m4 [(Z_to_bv 64 (usp - 240), 128%Z)]
      /\ frame_mod mem m4 (FRR sp) /\ img_ok m4
      /\ (forall s, usp - 112 <= s -> s + 8 <= usp -> rdn USEGS m4 (Z_to_bv 64 s) 8 = rdn USEGS (M13r regs) (Z_to_bv 64 s) 8).
  Proof using fx mem sp rom Hsp Hstk Himg. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @rom; @Hsp; @Hstk; @Himg]).
    intros regs data n R2 R10 R11. pose proof (u64_range sp). pose proof Hsp as Hsp'. unfold FR in Hsp'.
    assert (R2' : getr regs 2 = Z_to_bv 64 usp) by (rewrite R2; apply word_zv).
    pose proof (M13_frame regs) as HMf. pose proof (M13_img regs) as HMi.
    destruct (prologue_run mem sp rom Hsp Hstk regs data n R2' R10 R11)
      as (r1 & M1 & P1 & P2 & P8 & P9 & P10 & P11 & P12 & K1).
    destruct (u0_crc32_null r1 (M13r regs) rom (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput_p50 : word) (usp - 112) P1
      ltac:(retok) P2 P11 ltac:(lia)
                ltac:(replace (usp - 112 - 112) with (usp - 112 - Z.of_nat 112) by lia;
                      apply callee_ok; [apply m13_grows | change (Z.of_nat 112) with 112; lia]))
      as (r2 & m2 & M2 & V2 & K2 & F2).
    xfer K2 P2 Q2. xfer K2 P8 Q8. xfer K2 P9 Q9.
    assert (Hf2 : frame_mod mem m2 (FRR sp)).
    { eapply frame_mod_trans_same; [exact HMf|]. eapply fm_sub; [exact F2 | lia | lia | lia]. }
    destruct (segB rom r2 m2 _ V2) as (r3 & M3 & A1 & A19 & A10 & A11 & A12 & A2 & A8 & A9 & K3).
    rewrite Q2 in A2. rewrite Q8 in A8. rewrite Q9 in A9.
    destruct (u0_adler32_null r3 m2 rom (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput_p64 : word) (usp - 112) A1
      ltac:(retok) A2 A11 A12 ltac:(lia)
                ltac:(replace (usp - 112 - 128) with (usp - 112 - Z.of_nat 128) by lia;
                      apply callee_ok; [exact (proj2 Hf2) | change (Z.of_nat 128) with 128; lia]))
      as (r4 & m4 & M4 & V4 & K4 & F4).
    replace (usp - 112 - 128) with (usp - 240) in F4 by lia.
    xfer K4 A2 B2. xfer K4 A8 B8. xfer K4 A9 B9. xfer K4 A19 B19.
    assert (Hf4 : frame_mod mem m4 (FRR sp)).
    { eapply frame_mod_trans_same; [exact Hf2|]. eapply fm_sub; [exact F4 | lia | lia | lia]. }
    exists r4, m4. split.
    { eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|]. exact M4. }
    split; [exact B2|]. split; [exact B8|]. split; [rewrite B9; apply word_zv|]. split; [exact V4|]. split; [exact B19|].
    split.
    { intros x Hx. rewrite (K4 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K3 x Hx).
      rewrite (K2 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). apply (K1 x Hx). }
    split.
    { eapply frame_mod_trans_same.
      - eapply frame_mod_weaken; [| exact F2].
        intros a [Ha _]. cbn [outside]. split; [|exact I]. unfold in_rng in *. rewrite !u64_lit in Ha |- * by lia. lia.
      - exact F4. }
    split; [exact Hf4|]. split; [exact (img_frame mem m4 Himg Hf4)|].
    intros s Hs1 Hs2.
    rewrite (slot_frame m2 m4 (usp - 240) 128 s F4) by lia.
    apply (slot_frame (M13r regs) m2 (usp - 112 - 112) 112 s F2); lia.
  Qed.

  Lemma fuzz_trivial : forall regs (data : word) (n : Z),
    getr regs 1 = ret -> getr regs 2 = sp -> getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
    1 <= bv_unsigned data -> 0 <= n < two64 -> (n = 0 \/ 1048576 < n) ->
    exists regs' mem',
      msteps USEGS (mkst regs (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst regs' ret mem' rom)
      /\ keeps_cs regs regs' /\ getr regs' 10 = Z_to_bv 64 0 /\ frame_mod mem mem' (FRR sp).
  Proof using fx mem sp ret rom Hret Hsp Hstk Himg. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @ret; @rom; @Hret; @Hsp;
    @Hstk; @Himg]).
    intros regs data n R1 R2 R10 R11 Hdata Hn Hout. pose proof (u64_range sp). pose proof (u64_range data).
    destruct (prefix_run regs data n R2 R10 R11) as (r4 & m4 & M4 & B2 & B8 & B9 & B10 & B19 & K4 & F4 & Hf4 & Hi4 & SL).
    destruct (segC_out rom r4 m4 (bv_unsigned data) n B9 B8 ltac:(lia) Hn Hout) as (r5 & M5 & C2 & K5).
    rewrite B2 in C2.
    pose proof (M13_slots regs) as (E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27).
    destruct (epilogue_run sp ret rom Hret r5 m4 (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18)
                (getr regs 19) (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24)
                (getr regs 25) (getr regs 26) (getr regs 27) C2 R1
                ltac:(rewrite SL by lia; exact E1) ltac:(rewrite SL by lia; exact E8)
                ltac:(rewrite SL by lia; exact E9) ltac:(rewrite SL by lia; exact E18)
                ltac:(rewrite SL by lia; exact E19) ltac:(rewrite SL by lia; exact E20)
                ltac:(rewrite SL by lia; exact E21) ltac:(rewrite SL by lia; exact E22)
                ltac:(rewrite SL by lia; exact E23) ltac:(rewrite SL by lia; exact E24)
                ltac:(rewrite SL by lia; exact E25) ltac:(rewrite SL by lia; exact E26)
                ltac:(rewrite SL by lia; exact E27))
      as (r6 & M6 & Q10 & Z1 & Z2 & Z8 & Z9 & Z18 & Z19 & Z20 & Z21 & Z22 & Z23 & Z24 & Z25 & Z26 & Z27 & K6).
    exists r6, m4. split; [|split; [|split]].
    - eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. exact M6.
    - apply keeps_cs_of; try assumption.
      + intros x Hx. rewrite (K6 x Hx). rewrite (K5 x Hx). apply (K4 x Hx).
      + rewrite Z2, R2. symmetry. apply word_zv.
    - exact Q10.
    - exact Hf4.
  Qed.

  Lemma fuzz_main : forall regs (data : word) (n : Z),
    getr regs 1 = ret -> getr regs 2 = sp -> getr regs 10 = data -> getr regs 11 = Z_to_bv 64 n ->
    1 <= n <= 1048576 -> 1 <= bv_unsigned data -> bv_unsigned data + n < 2 ^ 64 ->
    (forall i, 0 <= i < n -> exists b : byte, rdn USEGS mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b]) ->
    bv_unsigned data + n <= usp - 240 ->
    exists regs' mem',
      msteps USEGS (mkst regs (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput : word) mem rom) (mkst regs' ret mem' rom)
      /\ keeps_cs regs regs' /\ getr regs' 10 = Z_to_bv 64 0 /\ frame_mod mem mem' (FRR sp).
  Proof using fx mem sp ret rom Hret Hsp Hstk Himg. ltac2:(PinC.pin_clear [@fx; @mem; @sp; @ret; @rom; @Hret; @Hsp;
    @Hstk; @Himg]).
    intros regs data n R1 R2 R10 R11 Hn Hdata Hnw Hrd Hapart.
    pose proof (u64_range sp). pose proof (u64_range data). pose proof Hsp as Hsp'. unfold FR in Hsp'.
    pose proof ro_apart as Hro.
    set (udata := bv_unsigned data) in *.
    destruct (prefix_run regs data n R2 R10 R11) as (r4 & m4 & M4 & B2 & B8 & B9 & B10 & B19 & K4 & F4 & Hf4 & Hi4 & SL).
    fold udata in B9.
    destruct (Hrd 0 ltac:(lia)) as [bb Hbb]. rewrite Z.add_0_r in Hbb.
    assert (Hb0 : bv_unsigned bb = hb0 mem data) by (unfold hb0; symmetry; exact (byte_at_rdn USEGS mem udata bb Hbb)).
    assert (Hbb' : rdn USEGS m4 (Z_to_bv 64 udata) 1 = Some [bb]).
    { rewrite <- Hbb. apply (frame_mod_rdn USEGS mem m4 (FRR sp) 1 (Z_to_bv 64 udata) Hf4).
      - intros i Hi. cbn [outside FRR]. split; [|exact I]. unfold in_rng, FR.
        rewrite (u64_lit udata) by lia. rewrite !u64_lit by lia. lia.
      - rewrite u64_lit by lia. change (Z.of_nat 1) with 1. lia. }
    remember (hB mem data) as Bv eqn:HBv.
    pose proof (hB_range mem data) as HBr. rewrite <- HBv in HBr.
    destruct (segC_in sp rom Hsp r4 m4 udata n (Z_to_bv 64 1) bb (hb0 mem data) Bv B9 B8 B2 B10 B19
                ltac:(lia) ltac:(lia) Hn
                ltac:(apply slot_ok; [exact (proj2 Hf4) | lia | lia]) Hbb' Hb0 ltac:(rewrite HBv; reflexivity))
      as (r5 & M5 & C1 & C10 & C18 & C19 & C20 & C26 & C2 & C8 & C9 & K5).
    set (M0 := wbytes m4 (Z_to_bv 64 (usp - 112)) (word_to_le_bytes 8 (Z_to_bv 64 1))) in M5.
    assert (HU : u0H mem sp data n M0).
    { constructor.
      - exact Hn.
      - exact Hdata.
      - exact Hnw.
      - lia.
      - exact Hrd.
      - exact Hstk.
      - exact Himg.
      - exact Hapart.
      - subst M0. apply fm_w8; [exact Hsp | exact Hf4 | unfold FR; lia | lia].
      - subst M0. apply img_ok_wbytes; [exact Hi4 | |]; rewrite lenW8; change (Z.of_nat 8) with 8; u_norm;
          unfold RO_LO, RO_HI in *; lia.
      - subst M0. rdn_solve. }
    pose proof (minv_M0_ mem sp data n M0 HU) as HM.
    assert (HM0i : img_ok M0) by exact (UM0i _ _ _ _ _ HU).
    destruct (u0_crc32_combine_gen r5 M0 rom (BV 64 Symbols.Ubsan.s_LLVMFuzzerTestOneInput_pa0 : word) Bv C1
      ltac:(retok) C10 ltac:(lia) HM0i)
      as (r6 & M6 & V6 & K6).
    remember (crc32_combine_gen Bv) as OPv eqn:HOPv.
    pose proof (OPv_range Bv OPv HOPv) as HOPr.
    xfer K6 C2 D2'. xfer K6 C8 D8. xfer K6 C9 D9. xfer K6 C18 D18. xfer K6 C19 D19. xfer K6 C20 D20. xfer K6 C26 D26.
    destruct (segD rom r6 M0 OPv n V6 D8 D19 HOPr Hn)
      as (r7 & M7 & E27 & E22 & E19 & E24 & E21 & E2 & E8 & E9 & E18 & E20 & E26 & K7).
    rewrite D2' in E2. rewrite D9 in E9. rewrite D18 in E18. rewrite D20 in E20. rewrite D26 in E26.
    remember (Z.to_nat (n / Bv)) as k eqn:Hkdef.
    assert (Hk : Z.of_nat k = n / Bv) by (rewrite Hkdef, Z2Nat.id; [reflexivity | apply Z.div_pos; lia]).
    destruct (chunk_arith n Bv (Z.of_nat k) ltac:(lia) ltac:(lia) Hk) as (Hkb & Hmod & Hk0).
    pose proof harness_crc_init as HCI. rewrite <- (HD_0 mem data) in HCI.
    assert (HCRH : CRH sp data n Bv OPv r7 0 (crc32_spec 0 (HD mem data 0))).
    { rewrite HCI. unfold CRH. fold udata. repeat split; assumption. }
    destruct (crc_loop mem sp data n M0 rom HU Bv OPv HBv HOPv k r7 M0 0 HCRH HM ltac:(lia) Hkb)
      as (r8 & m8 & M8 & HM8 & K8 & F11 & F18 & F2 & F8 & F9 & F19 & F20 & F22 & F26).
    rewrite Z.add_0_l in F11, F18.
    assert (Hoffq : 0 <= Z.of_nat k * Bv <= n) by lia.
    destruct (phase2 mem sp data n M0 rom HU Bv HBv r8 m8 (Z.of_nat k * Bv)
                F11 F18 F2 F8 F9 F19 F20 F22 F26 HM8 Hoffq ltac:(lia) Hmod)
      as (r9 & m9 & M9 & HM9 & K9 & G2 & G8 & G9 & G19 & G20 & G21 & G26 & G27).
    destruct (phase3 mem sp data n M0 rom HU Bv HBv k r9 m9 G2 G8 G9 G19 G20 G21 G26 G27 HM9 ltac:(lia))
      as (r10 & m10 & M10 & HM10 & K10 & J2).
    pose proof (M13_slots regs) as (S1 & S8 & S9 & S18 & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27).
    assert (SL0 : forall s, usp - 104 <= s -> s + 8 <= usp ->
              rdn USEGS m10 (Z_to_bv 64 s) 8 = rdn USEGS (M13r regs) (Z_to_bv 64 s) 8).
    { intros s Hs1 Hs2. rewrite (minv_slot_ mem sp data n M0 HU m10 s HM10) by lia.
      subst M0. rewrite rdn_wbytes_out_Z; [apply SL; lia|].
      rewrite lenW8. change (Z.of_nat 8) with 8. lia. }
    destruct (epilogue_run sp ret rom Hret r10 m10 (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18)
                (getr regs 19) (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24)
                (getr regs 25) (getr regs 26) (getr regs 27) J2 R1
                ltac:(rewrite SL0 by lia; exact S1) ltac:(rewrite SL0 by lia; exact S8)
                ltac:(rewrite SL0 by lia; exact S9) ltac:(rewrite SL0 by lia; exact S18)
                ltac:(rewrite SL0 by lia; exact S19) ltac:(rewrite SL0 by lia; exact S20)
                ltac:(rewrite SL0 by lia; exact S21) ltac:(rewrite SL0 by lia; exact S22)
                ltac:(rewrite SL0 by lia; exact S23) ltac:(rewrite SL0 by lia; exact S24)
                ltac:(rewrite SL0 by lia; exact S25) ltac:(rewrite SL0 by lia; exact S26)
                ltac:(rewrite SL0 by lia; exact S27))
      as (r12 & M12 & Q10 & Z1 & Z2 & Z8 & Z9 & Z18 & Z19 & Z20 & Z21 & Z22 & Z23 & Z24 & Z25 & Z26 & Z27 & K12).
    exists r12, m10. split; [|split; [|split]].
    - eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
      eapply msteps_trans; [exact M7|]. eapply msteps_trans; [exact M8|]. eapply msteps_trans; [exact M9|].
      eapply msteps_trans; [exact M10|]. exact M12.
    - apply keeps_cs_of; try assumption.
      + intros x Hx.
        rewrite (K12 x Hx). rewrite (K10 x Hx). rewrite (K9 x Hx). rewrite (K8 x Hx).
        rewrite (K7 x Hx). rewrite (K6 x) by (revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite (K5 x Hx). apply (K4 x Hx).
      + rewrite Z2, R2. symmetry. apply word_zv.
    - exact Q10.
    - exact (minv_total_ mem sp data n M0 HU m10 HM10).
  Qed.
End MAIN.


Theorem u0_fuzz : u0_fuzz_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @mem; @rom; @ret; @sp; @Hret; @Hsp; @Hstk; @Himg]).
  intros regs mem rom ret sp data n R1 Hret R2 R10 R11 Hn Hdata Hnw Hsp Hrd Hstk Hapart Himg.
  pose proof (u64_range data).
  assert (Hnr : 0 <= n < two64) by lia.
  change [(Z_to_bv 64 (bv_unsigned sp - 240), 240%Z)] with (FRR sp).
  pose proof (img_ok_of_hyp mem Himg) as Himg'.
  destruct (Z.le_gt_cases 1 n) as [H1|H1]; [destruct (Z.le_gt_cases n 1048576) as [H2|H2]|].
  -
    exact (fuzz_main mem sp ret rom Hret Hsp Hstk Himg' regs data n R1 R2 R10 R11 ltac:(lia) Hdata Hnw
             ltac:(apply Hrd; lia) ltac:(apply Hapart; lia)).
  - apply (fuzz_trivial mem sp ret rom Hret Hsp Hstk Himg' regs data n R1 R2 R10 R11 Hdata Hnr). lia.
  - apply (fuzz_trivial mem sp ret rom Hret Hsp Hstk Himg' regs data n R1 R2 R10 R11 Hdata Hnr). lia.
Qed.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Ltac xfer K H H2 :=
  lazymatch type of K with keeps_cs ?ra ?rb =>
    lazymatch type of H with getr _ ?i = ?v =>
      assert (H2 : getr rb i = v) by (rewrite (K i) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H)
    end
  end.
Ltac retok := apply ret_ok_even; reflexivity.
End S0UFuzz.
