(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_crcA.v (lines 1-397),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 11 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_crcB.v (lines 1-312),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 8 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_crcC.v (lines 1-304),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 10 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_crcD.v (lines 1-289),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 9 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: ported to the S0 walk form at the UBSan build (steps over
   Tgt_checksum_fuzzer_ubsan's loaded segments in place of run_segments and a run context, each statement generic in the
   FP state, U0 names as S0U), module paths pointing at the kept copies in asan_agrees_alloc_forced_only (CatSim at
   AS.CatSim), from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_crc.v (lines 1-531),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 19 section lemmas; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_crcA.v,
   sha256 3058d26436d700534082cf3ad7fe386c4a6aa0418e7671df8b8d30225ef2c17d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_crcB.v,
   sha256 6e9af7659480cf41aa24b36c0fab44bb0f59e78a4a1ef8eaf88aa388f6ed3c5d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_crcC.v,
   sha256 af27c136cdb5cb2aa2e1c88ea5d17ce83747e05ad6ca16dbb78bab5c6e7f8ba5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_crcD.v,
   sha256 cec143016cb6b349009056f30c737f30cd82960621ffa7d8631d6d76d62c7b5b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0UFuzz_crc.v,
   sha256 af28e9a345446b0b09f3f2c3561292ec3c48fd3ce92089c186499113fe27c358. *)
(* 5 modules, each named after the file that it was; other files name them UbsanCrcWalks.<module>. What they hold:
   - crc32 and crc32_z in the UBSan image: S0UFuzz_crcA, S0UFuzz_crcB, S0UFuzz_crcC, S0UFuzz_crcD, S0UFuzz_crc.
   The walks of crc32's combine functions in this image are in UbsanAdlerWalksAndFuzzTarget.v. *)
From LinuxProcessSemantics Require LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec WalkBasicsAndTraceLemmas_StepTac Hoare WalkBasicsAndChecksumLemmas StoreOk
  WalkBasics TraceLemmas_Files FuzzLib FuzzZ FuzzCk FuzzMem S0UFuzzBase S0UFuzz_code FuzzCrcLib LiaFast S0UFuzzCrcLibU
  S0UFuzzIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module S0UFuzz_crcA.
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
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzCrcLib.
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
#[local] Opaque ctab btab crc_byte.

Definition UKB : list reg := [2; 3; 4]%bv.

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

Section CRCA.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof using m BA adr0 len0 Hrd Hba. ltac2:(PinC.pin_clear [@m; @BA; @adr0; @len0; @Hrd; @Hba; @Himg]).
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb |]. rewrite (rdn_byte_at_v USEGS m a b Hb), Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof using . ltac2:(PinC.pin_clear [@Himg]). intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  Ltac srli8 F D cv := stepi F D; znorm; rewrite (zv_srli cv 8) by crc_rng.

  Ltac fold_crc :=
    match goal with |- context [Z_to_bv 64 (Z.lxor (Z.shiftr ?c 8) (ctab (Z.land (Z.lxor ?b ?c) 255)))] =>
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor b c) 255))) with (crc_byte c b) end.

  Ltac notrap F D := stepb_ft F D ltac:(zcond).


  Lemma t1u_body : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14c68 : word) m rom) (mkst r (0x14c94 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 16 = Z_to_bv 64 (a + 1)
      /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a)) /\ getr r 13 = Z_to_bv 64 (-1)
      /\ getr r 12 = getr regs 12
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a R10 R11 R14 R13 Hc Ha.
    destruct (rd1 a Ha) as (b & Hb & Eb).
    eexists. split.
    - notrap F_14c08 D_14c08.
      lbu_pl F_14c0c D_14c0c Hb Eb.
      stepz F_14c10 D_14c10. stepz F_14c14 D_14c14. stepz F_14c18 D_14c18. stepz F_14c1c D_14c1c.
      lwu_ctab F_14c20 D_14c20 (Z.land (Z.lxor (BA a) c) 255).
      stepz F_14c24 D_14c24.
      srli8 F_14c28 D_14c28 c.
      stepz F_14c2c D_14c2c. fold_crc.
      stepz F_14c30 D_14c30.
      apply mst_refl.
    - post.
  Qed.

  Lemma t1u_loop : forall (k : nat) regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 12 = Z_to_bv 64 (a + Z.of_nat (S k)) ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14c68 : word) m rom) (mkst r (0x14c98 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (S k)))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs c a R10 R11 R14 R13 R12 Hc Ha Hk.
    - destruct (t1u_body regs c a R10 R11 R14 R13 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S13 & S12 & K1).
      rewrite R12 in S12.
      eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_14c34 D_14c34 ltac:(zcond).
        apply mst_refl.
      + gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
      + solve_kb.
    - destruct (t1u_body regs c a R10 R11 R14 R13 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S13 & S12 & K1).
      rewrite R12 in S12.
      assert (S12' : getr r1 12 = Z_to_bv 64 (a + 1 + Z.of_nat (S k))) by (rewrite S12; zbv).
      destruct (IH r1 (crc_byte c (BA a)) (a + 1) S10 S11 S14 S13 S12' ltac:(crc_rng) ltac:(lia) ltac:(lia))
        as (r2 & M2 & T14 & K2).
      exists r2. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_14c34 D_14c34 ltac:(zcond).
        exact M2.
      + rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
      + solve_kb.
  Qed.


  Lemma t8u_h1 : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14afc : word) m rom) (mkst r (0x14bb8 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 7) /\ getr r 17 = Z_to_bv 64 a
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))) (BA (a + 3)))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2)
      /\ getr r 12 = getr regs 12 /\ getr r 16 = getr regs 16
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a R10 R11 R14 R13 R15 Hc Ha Ha8.
    destruct (rd1 a ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - notrap F_14a9c D_14a9c.
      stepz F_14aa0 D_14aa0.
      stepz F_14aa4 D_14aa4. notrap F_14aa8 D_14aa8.
      stepz F_14aac D_14aac. notrap F_14ab0 D_14ab0.
      stepz F_14ab4 D_14ab4. notrap F_14ab8 D_14ab8.
      stepz F_14abc D_14abc. notrap F_14ac0 D_14ac0.
      stepz F_14ac4 D_14ac4. notrap F_14ac8 D_14ac8. notrap F_14acc D_14acc.
      stepz F_14ad0 D_14ad0. notrap F_14ad4 D_14ad4.
      lbu_pl F_14ad8 D_14ad8 Hb0 Eb0.
      lbu_pl F_14adc D_14adc Hb1 Eb1.
      lbu_pl F_14ae0 D_14ae0 Hb2 Eb2.
      lbu_pl F_14ae4 D_14ae4 Hb3 Eb3.
      stepz F_14ae8 D_14ae8. stepz F_14aec D_14aec. stepz F_14af0 D_14af0. stepz F_14af4 D_14af4.
      lwu_ctab F_14af8 D_14af8 (Z.land (Z.lxor (BA a) c) 255).
      srli8 F_14afc D_14afc c.
      stepz F_14b00 D_14b00. fold_crc.
      stepz F_14b04 D_14b04. stepz F_14b08 D_14b08. stepz F_14b0c D_14b0c. stepz F_14b10 D_14b10.
      lwu_ctab F_14b14 D_14b14 (Z.land (Z.lxor (BA (a + 1)) (crc_byte c (BA a))) 255).
      srli8 F_14b18 D_14b18 (crc_byte c (BA a)).
      stepz F_14b1c D_14b1c. fold_crc.
      stepz F_14b20 D_14b20. stepz F_14b24 D_14b24. stepz F_14b28 D_14b28. stepz F_14b2c D_14b2c.
      lwu_ctab F_14b30 D_14b30 (Z.land (Z.lxor (BA (a + 2)) (crc_byte (crc_byte c (BA a)) (BA (a + 1)))) 255).
      srli8 F_14b34 D_14b34 (crc_byte (crc_byte c (BA a)) (BA (a + 1))).
      stepz F_14b38 D_14b38. fold_crc.
      stepz F_14b3c D_14b3c. stepz F_14b40 D_14b40. stepz F_14b44 D_14b44. stepz F_14b48 D_14b48.
      lwu_ctab F_14b4c D_14b4c (Z.land (Z.lxor (BA (a + 3)) (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2)))) 255).
      srli8 F_14b50 D_14b50 (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))).
      stepz F_14b54 D_14b54. fold_crc.
      apply mst_refl.
    - post.
  Qed.

  Lemma t8u_h2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 (a + 7) -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14bb8 : word) m rom) (mkst r (0x14c40 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))) (BA (a + 7)))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15 /\ getr r 16 = getr regs 16 /\ getr r 17 = getr regs 17
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0; @Himg; @Hrd;
    @Hba]).
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (rd1 (a + 4) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 5) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 6) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 7) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - lbu_pl F_14b58 D_14b58 Hb0 Eb0.
      lbu_pl F_14b5c D_14b5c Hb1 Eb1.
      lbu_pl F_14b60 D_14b60 Hb2 Eb2.
      lbu_pl F_14b64 D_14b64 Hb3 Eb3.
      stepz F_14b68 D_14b68. stepz F_14b6c D_14b6c. stepz F_14b70 D_14b70. stepz F_14b74 D_14b74.
      lwu_ctab F_14b78 D_14b78 (Z.land (Z.lxor (BA (a + 4)) c) 255).
      srli8 F_14b7c D_14b7c c.
      stepz F_14b80 D_14b80. fold_crc.
      stepz F_14b84 D_14b84. stepz F_14b88 D_14b88. stepz F_14b8c D_14b8c. stepz F_14b90 D_14b90.
      lwu_ctab F_14b94 D_14b94 (Z.land (Z.lxor (BA (a + 5)) (crc_byte c (BA (a + 4)))) 255).
      srli8 F_14b98 D_14b98 (crc_byte c (BA (a + 4))).
      stepz F_14b9c D_14b9c. fold_crc.
      stepz F_14ba0 D_14ba0. stepz F_14ba4 D_14ba4. stepz F_14ba8 D_14ba8. stepz F_14bac D_14bac.
      lwu_ctab F_14bb0 D_14bb0 (Z.land (Z.lxor (BA (a + 6)) (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5)))) 255).
      srli8 F_14bb4 D_14bb4 (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))).
      stepz F_14bb8 D_14bb8. fold_crc.
      stepz F_14bbc D_14bbc. stepz F_14bc0 D_14bc0. stepz F_14bc4 D_14bc4. stepz F_14bc8 D_14bc8.
      lwu_ctab F_14bcc D_14bcc (Z.land (Z.lxor (BA (a + 7)) (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6)))) 255).
      stepz F_14bd0 D_14bd0.
      srli8 F_14bd4 D_14bd4 (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))).
      stepz F_14bd8 D_14bd8. fold_crc.
      stepz F_14bdc D_14bdc.
      apply mst_refl.
    - post.
  Qed.

  Lemma bl8 : forall a, bl BA a 8 = [BA a; BA (a + 1); BA (a + 2); BA (a + 3); BA (a + 4); BA (a + 5); BA (a + 6); BA (a + 7)].
  Proof using BA. ltac2:(PinC.pin_clear [@BA; @Himg]).
    intros a. cbn [bl].
    repeat match goal with
           | |- (_ :: _) = (_ :: _) => apply (f_equal2 (@cons Z))
           | |- BA _ = BA _ => apply (f_equal BA); lia
           | |- @nil _ = @nil _ => reflexivity
           end.
  Qed.

  Lemma t8u_iter : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14afc : word) m rom) (mkst r (0x14c40 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a 8))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2) /\ getr r 16 = getr regs 16
      /\ getr r 17 = Z_to_bv 64 a
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a n R10 R11 R14 R12 R13 R15 Hc Ha Ha8.
    destruct (t8u_h1 regs c a R10 R11 R14 R13 R15 Hc Ha Ha8) as (r1 & M1 & S10 & S11 & S17 & S14 & S13 & S15 & S12 & S16 & K1).
    rewrite R12 in S12.
    destruct (t8u_h2 r1 _ a n S10 S11 S14 S12 ltac:(crc_rng) Ha Ha8) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & T15 & T16 & T17 & K2).
    exists r2. split; [eapply msteps_trans; [exact M1 | exact M2]|].
    rewrite T13, T15, T16, T17, S13, S15, S16, S17. repeat split; try assumption; try reflexivity.
    - rewrite T14, bl8, crc_bytes8. reflexivity.
    - solve_kb.
  Qed.

  Lemma t8u_loop : forall (q : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    getr regs 16 = Z_to_bv 64 7 ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 ->
    (1 <= q)%nat -> 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8 ->
    exists r, msteps USEGS (mkst regs (0x14afc : word) m rom) (mkst r (0x14c48 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8 * Z.of_nat q)
      /\ getr r 12 = Z_to_bv 64 (n - 8 * Z.of_nat q)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (8 * q)))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    induction q as [|q IH]; intros regs c a n R10 R11 R14 R12 R13 R15 R16 Hc Ha Han Hq Hn; [lia|].
    destruct (t8u_iter regs c a n R10 R11 R14 R12 R13 R15 Hc Ha ltac:(lia))
      as (r1 & M1 & S10 & S11 & S12 & S14 & S13 & S15 & S16 & S17 & K1).
    rewrite R16 in S16.
    destruct (Nat.eq_dec q 0) as [-> | Hq'].
    - eexists. split; [|split; [|split; [|split; [|split]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_14be0 D_14be0 ltac:(zcond).
        stepz F_14be4 D_14be4.
        apply mst_refl.
      + post.
      + post.
      + post.
      + gres. rewrite S14. change (8 * 1)%nat with 8%nat. reflexivity.
      + solve_kb.
    - destruct (IH r1 (crc_bytes c (bl BA a 8)) (a + 8) (n - 8) S10 S11 S14 S12 S13 S15 S16 ltac:(crc_rng) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      exists r2. split; [|split; [|split; [|split; [|split]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_14be0 D_14be0 ltac:(zcond).
        exact M2.
      + exact T10.
      + rewrite T11. zbv.
      + rewrite T12. zbv.
      + rewrite T14. replace (8 * S q)%nat with (8 + 8 * q)%nat by lia.
        rewrite bl_app, crc_bytes_app. change (Z.of_nat 8) with 8. reflexivity.
      + solve_kb.
  Qed.

  Lemma tailBu_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps USEGS (mkst regs (0x14c48 : word) m rom) (mkst r (0x14c98 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split].
      + stepb_tk F_14be8 D_14be8 ltac:(zcond).
        apply mst_refl.
      + rewrite R14. change (Z.to_nat 0) with 0%nat. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x14c68 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 13 = Z_to_bv 64 (-1)
                         /\ getr r 12 = Z_to_bv 64 (a + Z.of_nat (S (Z.to_nat (n - 1))))
                         /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepb_ft F_14be8 D_14be8 ltac:(zcond).
          stepz F_14bec D_14bec.
          stepz F_14bf0 D_14bf0.
          stepb_ft F_14bf4 D_14bf4 ltac:(rwR; rewrite zc_ltu_mod, lxor_m1_64, mod_small_64 by lia; apply Z.ltb_ge; unfold ONES64; lia).
          stepz F_14bf8 D_14bf8.
          stepz F_14bfc D_14bfc.
          stepz F_14c00 D_14c00.
          stepz F_14c04 D_14c04.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S13 & S12 & K1).
      destruct (t1u_loop (Z.to_nat (n - 1)) r1 c a S10 S11 S14 S13 S12 Hc Ha ltac:(lia)) as (r2 & M2 & T14 & K2).
      exists r2. split; [exact M2|]. split; [|solve_kb].
      rewrite T14. replace (S (Z.to_nat (n - 1))) with (Z.to_nat n) by lia. reflexivity.
  Qed.

  Lemma tailu_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps USEGS (mkst regs (0x14ae8 : word) m rom) (mkst r (0x14c98 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.lt_ge_cases n 8) as [Hs | Hb].
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x14c48 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_14a88 D_14a88.
          stepb_tk F_14a8c D_14a8c ltac:(zcond).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & K1).
      destruct (tailBu_run r1 c a n S10 S11 S14 S12 Hc Ha Han Hn) as (r2 & M2 & T14 & K2).
      exists r2. split; [exact M2|]. split; [exact T14 | solve_kb].
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x14afc : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2)
                         /\ getr r 16 = Z_to_bv 64 7 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_14a88 D_14a88.
          stepb_ft F_14a8c D_14a8c ltac:(zcond).
          stepz F_14a90 D_14a90. stepz F_14a94 D_14a94. stepz F_14a98 D_14a98.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & S15 & S16 & K1).
      set (q := Z.to_nat (n / 8)).
      assert (Hq : 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8).
      { subst q. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        pose proof (Z.div_mod n 8 ltac:(lia)). pose proof (Z.mod_pos_bound n 8 ltac:(lia)). lia. }
      destruct (t8u_loop q r1 c a n S10 S11 S14 S12 S13 S15 S16 Hc Ha Han
                  ltac:(subst q; pose proof (Z.div_le_lower_bound n 8 1 ltac:(lia) ltac:(lia)); lia) Hq)
        as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      destruct (tailBu_run r2 _ (a + 8 * Z.of_nat q) (n - 8 * Z.of_nat q) T10 T11 T14 T12 ltac:(crc_rng) ltac:(lia) ltac:(lia) ltac:(lia))
        as (r3 & M3 & U14 & K3).
      exists r3. split; [eapply msteps_trans; [exact M2 | exact M3]|]. split; [|solve_kb].
      rewrite U14. replace (Z.to_nat n) with (8 * q + Z.to_nat (n - 8 * Z.of_nat q))%nat by lia.
      rewrite bl_app, crc_bytes_app. replace (Z.of_nat (8 * q)) with (8 * Z.of_nat q) by lia. reflexivity.
  Qed.
End CRCA.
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
End S0UFuzz_crcA.

Module S0UFuzz_crcB.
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
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzCrcLib S0UFuzz_crcA.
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
#[local] Opaque ctab btab crc_byte.

Definition UKBB : list reg := [2; 3; 4; 5; 10; 12]%bv.

Lemma UKBB_UKB : forall regs r, lkeeps UKBB regs r -> lkeeps UKB regs r.
Proof using . ltac2:(PinC.pin_clear [@Himg]). intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCB.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation WD := (Wd BA).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof using BA BA_rng. ltac2:(PinC.pin_clear [@BA; @BA_rng; @Himg]). intros. apply Wd_range. exact BA_rng. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn USEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof using m BA adr0 len0 Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@m; @BA; @adr0; @len0; @Hrd; @Hba; @Hnw; @Ha0;
    @Himg]).
    intros a Ha Ha4. apply (rd4_bytes_at_v USEGS m a (WD a)); [lia | lia | |].
    - intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
      replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
    - unfold Wd, wle. rewrite !Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_btab F D k idx fv :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (btab k idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; rewrite ?land_1020_6, ?land_1020_14;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (BTAB + 1024 * k + 4 * idx) by (unfold BTAB; lia) end;
        apply rd_btab; [exact Himg | lia | first [apply land_255_range | apply shiftr24_low32_range] ]
      | apply btab_bs_v; [lia | first [apply land_255_range | apply shiftr24_low32_range] ] ]
    | step_simpl; gres; rewrite zv_lw by apply btab_range32; change (sx32 (btab k idx)) with fv ].

  Ltac srliR F D y Hy := stepi F D; znorm; rewrite (zv_srli y _) by exact Hy.

  Definition UBH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 6 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0.

  Definition UB1 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 y0 /\ getr regs 6 = Z_to_bv 64 y1 /\ getr regs 17 = Z_to_bv 64 y2
    /\ getr regs 16 = Z_to_bv 64 y3 /\ getr regs 15 = Z_to_bv 64 y4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (BTAB + Z.land y0 255 * 2 ^ 2)
    /\ getr regs 23 = Z_to_bv 64 (BTAB + Z.land y1 255 * 2 ^ 2)
    /\ getr regs 24 = Z_to_bv 64 (BTAB + Z.land y2 255 * 2 ^ 2)
    /\ getr regs 25 = Z_to_bv 64 (BTAB + Z.land y3 255 * 2 ^ 2)
    /\ getr regs 26 = Z_to_bv 64 (BTAB + Z.land y4 255 * 2 ^ 2)
    /\ getr regs 27 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y0 6) 1020)
    /\ getr regs 1 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y1 6) 1020)
    /\ getr regs 13 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y2 6) 1020)
    /\ getr regs 29 = Z_to_bv 64 (Z.shiftr y3 6)
    /\ getr regs 30 = Z_to_bv 64 (Z.shiftr y4 6).

  Lemma ub1 : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x1469c : word) m rom) (mkst r (0x14750 : word) m rom)
      /\ UB1 r (Z.lxor (sx32 (WD a)) x0) (Z.lxor (sx32 (WD (a + 4))) x1) (Z.lxor (sx32 (WD (a + 8))) x2)
             (Z.lxor (sx32 (WD (a + 12))) x3) (Z.lxor (sx32 (WD (a + 16))) x4) a
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof using fx m rom BA adr0 len0 Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Hrd; @Hba; @BA_rng; @Hnw; @Ha0; @Himg]).
    intros regs x0 x1 x2 x3 x4 a cnt (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28) R7 HL Ha Ha20.
    cbn [lrng] in HL. destruct HL as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0) as Hy0.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1) as Hy1.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2) as Hy2.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3) as Hy3.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4) as Hy4.
    set (y0 := Z.lxor (sx32 (WD a)) x0) in *.
    set (y1 := Z.lxor (sx32 (WD (a + 4))) x1) in *.
    set (y2 := Z.lxor (sx32 (WD (a + 8))) x2) in *.
    set (y3 := Z.lxor (sx32 (WD (a + 12))) x3) in *.
    set (y4 := Z.lxor (sx32 (WD (a + 16))) x4) in *.
    eexists. split.
    - notrap F_1463c D_1463c.
      stepz F_14640 D_14640. notrap F_14644 D_14644.
      stepz F_14648 D_14648. notrap F_1464c D_1464c.
      notrap F_14650 D_14650. notrap F_14654 D_14654. notrap F_14658 D_14658.
      lw_pl F_1465c D_1465c Hbs0 Hv0.
      lw_pl F_14660 D_14660 Hbs1 Hv1.
      lw_pl F_14664 D_14664 Hbs2 Hv2.
      lw_pl F_14668 D_14668 Hbs3 Hv3.
      lw_pl F_1466c D_1466c Hbs4 Hv4.
      stepz F_14670 D_14670.
      stepz F_14674 D_14674. fold y0.
      stepz F_14678 D_14678. fold y1.
      stepz F_1467c D_1467c. fold y2.
      stepz F_14680 D_14680. fold y3.
      stepz F_14684 D_14684. fold y4.
      stepz F_14688 D_14688. stepz F_1468c D_1468c. stepz F_14690 D_14690. stepz F_14694 D_14694. stepz F_14698 D_14698.
      srliR F_1469c D_1469c y0 Hy0. srliR F_146a0 D_146a0 y1 Hy1. srliR F_146a4 D_146a4 y2 Hy2.
      srliR F_146a8 D_146a8 y3 Hy3. srliR F_146ac D_146ac y4 Hy4.
      stepz F_146b0 D_146b0. stepz F_146b4 D_146b4. stepz F_146b8 D_146b8. stepz F_146bc D_146bc. stepz F_146c0 D_146c0.
      stepz F_146c4 D_146c4. stepz F_146c8 D_146c8. stepz F_146cc D_146cc.
      stepz F_146d0 D_146d0. stepz F_146d4 D_146d4. stepz F_146d8 D_146d8. stepz F_146dc D_146dc. stepz F_146e0 D_146e0.
      stepz F_146e4 D_146e4. stepz F_146e8 D_146e8. stepz F_146ec D_146ec.
      apply mst_refl.
    - unfold UB1. post.
  Qed.

  Definition L01 (y : Z) : Z := Z.lxor (bT1 y) (bT0 y).

  Definition UB2 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 (Z.shiftr (y0 mod two32) 24) /\ getr regs 6 = Z_to_bv 64 (Z.shiftr (y1 mod two32) 24)
    /\ getr regs 17 = Z_to_bv 64 (Z.shiftr (y2 mod two32) 24) /\ getr regs 16 = Z_to_bv 64 (Z.shiftr (y3 mod two32) 24)
    /\ getr regs 15 = Z_to_bv 64 (Z.shiftr (y4 mod two32) 24) /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (L01 y0) /\ getr regs 23 = Z_to_bv 64 (L01 y1) /\ getr regs 13 = Z_to_bv 64 (L01 y2)
    /\ getr regs 29 = Z_to_bv 64 (L01 y3) /\ getr regs 30 = Z_to_bv 64 (L01 y4)
    /\ getr regs 27 = Z_to_bv 64 (bT2 y0) /\ getr regs 1 = Z_to_bv 64 (bT2 y1)
    /\ getr regs 24 = Z_to_bv 64 (Z.land (Z.shiftr y2 14) 1020)
    /\ getr regs 25 = Z_to_bv 64 (Z.land (Z.shiftr y3 14) 1020)
    /\ getr regs 26 = Z_to_bv 64 (Z.land (Z.shiftr y4 14) 1020).

  Lemma ub2 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB1 regs y0 y1 y2 y3 y4 a ->
    0 <= y0 < two64 -> 0 <= y1 < two64 -> 0 <= y2 < two64 -> 0 <= y3 < two64 -> 0 <= y4 < two64 ->
    exists r, msteps USEGS (mkst regs (0x14750 : word) m rom) (mkst r (0x147e8 : word) m rom)
      /\ UB2 r y0 y1 y2 y3 y4 a
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs y0 y1 y2 y3 y4 a HB Hy0 Hy1 Hy2 Hy3 Hy4.
    destruct HB as (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28
                    & R22 & R23 & R24 & R25 & R26 & R27 & R1 & R13 & R29 & R30).
    eexists. split.
    - lw_btab F_146f0 D_146f0 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_146f4 D_146f4 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_146f8 D_146f8 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_146fc D_146fc 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_14700 D_14700 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_14704 D_14704 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_14708 D_14708 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_1470c D_1470c 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_14710 D_14710. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_14714 D_14714 y0 Hy0.
      stepz F_14718 D_14718. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_1471c D_1471c y1 Hy1.
      stepz F_14720 D_14720. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_14724 D_14724 y2 Hy2.
      stepz F_14728 D_14728. stepz F_1472c D_1472c. stepz F_14730 D_14730. stepz F_14734 D_14734.
      stepz F_14738 D_14738. stepz F_1473c D_1473c. stepz F_14740 D_14740. stepz F_14744 D_14744.
      lw_btab F_14748 D_14748 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_1474c D_1474c 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_14750 D_14750 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_14754 D_14754 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_14758 D_14758. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_1475c D_1475c y3 Hy3.
      stepz F_14760 D_14760. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_14764 D_14764 y4 Hy4.
      stepz F_14768 D_14768. stepz F_1476c D_1476c. stepz F_14770 D_14770. stepz F_14774 D_14774. stepz F_14778 D_14778.
      stepz F_1477c D_1477c. stepz F_14780 D_14780. stepz F_14784 D_14784.
      apply mst_refl.
    - unfold UB2. post.
  Qed.

  Lemma ub3 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB2 regs y0 y1 y2 y3 y4 a ->
    exists r, msteps USEGS (mkst regs (0x147e8 : word) m rom) (mkst r (0x14868 : word) m rom)
      /\ UBH r (mlaneY y0) (mlaneY y1) (mlaneY y2) (mlaneY y3) (mlaneY y4) (a + 20)
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs y0 y1 y2 y3 y4 a HB.
    destruct HB as (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28
                    & R22 & R23 & R13 & R29 & R30 & R27 & R1 & R24 & R25 & R26).
    eexists. split.
    - stepz F_14788 D_14788. stepz F_1478c D_1478c. stepz F_14790 D_14790. stepz F_14794 D_14794. stepz F_14798 D_14798.
      stepz F_1479c D_1479c. stepz F_147a0 D_147a0. stepz F_147a4 D_147a4.
      stepz F_147a8 D_147a8. stepz F_147ac D_147ac. stepz F_147b0 D_147b0. stepz F_147b4 D_147b4. stepz F_147b8 D_147b8.
      lw_btab F_147bc D_147bc 2 (Z.land (Z.shiftr y2 16) 255) (bT2 y2).
      lw_btab F_147c0 D_147c0 2 (Z.land (Z.shiftr y3 16) 255) (bT2 y3).
      lw_btab F_147c4 D_147c4 2 (Z.land (Z.shiftr y4 16) 255) (bT2 y4).
      lw_btab F_147c8 D_147c8 3 (Z.shiftr (y0 mod two32) 24) (bT3 y0).
      lw_btab F_147cc D_147cc 3 (Z.shiftr (y1 mod two32) 24) (bT3 y1).
      lw_btab F_147d0 D_147d0 3 (Z.shiftr (y2 mod two32) 24) (bT3 y2).
      lw_btab F_147d4 D_147d4 3 (Z.shiftr (y3 mod two32) 24) (bT3 y3).
      lw_btab F_147d8 D_147d8 3 (Z.shiftr (y4 mod two32) 24) (bT3 y4).
      stepz F_147dc D_147dc. stepz F_147e0 D_147e0. stepz F_147e4 D_147e4. stepz F_147e8 D_147e8. stepz F_147ec D_147ec.
      stepz F_147f0 D_147f0. change (Z.lxor (Z.lxor (bT3 y0) (bT2 y0)) (L01 y0)) with (mlaneY y0).
      stepz F_147f4 D_147f4. change (Z.lxor (Z.lxor (bT3 y1) (bT2 y1)) (L01 y1)) with (mlaneY y1).
      stepz F_147f8 D_147f8. change (Z.lxor (Z.lxor (bT3 y2) (bT2 y2)) (L01 y2)) with (mlaneY y2).
      stepz F_147fc D_147fc. change (Z.lxor (Z.lxor (bT3 y3) (bT2 y3)) (L01 y3)) with (mlaneY y3).
      stepz F_14800 D_14800. change (Z.lxor (Z.lxor (bT3 y4) (bT2 y4)) (L01 y4)) with (mlaneY y4).
      stepz F_14804 D_14804.
      apply mst_refl.
    - unfold UBH. post.
  Qed.

  Lemma ubbody : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x1469c : word) m rom) (mkst r (0x14868 : word) m rom)
      /\ UBH r (mlane x0 (WD a)) (mlane x1 (WD (a + 4))) (mlane x2 (WD (a + 8))) (mlane x3 (WD (a + 12))) (mlane x4 (WD (a + 16))) (a + 20)
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0;
    @len0; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0]).
    intros regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20.
    pose proof HL as HL'. cbn [lrng] in HL'. destruct HL' as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (ub1 regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20) as (r1 & M1 & HB1 & S7 & K1).
    destruct (ub2 r1 _ _ _ _ _ a HB1
                (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4)) as (r2 & M2 & HB2 & T7 & K2).
    destruct (ub3 r2 _ _ _ _ _ a HB2) as (r3 & M3 & HB3 & U7 & K3).
    exists r3. split; [|split; [|split]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite !mlane_Y. exact HB3.
    - rewrite U7, T7. exact S7.
    - solve_kb.
  Qed.

  Lemma ubloop : forall (k : nat) regs (x : lanes) (a : Z),
    (let '(x0, x1, x2, x3, x4) := x in UBH regs x0 x1 x2 x3 x4 a) -> lrng x ->
    getr regs 7 = Z_to_bv 64 (Z.of_nat k) -> (1 <= k)%nat ->
    adr0 <= a -> a + 20 * Z.of_nat k <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x1469c : word) m rom) (mkst r (0x1486c : word) m rom)
      /\ (let '(x0, x1, x2, x3, x4) := mrun BA k a x in UBH r x0 x1 x2 x3 x4 (a + 20 * Z.of_nat k))
      /\ lkeeps UKBB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0;
    @len0; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs x a HB HL R7 Hk Ha Hak; [lia|].
    destruct x as [[[[x0 x1] x2] x3] x4].
    destruct (ubbody regs x0 x1 x2 x3 x4 a (Z.of_nat (S k)) HB R7 HL Ha ltac:(lia)) as (r1 & M1 & HB1 & S7 & K1).
    destruct (Nat.eq_dec k 0) as [-> | Hk'].
    - eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_14808 D_14808 ltac:(zcond).
        apply mst_refl.
      + cbn [mrun mstep]. replace (a + 20 * Z.of_nat 1) with (a + 20) by lia. exact HB1.
      + exact K1.
    - destruct (IH r1 (mstep BA a (x0, x1, x2, x3, x4)) (a + 20)) as (r2 & M2 & HB2 & K2).
      + cbn [mstep]. exact HB1.
      + apply mstep_rng.
      + rewrite S7. zbv.
      + lia.
      + lia.
      + lia.
      + exists r2. split; [|split].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_14808 D_14808 ltac:(zcond).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * solve_kb.
  Qed.
End CRCB.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_crcB.

Module S0UFuzz_crcC.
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
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzCrcLib S0UFuzzCrcLibU S0UFuzz_crcA.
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
#[local] Opaque ctab btab crc_byte.

Definition UKC : list reg := [2; 3; 4; 10]%bv.
Definition UKC2 : list reg := [2; 3; 4; 10; 12]%bv.

Lemma UKC2_UKC : forall regs r, lkeeps UKC2 regs r -> lkeeps UKC regs r.
Proof using . ltac2:(PinC.pin_clear [@Himg]). intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.
Lemma UKC_UKB : forall regs r, lkeeps UKC regs r -> lkeeps UKB regs r.
Proof using . ltac2:(PinC.pin_clear [@Himg]). intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCC.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation WD := (Wd BA).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof using BA BA_rng. ltac2:(PinC.pin_clear [@BA; @BA_rng; @Himg]). intros. apply Wd_range. exact BA_rng. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn USEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof using m BA adr0 len0 Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@m; @BA; @adr0; @len0; @Hrd; @Hba; @Hnw; @Ha0;
    @Himg]).
    intros a Ha Ha4. apply (rd4_bytes_at_v USEGS m a (WD a)); [lia | lia | |].
    - intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
      replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
    - unfold Wd, wle. rewrite !Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres; rewrite zv_lw by apply ctab_range32 ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  Ltac mw1u_step y F1 D1 F2 D2 F3 D3 F4 D4 F5 D5 F6 D6 :=
    stepz F1 D1; stepz F2 D2; stepz F3 D3;
    lw_ctab F4 D4 (Z.land y 255);
    stepz F5 D5; stepz F6 D6;
    change (Z.lxor (sx32 (ctab (Z.land y 255))) (Z.shiftr (y mod two32) 8)) with (mw1u y).

  Lemma ulc1 : forall regs (x0 x1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 6 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14894 : word) m rom) (mkst r (0x14938 : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u (Z.lxor (sx32 (WD a)) x0)) x1 (WD (a + 4)))
      /\ getr r 17 = Z_to_bv 64 x2 /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 28 = Z_to_bv 64 (sx32 (WD (a + 8))) /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps UKC2 regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0;
    @len0; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0]).
    intros regs x0 x1 x2 x3 x4 a R14 R6 R17 R16 R15 R11 R10 Ha Ha20.
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    set (y0 := Z.lxor (sx32 (WD a)) x0).
    eexists. split.
    - stepz F_14834 D_14834. notrap F_14838 D_14838.
      stepz F_1483c D_1483c. notrap F_14840 D_14840.
      stepz F_14844 D_14844. notrap F_14848 D_14848.
      stepz F_1484c D_1484c. notrap F_14850 D_14850.
      stepz F_14854 D_14854. notrap F_14858 D_14858.
      lw_pl F_1485c D_1485c Hbs0 Hv0.
      lw_pl F_14860 D_14860 Hbs1 Hv1.
      lw_pl F_14864 D_14864 Hbs2 Hv2.
      lw_pl F_14868 D_14868 Hbs3 Hv3.
      stepz F_1486c D_1486c. fold y0.
      mw1u_step (y0) F_14870 D_14870 F_14874 D_14874 F_14878 D_14878 F_1487c D_1487c F_14880 D_14880 F_14884 D_14884.
      mw1u_step (mw1u y0) F_14888 D_14888 F_1488c D_1488c F_14890 D_14890 F_14894 D_14894 F_14898 D_14898 F_1489c D_1489c.
      mw1u_step (mw1u (mw1u y0)) F_148a0 D_148a0 F_148a4 D_148a4 F_148a8 D_148a8 F_148ac D_148ac F_148b0 D_148b0 F_148b4 D_148b4.
      change (mw1u (mw1u (mw1u y0))) with (mw3u y0).
      stepz F_148b8 D_148b8. stepz F_148bc D_148bc. stepz F_148c0 D_148c0.
      lw_ctab F_148c4 D_148c4 (Z.land (mw3u y0) 255).
      stepz F_148c8 D_148c8.
      stepz F_148cc D_148cc.
      stepz F_148d0 D_148d0.
      stepz F_148d4 D_148d4.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y0 mod two32) 8) x1) (sx32 (WD (a + 4)))) (sx32 (ctab (Z.land (mw3u y0) 255))))
        with (mw4u (mw3u y0) x1 (WD (a + 4))).
      apply mst_refl.
    - post.
  Qed.

  Lemma ulc2 : forall regs (y1 x2 x3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y1 -> getr regs 17 = Z_to_bv 64 x2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 28 = Z_to_bv 64 (sx32 (WD (a + 8))) -> getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps USEGS (mkst regs (0x14938 : word) m rom) (mkst r (0x149a0 : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y1) x2 (WD (a + 8)))
      /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps UKC2 regs r.
  Proof using fx m rom BA Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @Himg]).
    intros regs y1 x2 x3 x4 a R13 R17 R16 R15 R11 R10 R28 R29.
    eexists. split.
    - mw1u_step (y1) F_148d8 D_148d8 F_148dc D_148dc F_148e0 D_148e0 F_148e4 D_148e4 F_148e8 D_148e8 F_148ec D_148ec.
      mw1u_step (mw1u y1) F_148f0 D_148f0 F_148f4 D_148f4 F_148f8 D_148f8 F_148fc D_148fc F_14900 D_14900 F_14904 D_14904.
      mw1u_step (mw1u (mw1u y1)) F_14908 D_14908 F_1490c D_1490c F_14910 D_14910 F_14914 D_14914 F_14918 D_14918 F_1491c D_1491c.
      change (mw1u (mw1u (mw1u y1))) with (mw3u y1).
      stepz F_14920 D_14920. stepz F_14924 D_14924. stepz F_14928 D_14928.
      lw_ctab F_1492c D_1492c (Z.land (mw3u y1) 255).
      stepz F_14930 D_14930.
      stepz F_14934 D_14934.
      stepz F_14938 D_14938.
      stepz F_1493c D_1493c.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y1 mod two32) 8) x2) (sx32 (WD (a + 8)))) (sx32 (ctab (Z.land (mw3u y1) 255))))
        with (mw4u (mw3u y1) x2 (WD (a + 8))).
      apply mst_refl.
    - post.
  Qed.

  Lemma ulc3 : forall regs (y2 x3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps USEGS (mkst regs (0x149a0 : word) m rom) (mkst r (0x14a08 : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y2) x3 (WD (a + 12)))
      /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps UKC2 regs r.
  Proof using fx m rom BA Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @Himg]).
    intros regs y2 x3 x4 a R13 R16 R15 R11 R10 R29.
    eexists. split.
    - mw1u_step (y2) F_14940 D_14940 F_14944 D_14944 F_14948 D_14948 F_1494c D_1494c F_14950 D_14950 F_14954 D_14954.
      mw1u_step (mw1u y2) F_14958 D_14958 F_1495c D_1495c F_14960 D_14960 F_14964 D_14964 F_14968 D_14968 F_1496c D_1496c.
      mw1u_step (mw1u (mw1u y2)) F_14970 D_14970 F_14974 D_14974 F_14978 D_14978 F_1497c D_1497c F_14980 D_14980 F_14984 D_14984.
      change (mw1u (mw1u (mw1u y2))) with (mw3u y2).
      stepz F_14988 D_14988. stepz F_1498c D_1498c. stepz F_14990 D_14990.
      lw_ctab F_14994 D_14994 (Z.land (mw3u y2) 255).
      stepz F_14998 D_14998.
      stepz F_1499c D_1499c.
      stepz F_149a0 D_149a0.
      stepz F_149a4 D_149a4.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y2 mod two32) 8) x3) (sx32 (WD (a + 12)))) (sx32 (ctab (Z.land (mw3u y2) 255))))
        with (mw4u (mw3u y2) x3 (WD (a + 12))).
      apply mst_refl.
    - post.
  Qed.

  Lemma ulc4 : forall regs (y3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14a08 : word) m rom) (mkst r (0x14a74 : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y3) x4 (WD (a + 16)))
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps UKC2 regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0;
    @len0; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0]).
    intros regs y3 x4 a R13 R15 R11 R10 Ha Ha20.
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    eexists. split.
    - mw1u_step (y3) F_149a8 D_149a8 F_149ac D_149ac F_149b0 D_149b0 F_149b4 D_149b4 F_149b8 D_149b8 F_149bc D_149bc.
      mw1u_step (mw1u y3) F_149c0 D_149c0 F_149c4 D_149c4 F_149c8 D_149c8 F_149cc D_149cc F_149d0 D_149d0 F_149d4 D_149d4.
      stepz F_149d8 D_149d8. stepz F_149dc D_149dc. stepz F_149e0 D_149e0.
      lw_ctab F_149e4 D_149e4 (Z.land (mw1u (mw1u y3)) 255).
      lw_pl F_149e8 D_149e8 Hbs4 Hv4.
      stepz F_149ec D_149ec. stepz F_149f0 D_149f0.
      change (Z.lxor (sx32 (ctab (Z.land (mw1u (mw1u y3)) 255))) (Z.shiftr (mw1u (mw1u y3) mod two32) 8)) with (mw3u y3).
      stepz F_149f4 D_149f4. stepz F_149f8 D_149f8. stepz F_149fc D_149fc.
      lw_ctab F_14a00 D_14a00 (Z.land (mw3u y3) 255).
      stepz F_14a04 D_14a04.
      stepz F_14a08 D_14a08.
      stepz F_14a0c D_14a0c.
      stepz F_14a10 D_14a10.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y3 mod two32) 8) x4) (sx32 (WD (a + 16)))) (sx32 (ctab (Z.land (mw3u y3) 255))))
        with (mw4u (mw3u y3) x4 (WD (a + 16))).
      apply mst_refl.
    - post.
  Qed.

  Lemma ulc5 : forall regs (y4 a n q spv : Z),
    getr regs 13 = Z_to_bv 64 y4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 2 = Z_to_bv 64 spv ->
    rdn USEGS m (Z_to_bv 64 spv) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 q)) ->
    exists r, msteps USEGS (mkst regs (0x14a74 : word) m rom) (mkst r (0x14ae8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mwfu (mw3u y4))
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q * -20 + n)
      /\ lkeeps UKC regs r.
  Proof using fx m rom Himg. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs y4 a n q spv R13 R11 R10 R12 R2 Hld.
    eexists. split.
    - mw1u_step (y4) F_14a14 D_14a14 F_14a18 D_14a18 F_14a1c D_14a1c F_14a20 D_14a20 F_14a24 D_14a24 F_14a28 D_14a28.
      mw1u_step (mw1u y4) F_14a2c D_14a2c F_14a30 D_14a30 F_14a34 D_14a34 F_14a38 D_14a38 F_14a3c D_14a3c F_14a40 D_14a40.
      stepz F_14a44 D_14a44. stepz F_14a48 D_14a48. stepz F_14a4c D_14a4c.
      lw_ctab F_14a50 D_14a50 (Z.land (mw1u (mw1u y4)) 255).
      stepz F_14a54 D_14a54.
      stepz F_14a58 D_14a58. stepz F_14a5c D_14a5c.
      change (Z.lxor (sx32 (ctab (Z.land (mw1u (mw1u y4)) 255))) (Z.shiftr (mw1u (mw1u y4) mod two32) 8)) with (mw3u y4).
      stepz F_14a60 D_14a60. stepz F_14a64 D_14a64. stepz F_14a68 D_14a68.
      lwu_ctab F_14a6c D_14a6c (Z.land (mw3u y4) 255).
      chain_step;
      [ reflexivity
      | eapply step_ld with (v := Z_to_bv 64 q);
        [ exact F_14a70 | reflexivity | exact D_14a70
        | gres; imm_norm; rwR; rewrite ?zv_addi;
          match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with spv by lia end; exact Hld
        | apply bytes_le_to_Z_8 ]
      | step_simpl; gres ].
      stepz F_14a74 D_14a74.
      stepz F_14a78 D_14a78.
      stepz F_14a7c D_14a7c.
      stepz F_14a80 D_14a80.
      change (Z.lxor (ctab (Z.land (mw3u y4) 255)) (Z.shiftr (mw3u y4 mod two32) 8)) with (mwfu (mw3u y4)).
      stepz F_14a84 D_14a84.
      apply mst_refl.
    - post.
  Qed.

  Lemma ulast_run : forall regs (x : lanes) (a n q spv : Z),
    (let '(x0, x1, x2, x3, x4) := x in
     getr regs 14 = Z_to_bv 64 x0 /\ getr regs 6 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
     /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4) ->
    getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 2 = Z_to_bv 64 spv ->
    rdn USEGS m (Z_to_bv 64 spv) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 q)) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs (0x14894 : word) m rom) (mkst r (0x14ae8 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mlastx BA x a)
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q * -20 + n)
      /\ lkeeps UKC regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba BA_rng Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0;
    @len0; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0]).
    intros regs [[[[x0 x1] x2] x3] x4] a n q spv (R14 & R6 & R17 & R16 & R15) R11 R10 R12 R2 Hld Ha Ha20.
    destruct (ulc1 regs x0 x1 x2 x3 x4 a R14 R6 R17 R16 R15 R11 R10 Ha Ha20) as (r1 & M1 & S13 & S17 & S16 & S15 & S11 & S10 & S28 & S29 & K1).
    destruct (ulc2 r1 _ x2 x3 x4 a S13 S17 S16 S15 S11 S10 S28 S29) as (r2 & M2 & T13 & T16 & T15 & T11 & T10 & T29 & K2).
    destruct (ulc3 r2 _ x3 x4 a T13 T16 T15 T11 T10 T29) as (r3 & M3 & U13 & U15 & U11 & U10 & K3).
    destruct (ulc4 r3 _ x4 a U13 U15 U11 U10 Ha Ha20) as (r4 & M4 & V13 & V11 & V10 & K4).
    assert (K14 : lkeeps UKC2 regs r4) by solve_kb.
    assert (V12 : getr r4 12 = Z_to_bv 64 n) by (rewrite (K14 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R12).
    assert (V2 : getr r4 2 = Z_to_bv 64 spv) by (rewrite (K14 2%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R2).
    destruct (ulc5 r4 _ a n q spv V13 V11 V10 V12 V2 Hld) as (r5 & M5 & W14 & W11 & W10 & W12 & K5).
    exists r5. split; [|split; [|split; [|split; [|split]]]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4 | exact M5].
    - rewrite W14, <- mlastxu_eq. reflexivity.
    - exact W11.
    - exact W10.
    - exact W12.
    - eapply lkeeps_trans; [apply UKC2_UKC; exact K14 | exact K5].
  Qed.
End CRCC.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_crcC.

Module S0UFuzz_crcD.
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
  FuzzMem S0UFuzzBase S0UFuzz_code FuzzCrcLib S0UFuzz_crcA S0UFuzz_crcB.
Import LiaFast.
Import CkTables CkModel CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

Lemma mod4_add20 : forall a k, a mod 4 = 0 -> (a + 20 * k) mod 4 = 0.
Proof using . ltac2:(PinC.pin_clear [@Himg]). intros a k H. replace (a + 20 * k) with (a + (5 * k) * 4) by lia. rewrite
  Z.mod_add by lia. exact H. Qed.

Section CRCD.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).
  Lemma rng32_64' : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof using . ltac2:(PinC.pin_clear [@Himg]). intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64'; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].


  Lemma ual_step : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 -> 2 <= n < two64 ->
    exists r, msteps USEGS (mkst regs (0x145dc : word) m rom) (mkst r (0x1461c : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 (a + 1) /\ getr r 5 = Z_to_bv 64 (a + 1)
      /\ getr r 16 = Z_to_bv 64 (n - 1) /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 12 = Z_to_bv 64 (n - 1)
      /\ getr r 6 = Z_to_bv 64 ((a + 1) mod 4)
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hn.
    destruct (rd1 m BA adr0 len0 Hrd Hba a Ha) as (b & Hb & Eb).
    eexists. split.
    - notrap F_1457c D_1457c.
      lbu_pl F_14580 D_14580 Hb Eb.
      stepz F_14584 D_14584. stepz F_14588 D_14588. stepz F_1458c D_1458c. stepz F_14590 D_14590.
      lwu_ctab F_14594 D_14594 (Z.land (Z.lxor (BA a) c) 255).
      stepz F_14598 D_14598.
      stepi F_1459c D_1459c; znorm. rewrite (zv_srli c 8) by crc_rng.
      stepz F_145a0 D_145a0.
      stepz F_145a4 D_145a4.
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor (BA a) c) 255))) with (crc_byte c (BA a)).
      stepz F_145a8 D_145a8.
      stepb_ft F_145ac D_145ac ltac:(zcond).
      stepz F_145b0 D_145b0. rewrite land_3_mod.
      stepz F_145b4 D_145b4. stepz F_145b8 D_145b8.
      apply mst_refl.
    - post.
  Qed.

  Lemma ual_loop : forall (k : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat k <= adr0 + len0 -> Z.of_nat k + 1 <= n < two64 ->
    a mod 4 <> 0 -> align4 a = Z.of_nat k ->
    exists r, msteps USEGS (mkst regs (0x145dc : word) m rom) (mkst r (0x14630 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + Z.of_nat k) /\ getr r 5 = Z_to_bv 64 (a + Z.of_nat k)
      /\ getr r 12 = Z_to_bv 64 (n - Z.of_nat k)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a k))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    induction k as [|k IH]; intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hak Hn Hmod Hal.
    - exfalso. apply Hmod. apply (proj2 (align4_zero a)). exact Hal.
    - destruct (ual_step regs c a n R10 R17 R5 R16 R14 R13 R15 Hc ltac:(lia) ltac:(lia))
        as (r1 & M1 & S10 & S17 & S5 & S16 & S14 & S13 & S15 & S11 & S12 & S6 & K1).
      destruct (align4_cases a Hmod) as [[Ha1 Hz] | (Ha23 & Hnz & Hal')].
      + assert (k = 0%nat) by lia. subst k.
        eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_ft F_145bc D_145bc ltac:(rwR; rewrite Hz; zcond).
          stepj F_145c0 D_145c0.
          apply mst_refl.
        * post.
        * post.
        * post.
        * post.
        * gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
        * solve_kb.
      + pose proof (Z.mod_pos_bound (a + 1) 4 ltac:(lia)) as Hm4.
        destruct (IH r1 (crc_byte c (BA a)) (a + 1) (n - 1) S10 S17 S5 S16 S14 S13 S15 ltac:(crc_rng)
                    ltac:(lia) ltac:(lia) ltac:(lia) Hnz ltac:(lia)) as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
        exists r2. split; [|split; [|split; [|split; [|split; [|split]]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_145bc D_145bc ltac:(zcond).
          exact M2.
        * exact T10.
        * rewrite T11. zbv.
        * rewrite T5. zbv.
        * rewrite T12. zbv.
        * rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
        * solve_kb.
  Qed.

  Lemma ual_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 23 <= n < two64 ->
    exists r, msteps USEGS (mkst regs (0x145c0 : word) m rom) (mkst r (0x14630 : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + align4 a) /\ getr r 5 = Z_to_bv 64 (a + align4 a)
      /\ getr r 12 = Z_to_bv 64 (n - align4 a)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat (align4 a))))
      /\ lkeeps UKB regs r.
  Proof using fx m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0. ltac2:(PinC.pin_clear [@fx; @m; @rom; @BA; @adr0; @len0;
    @Himg; @Hrd; @Hba; @Hnw; @Ha0]).
    intros regs c a n R10 R11 R12 R14 Hc Ha Han Hn.
    pose proof (align4_range a) as Har. pose proof (Z.mod_pos_bound a 4 ltac:(lia)) as Hm4.
    destruct (Z.eq_dec (a mod 4) 0) as [Hz | Hnz].
    - pose proof (proj1 (align4_zero a) Hz) as Ha0'.
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + stepz F_14560 D_14560. rewrite land_3_mod, Hz.
        stepb_tk F_14564 D_14564 ltac:(zcond).
        stepz F_145cc D_145cc.
        apply mst_refl.
      + post.
      + post.
      + post.
      + post.
      + gres. rewrite R14, Ha0'. cbn [Z.to_nat bl]. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans USEGS _ (fun r => mkst r (0x145dc : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
                         /\ getr r 16 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_14560 D_14560. rewrite land_3_mod.
          stepb_ft F_14564 D_14564 ltac:(zcond).
          stepz F_14568 D_14568. stepz F_1456c D_1456c. stepz F_14570 D_14570. stepz F_14574 D_14574.
          stepz F_14578 D_14578.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S17 & S5 & S16 & S14 & S13 & S15 & K1).
      destruct (ual_loop (Z.to_nat (align4 a)) r1 c a n S10 S17 S5 S16 S14 S13 S15 Hc Ha ltac:(lia) ltac:(lia) Hnz ltac:(lia))
        as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
      exists r2. split; [exact M2|]. rewrite Z2Nat.id in T11, T5, T12 by lia.
      repeat split; try assumption. solve_kb.
  Qed.


  Lemma ublks_calc : forall regs (c a n spv : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= n < two64 -> store_ok USEGS m (Z_to_bv 64 spv) 8 = true ->
    exists r, msteps USEGS (mkst regs (0x14630 : word) m rom)
                (mkst r (0x14650 : word) (wbytes m (Z_to_bv 64 spv) (word_to_le_bytes 8 (Z_to_bv 64 (n / 20)))) rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c /\ getr r 2 = Z_to_bv 64 spv
      /\ getr r 13 = Z_to_bv 64 (n / 20) /\ getr r 7 = Z_to_bv 64 (n / 20 - 1)
      /\ lkeeps UKB regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs c a n spv R10 R11 R5 R12 R14 R2 Hn Hst.
    pose proof (mulhu_range n MAGIC20 ltac:(lia) ltac:(unfold MAGIC20; lia)) as Hm.
    eexists. split.
    - stepz F_145d0 D_145d0. stepz F_145d4 D_145d4. stepz F_145d8 D_145d8. stepz F_145dc D_145dc.
      replace (Z_to_bv 64 79228162529021732852511591629) with (Z_to_bv 64 14757395258967641293)
        by (apply zv_eq; vm_compute; reflexivity).
      stepi F_145e0 D_145e0; znorm. rewrite (zv_mulhu n 14757395258967641293) by lia.
      stepi F_145e4 D_145e4; znorm. change 14757395258967641293 with MAGIC20.
      rewrite (zv_srli (n * MAGIC20 / two64) 4) by exact Hm. rewrite (magic20_div n) by lia.
      stepz F_145e8 D_145e8.
      chain_step;
      [ reflexivity
      | eapply step_sd_at with (a := Z_to_bv 64 spv);
        [ exact F_145ec | reflexivity | exact D_145ec
        | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
        | gres; reflexivity
        | exact Hst ]
      | step_simpl ].
      apply mst_refl.
    - post.
  Qed.

  Lemma ublks_init2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (n / 20) -> getr regs 7 = Z_to_bv 64 (n / 20 - 1) ->
    0 <= n < two64 -> 2 <= n / 20 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs (0x14650 : word) m rom) (mkst r (0x1469c : word) m rom)
      /\ UBH r c 0 0 0 0 a
      /\ getr r 7 = Z_to_bv 64 (Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 5 = Z_to_bv 64 (a + 20 * Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs c a n R10 R11 R5 R12 R14 R13 R7 Hn Hb Hal.
    pose proof (Z.div_le_upper_bound n 20 n ltac:(lia) ltac:(lia)) as Hq1.
    eexists. split.
    - stepb_ft F_145f0 D_145f0 ltac:(zcond).
      stepz F_145f4 D_145f4. stepz F_145f8 D_145f8. stepz F_145fc D_145fc. stepz F_14600 D_14600.
      stepz F_14604 D_14604. rewrite land_3_mod, Hal.
      stepz F_14608 D_14608. stepz F_1460c D_1460c. stepz F_14610 D_14610. stepz F_14614 D_14614.
      stepi F_14618 D_14618; gres; match goal with |- context [v_auipc ?p ?i] => wlit_closed (v_auipc p i) end.
      stepz F_1461c D_1461c. stepz F_14620 D_14620. stepz F_14624 D_14624. stepz F_14628 D_14628.
      stepz F_1462c D_1462c. stepz F_14630 D_14630. stepz F_14634 D_14634. stepz F_14638 D_14638.
      apply mst_refl.
    - unfold UBH. post.
  Qed.

  Lemma ublks_init1 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 7 = Z_to_bv 64 (n / 20 - 1) -> n / 20 = 1 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs (0x14650 : word) m rom) (mkst r (0x14894 : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 c /\ getr r 6 = Z_to_bv 64 0 /\ getr r 17 = Z_to_bv 64 0
          /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 0)
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs c a n R10 R11 R5 R12 R14 R7 Hb Hal.
    rewrite Hb in R7.
    eexists. split.
    - stepb_tk F_145f0 D_145f0 ltac:(zcond).
      stepz F_1481c D_1481c. stepz F_14820 D_14820. stepz F_14824 D_14824. stepz F_14828 D_14828.
      stepz F_1482c D_1482c. rewrite land_3_mod, Hal.
      notrap F_14830 D_14830.
      apply mst_refl.
    - post.
  Qed.

  Lemma upost_loop : forall regs (x0 x1 x2 x3 x4 e : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 6 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 5 = Z_to_bv 64 e ->
    e mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs (0x1486c : word) m rom) (mkst r (0x14894 : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 x0 /\ getr r 6 = Z_to_bv 64 x1 /\ getr r 17 = Z_to_bv 64 x2
          /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4)
      /\ getr r 11 = Z_to_bv 64 e /\ getr r 12 = getr regs 12 /\ getr r 10 = getr regs 10 /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof using fx m rom. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Himg]).
    intros regs x0 x1 x2 x3 x4 e R14 R6 R17 R16 R15 R5 He.
    eexists. split.
    - stepz F_1480c D_1480c.
      stepz F_14810 D_14810. rewrite land_3_mod, He.
      stepb_tk F_14814 D_14814 ltac:(zcond).
      apply mst_refl.
    - post.
  Qed.
End CRCD.
End FXG.

(* the top-level tactics again: a section drops its tactics at End *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End S0UFuzz_crcD.

Module S0UFuzz_crc.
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
  FuzzMem S0UFuzzBase S0UFuzz_code S0UFuzzIface FuzzCrcLib S0UFuzzCrcLibU S0UFuzz_crcA S0UFuzz_crcB S0UFuzz_crcC
  S0UFuzz_crcD.
Import LiaFast.
Import CkTables CkModel CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_fast).
Section FXG. Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).


Section BODY.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 spv : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.
  Hypothesis Hst : store_ok USEGS m (Z_to_bv 64 spv) 8 = true.
  Hypothesis Hspv : 0 <= spv /\ spv + 8 <= two64.
  Hypothesis Hro : spv + 8 <= RO_LO \/ RO_HI <= spv.
  Hypothesis Hap : 1 <= len0 -> adr0 + len0 <= spv.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Definition MS (q : Z) : word -> option byte := wbytes m (Z_to_bv 64 spv) (W8 (Z_to_bv 64 q)).

  Lemma MS_img : forall q, img_ok (MS q).
  Proof using m spv Himg Hspv Hro. ltac2:(PinC.pin_clear [@m; @spv; @Himg; @Hspv; @Hro]).
    intros q. unfold MS. apply img_ok_wbytes; [exact Himg | |]; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia.
  Qed.

  Lemma MS_rd : forall q i, 0 <= i < len0 -> exists b : byte, rdn USEGS (MS q) (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Proof using m adr0 len0 spv Hrd. ltac2:(PinC.pin_clear [@m; @adr0; @len0; @spv; @Hrd]). intros q. unfold MS. apply
    (readable_grows USEGS m). apply wbytes_grows. exact Hrd. Qed.

  Lemma MS_ba : 1 <= len0 -> forall q a, adr0 <= a < adr0 + len0 -> byte_at USEGS (MS q) a = BA a.
  Proof using m BA adr0 len0 spv Hba Ha0 Hspv Hap. ltac2:(PinC.pin_clear [@m; @BA; @adr0; @len0; @spv; @Hba; @Ha0;
    @Hspv; @Hap]).
    intros Hl q a Ha. unfold MS. rewrite <- (Hba a Ha). apply byte_at_ext.
    apply wbytes_outside; rewrite lenW8; change (Z.of_nat 8) with 8%Z; [|u_norm; lia].
    unfold in_rng. u_norm. specialize (Hap Hl). lia.
  Qed.

  Lemma MS_ld : forall q, rdn USEGS (MS q) (Z_to_bv 64 spv) 8 = Some (W8 (Z_to_bv 64 q)).
  Proof using m spv Hspv. ltac2:(PinC.pin_clear [@m; @spv; @Hspv]). intros q. unfold MS. apply rdn_wbytes_hit8. u_norm.
    lia. Qed.

  Definition crcT (c : Z) : Z :=
    let '(cT, aT, nT) := tail_entry BA adr0 len0 c in crc_bytes cT (bl BA aT (Z.to_nat nT)).


  Lemma ucrcT_model : forall c, Z.lxor (crcT c) M32 = crc32_z_model adr0 c (bl BA adr0 (Z.to_nat len0)).
  Proof using BA adr0 len0 BA_rng Hl0. ltac2:(PinC.pin_clear [@BA; @adr0; @len0; @BA_rng; @Hl0]).
    intros c. unfold crcT. rewrite (crc32_z_bridge BA BA_rng) by exact Hl0.
    destruct (tail_entry BA adr0 len0 c) as [[cT aT] nT]. reflexivity.
  Qed.

  Lemma ubody_run : forall regs (c : Z),
    getr regs 14 = Z_to_bv 64 (crc_pre c) -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 -> getr regs 13 = Z_to_bv 64 23 ->
    getr regs 2 = Z_to_bv 64 spv ->
    exists r m', msteps USEGS (mkst regs (0x145bc : word) m rom) (mkst r (0x14c98 : word) m' rom)
      /\ getr r 14 = Z_to_bv 64 (crcT c)
      /\ lkeeps UKB regs r
      /\ (m' = m \/ exists q, m' = MS q).
  Proof using fx m rom BA adr0 len0 spv Himg Hrd Hba BA_rng Hnw Ha0 Hl0 Hst Hspv Hro Hap. ltac2:(PinC.pin_clear [@fx;
    @m; @rom; @BA; @adr0; @len0; @spv; @Himg; @Hrd; @Hba; @BA_rng; @Hnw; @Ha0; @Hl0; @Hst; @Hspv; @Hro; @Hap]).
    intros regs c R14 R10 R11 R12 R13 R2.
    pose proof (crc_pre_range32 c) as Hc0. unfold crcT, tail_entry.
    destruct (Z.ltb_spec len0 23) as [Hs | Hb].
    -
      assert (PRE : exists r, msteps USEGS (mkst regs (0x145bc : word) m rom) (mkst r (0x14ae8 : word) m rom)
               /\ (getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 14 = Z_to_bv 64 (crc_pre c)
                   /\ getr r 12 = Z_to_bv 64 len0 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepb_tk F_1455c D_1455c ltac:(zcond).
          apply mst_refl.
        - post. }
      destruct PRE as (r1 & M1 & S10 & S11 & S14 & S12 & K1).
      destruct (tailu_run m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0 r1 (crc_pre c) adr0 len0 S10 S11 S14 S12 Hc0
                  ltac:(lia) ltac:(lia) Hl0) as (r2 & M2 & T14 & K2).
      exists r2, m. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact T14|]. split; [solve_kb | left; reflexivity].
    -
      pose proof (align4_range adr0) as Hna. set (na := align4 adr0) in *.
      assert (PRE : exists r, msteps USEGS (mkst regs (0x145bc : word) m rom) (mkst r (0x145c0 : word) m rom)
               /\ (getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
                   /\ getr r 14 = Z_to_bv 64 (crc_pre c) /\ getr r 2 = Z_to_bv 64 spv /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepb_ft F_1455c D_1455c ltac:(zcond).
          apply mst_refl.
        - post. }
      destruct PRE as (r1 & M1 & S10 & S11 & S12 & S14 & S2 & K1).
      destruct (ual_run m rom BA adr0 len0 Himg Hrd Hba Hnw Ha0 r1 (crc_pre c) adr0 len0 S10 S11 S12 S14 Hc0
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
      fold na in T11, T5, T12, T14.
      set (c1 := crc_bytes (crc_pre c) (bl BA adr0 (Z.to_nat na))) in *.
      assert (Hc1 : 0 <= c1 < two32) by (subst c1; apply crc_bytes_range; exact Hc0).
      set (a1 := adr0 + na) in *. set (n1 := len0 - na) in *.
      assert (Hal : a1 mod 4 = 0).
      { subst a1 na. unfold align4. pose proof (Z.mod_pos_bound adr0 4 ltac:(lia)).
        rewrite <- Z.add_mod_idemp_l by lia.
        assert (C : adr0 mod 4 = 0 \/ adr0 mod 4 = 1 \/ adr0 mod 4 = 2 \/ adr0 mod 4 = 3) by lia.
        destruct C as [C|[C|[C|C]]]; rewrite C; reflexivity. }
      set (blks := n1 / 20).
      assert (Hb1 : 1 <= blks) by (subst blks; apply Z.div_le_lower_bound; lia).
      assert (Hb2 : 20 * blks <= n1) by (subst blks; apply Z.mul_div_le; lia).
      assert (T2 : getr r2 2 = Z_to_bv 64 spv) by (rewrite (K2 2%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S2).
      destruct (ublks_calc m rom r2 c1 a1 n1 spv T10 T11 T5 T12 T14 T2 ltac:(lia) Hst)
        as (r3 & M3 & U10 & U11 & U5 & U12 & U14 & U2 & U13 & U7 & K3).
      fold blks in U13, U7, M3. change (wbytes m (Z_to_bv 64 spv) (W8 (Z_to_bv 64 blks))) with (MS blks) in M3.
      pose proof (MS_img blks) as HMi. pose proof (MS_rd blks) as HMr. pose proof (MS_ba ltac:(lia) blks) as HMb.
      destruct (Z.eq_dec blks 1) as [Hone | Hmany].
      +
        destruct (ublks_init1 (MS blks) rom r3 c1 a1 n1 U10 U11 U5 U12 U14 U7 ltac:(subst blks; exact Hone) Hal)
          as (r4 & M4 & L4 & V11 & V12 & V10 & V2 & K4).
        rewrite U2 in V2.
        destruct (ulast_run (MS blks) rom BA adr0 len0 HMi HMr HMb BA_rng Hnw Ha0 r4 (c1, 0, 0, 0, 0) a1 n1 blks spv
                    L4 V11 V10 V12 V2 (MS_ld blks) ltac:(lia) ltac:(lia)) as (r5 & M5 & W14 & W11 & W10 & W12 & K5).
        destruct (tailu_run (MS blks) rom BA adr0 len0 HMi HMr HMb Hnw Ha0 r5 _ (a1 + 20) (blks * -20 + n1) W10 W11 W14 W12
                    (mlastx_range _ _ _) ltac:(lia) ltac:(lia) ltac:(lia)) as (r6 & M6 & X14 & K6).
        exists r6, (MS blks). split; [|split; [|split]].
        * eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5 | exact M6].
        * rewrite X14. fold blks. rewrite Hone. change (Z.to_nat (1 - 1)) with 0%nat. cbn [mrun].
          replace (a1 + 20 * (1 - 1)) with a1 by lia. replace (a1 + 20) with (a1 + 20 * (1 - 1) + 20) by lia.
          replace (1 * -20 + n1) with (n1 - 20 * 1) by lia. reflexivity.
        * apply UKC_UKB in K5. solve_kb.
        * right. exists blks. reflexivity.
      +
        destruct (ublks_init2 (MS blks) rom r3 c1 a1 n1 U10 U11 U5 U12 U14 U13 U7 ltac:(lia) ltac:(lia) Hal)
          as (r4 & M4 & HB4 & V7 & V5 & V12 & V10 & V2 & K4).
        rewrite U2 in V2.
        set (k := Z.to_nat (blks - 1)) in *.
        destruct (ubloop (MS blks) rom BA adr0 len0 HMi HMr HMb BA_rng Hnw Ha0 k r4 (c1, 0, 0, 0, 0) a1 HB4
                    ltac:(cbn; lia) V7 ltac:(lia) ltac:(lia) ltac:(lia)) as (r5 & M5 & HB5 & K5).
        destruct (mrun BA k a1 (c1, 0, 0, 0, 0)) as [[[[z0 z1] z2] z3] z4] eqn:Ex.
        destruct HB5 as (W14 & W6 & W17 & W16 & W15 & W11 & _).
        assert (W5 : getr r5 5 = Z_to_bv 64 (a1 + 20 * Z.of_nat k)) by (rewrite (K5 5%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact V5).
        assert (W12 : getr r5 12 = Z_to_bv 64 n1) by (rewrite (K5 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact V12).
        assert (W10 : getr r5 10 = Z_to_bv 64 CTAB) by (rewrite (K5 10%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact V10).
        assert (W2 : getr r5 2 = Z_to_bv 64 spv) by (rewrite (K5 2%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact V2).
        destruct (upost_loop (MS blks) rom r5 z0 z1 z2 z3 z4 (a1 + 20 * Z.of_nat k) W14 W6 W17 W16 W15 W5
                    ltac:(apply mod4_add20; exact Hal)) as (r6 & M6 & L6 & X11 & X12 & X10 & X2 & K6).
        rewrite W12 in X12. rewrite W10 in X10. rewrite W2 in X2.
        destruct (ulast_run (MS blks) rom BA adr0 len0 HMi HMr HMb BA_rng Hnw Ha0 r6 (z0, z1, z2, z3, z4)
                    (a1 + 20 * Z.of_nat k) n1 blks spv L6 X11 X10 X12 X2 (MS_ld blks) ltac:(lia) ltac:(lia))
          as (r7 & M7 & Y14 & Y11 & Y10 & Y12 & K7).
        destruct (tailu_run (MS blks) rom BA adr0 len0 HMi HMr HMb Hnw Ha0 r7 _ (a1 + 20 * Z.of_nat k + 20) (blks * -20 + n1)
                    Y10 Y11 Y14 Y12 (mlastx_range _ _ _) ltac:(lia) ltac:(lia) ltac:(lia)) as (r8 & M8 & Q14 & K8).
        exists r8, (MS blks). split; [|split; [|split]].
        * eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5|]. eapply msteps_trans; [exact M6|].
          eapply msteps_trans; [exact M7 | exact M8].
        * rewrite Q14.
          replace (a1 + 20 * (blks - 1)) with (a1 + 20 * Z.of_nat k) by lia.
          replace (blks * -20 + n1) with (n1 - 20 * blks) by lia. reflexivity.
        * apply UKC_UKB in K7. apply UKBB_UKB in K5. solve_kb.
        * right. exists blks. reflexivity.
  Qed.
End BODY.


Definition m13 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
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

Lemma ustk8 : forall (m m' : word -> option byte) (usp z : Z),
  store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true -> 112 <= usp < two64 -> mem_grows m m' ->
  usp - 112 <= z -> z + 8 <= usp -> store_ok USEGS m' (Z_to_bv 64 z) 8 = true.
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m m' usp z Hstk Husp Hg Hlo Hhi.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub USEGS m (Z_to_bv 64 (usp - 112)) _ 112 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 112%nat) with 112%Z; lia].
Qed.

Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).

Lemma m13_grows : forall m usp regs, mem_grows m (m13 m usp regs).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold m13. grows. Qed.

Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].

Lemma m13_frame : forall m usp regs, 112 <= usp < two64 ->
  frame_mod m (m13 m usp regs) [(Z_to_bv 64 (usp - 112), 112%Z)].
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m usp regs Husp. unfold m13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma m13s_frame : forall m usp regs (v : word), 112 <= usp < two64 ->
  frame_mod m (wbytes (m13 m usp regs) (Z_to_bv 64 (usp - 112)) (W8 v)) [(Z_to_bv 64 (usp - 112), 112%Z)].
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m usp regs v Husp. unfold m13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma frame_ro : forall m usp, 112 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true -> img_ok m -> RO_HI <= usp - 112 \/ usp <= RO_LO.
Proof using . ltac2:(PinC.pin_clear [@m; @Hro]).
  intros m usp Husp Hstk Hi.
  pose proof (store_ok_off_ro m (usp - 112) 112%nat Hstk ltac:(lia) ltac:(change (Z.of_nat 112%nat) with 112%Z; lia)
                ltac:(change (Z.of_nat 112%nat) with 112%Z; lia) Hi) as Hro.
  change (Z.of_nat 112%nat) with 112%Z in Hro. lia.
Qed.

Lemma m13_img : forall m usp regs, 112 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true -> img_ok m -> img_ok (m13 m usp regs).
Proof using . ltac2:(PinC.pin_clear [@m; @Hro]).
  intros m usp regs Husp Hstk Hi.
  pose proof (frame_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold m13.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  exact Hi.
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
    112 <= usp < two64 -> store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    exists r, msteps USEGS (mkst regs (0x14568 : word) m rom) (mkst r (0x145a0 : word) (m13 m usp regs) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 112)
      /\ lkeeps UPK regs r.
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
    intros regs m rom usp R2 Husp Hstk.
    eexists. split.
    - stepz F_14508 D_14508.
      sdz F_1450c D_1450c (Z_to_bv 64 (usp - 8)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14510 D_14510 (Z_to_bv 64 (usp - 16)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14514 D_14514 (Z_to_bv 64 (usp - 24)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14518 D_14518 (Z_to_bv 64 (usp - 32)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1451c D_1451c (Z_to_bv 64 (usp - 40)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14520 D_14520 (Z_to_bv 64 (usp - 48)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14524 D_14524 (Z_to_bv 64 (usp - 56)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14528 D_14528 (Z_to_bv 64 (usp - 64)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1452c D_1452c (Z_to_bv 64 (usp - 72)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14530 D_14530 (Z_to_bv 64 (usp - 80)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14534 D_14534 (Z_to_bv 64 (usp - 88)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_14538 D_14538 (Z_to_bv 64 (usp - 96)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1453c D_1453c (Z_to_bv 64 (usp - 104)) ltac:(apply (ustk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      apply mst_refl.
    - unfold UPK. post.
  Qed.

  Lemma upro2_run : forall regs M rom (c : Z),
    getr regs 10 = Z_to_bv 64 c ->
    exists r, msteps USEGS (mkst regs (0x145a4 : word) M rom) (mkst r (0x145bc : word) M rom)
      /\ getr r 14 = Z_to_bv 64 (crc_pre c) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 13 = Z_to_bv 64 23
      /\ getr r 11 = getr regs 11 /\ getr r 12 = getr regs 12 /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @rom]).
    intros regs M rom c R10.
    eexists. split.
    - stepz F_14544 D_14544.
      stepz F_14548 D_14548.
      stepi F_1454c D_1454c; gres; match goal with |- context [v_auipc ?p ?i] => wlit_closed (v_auipc p i) end.
      stepz F_14550 D_14550.
      stepz F_14554 D_14554. rewrite crc_pre_machine.
      stepz F_14558 D_14558.
      apply mst_refl.
    - post.
  Qed.

  Definition UKE : list reg := [3; 4; 10]%bv.

  Lemma uepi_run : forall regs M rom (retw : word) (usp : Z) (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word),
    v1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 (usp - 112) -> 112 <= usp < two64 ->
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
    exists r, msteps USEGS (mkst regs (0x14ca4 : word) M rom) (mkst r retw M rom)
      /\ getr r 10 = getr regs 10 /\ getr r 2 = Z_to_bv 64 usp /\ getr r 1 = v1
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24
      /\ getr r 25 = v25 /\ getr r 26 = v26 /\ getr r 27 = v27
      /\ lkeeps UKE regs r.
  Proof using fx. ltac2:(PinC.pin_clear [@fx; @rom]).
    intros regs M rom retw usp v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 Hv1 Hret R2 Husp
           E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
    eexists. split.
    - ldz F_14c44 D_14c44 v1 E1.
      ldz F_14c48 D_14c48 v8 E8.
      ldz F_14c4c D_14c4c v9 E9.
      ldz F_14c50 D_14c50 v18 E18.
      ldz F_14c54 D_14c54 v19 E19.
      ldz F_14c58 D_14c58 v20 E20.
      ldz F_14c5c D_14c5c v21 E21.
      ldz F_14c60 D_14c60 v22 E22.
      ldz F_14c64 D_14c64 v23 E23.
      ldz F_14c68 D_14c68 v24 E24.
      ldz F_14c6c D_14c6c v25 E25.
      ldz F_14c70 D_14c70 v26 E26.
      ldz F_14c74 D_14c74 v27 E27.
      stepz F_14c78 D_14c78.
      stepret F_14c7c D_14c7c retw ltac:(rwR; subst v1; reflexivity).
      apply mst_refl.
    - unfold UKE. post.
  Qed.
End TOP.


Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.

Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                       | eapply lkeeps_trans; [eassumption | solve_kb] ].

Theorem u0_crc32_z : U0_crc32_z_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Hnw; @Himg; @Hrd; @Hro]).
  unfold U0_crc32_z_stmt.
  intros regs m rom retw usp c adr len R1 Hret R2 R10 R11 R12 Hc Hadr Hlen Hnw Husp Hstk Hapart Himg Hrd.
  change (2 ^ 64) with two64 in Hc, Hnw, Husp.
  set (M := m13 m usp regs).
  assert (HMi : img_ok M) by (apply m13_img; [lia | exact Hstk | exact Himg]).
  assert (HMr : forall i, 0 <= i < len -> exists b : byte, rdn USEGS M (Z_to_bv 64 (adr + i)) 1 = Some [b])
    by (apply (readable_grows USEGS m M adr len (m13_grows m usp regs) Hrd)).
  assert (Hfm : frame_mod m M [(Z_to_bv 64 (usp - 112), 112%Z)]) by (apply m13_frame; lia).
  assert (HMb : forall a, adr <= a < adr + len -> byte_at USEGS M a = byte_at USEGS m a).
  { intros a Ha. apply byte_at_ext. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. u_norm. specialize (Hapart ltac:(lia)). lia. }
  pose proof (frame_ro m usp Husp Hstk Himg) as Hro. unfold RO_LO, RO_HI in Hro.
  assert (Hst8 : store_ok USEGS M (Z_to_bv 64 (usp - 112)) 8 = true)
    by (apply (ustk8 m _ usp); [exact Hstk | lia | apply m13_grows | lia | lia]).
  destruct (upro_run regs m rom usp R2 Husp Hstk) as (r1 & M1 & S2 & K1). fold M in M1.
  assert (S11 : getr r1 11 = Z_to_bv 64 adr) by (kb_chain; exact R11).
  assert (S10 : getr r1 10 = Z_to_bv 64 c) by (kb_chain; exact R10).
  destruct (upro2_run r1 M rom c S10) as (r2 & M2 & T14 & T10 & T13 & T11 & T12 & T2 & K2).
  rewrite S11 in T11. rewrite S2 in T2.
  assert (T12' : getr r2 12 = Z_to_bv 64 len) by (rewrite T12; kb_chain; exact R12).
  destruct (ubody_run M rom (byte_at USEGS m) adr len (usp - 112) HMi HMr HMb (byte_at_range USEGS m) Hnw
              ltac:(lia) Hlen Hst8 ltac:(lia) ltac:(unfold RO_LO, RO_HI; lia) Hapart
              r2 c T14 T10 T11 T12' T13 T2) as (r3 & m3 & M3 & U14 & K3 & Hm3).
  assert (EPA : exists r, msteps USEGS (mkst r3 (0x14c98 : word) m3 rom) (mkst r (0x14ca4 : word) m3 rom)
           /\ getr r 10 = Z_to_bv 64 (Z.lxor (crcT (byte_at USEGS m) adr len c) M32)
           /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ lkeeps UKB r3 r).
  { eexists. split.
    - stepz F_14c38 D_14c38.
      stepi F_14c3c D_14c3c; znorm.
      replace (v_srli (Z_to_bv 64 (-1)) 32) with (Z_to_bv 64 M32) by (apply bv_eq; vm_compute; reflexivity).
      stepz F_14c40 D_14c40.
      apply mst_refl.
    - repeat split; gres; rwR; [reflexivity | kb_chain; assumption | solve_lkeeps]. }
  destruct EPA as (r4 & M4 & V10 & V2 & K4).
  assert (Hm3' : m3 = M \/ exists v : word, m3 = wbytes M (Z_to_bv 64 (usp - 112)) (W8 v)).
  { destruct Hm3 as [-> | [q ->]]; [left; reflexivity | right]. eexists. unfold MS. reflexivity. }
  clear Hm3.
  assert (E1 : rdn USEGS m3 (Z_to_bv 64 (usp - 8)) 8 = Some (W8 (getr regs 1))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E8 : rdn USEGS m3 (Z_to_bv 64 (usp - 16)) 8 = Some (W8 (getr regs 8))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E9 : rdn USEGS m3 (Z_to_bv 64 (usp - 24)) 8 = Some (W8 (getr regs 9))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E18 : rdn USEGS m3 (Z_to_bv 64 (usp - 32)) 8 = Some (W8 (getr regs 18))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E19 : rdn USEGS m3 (Z_to_bv 64 (usp - 40)) 8 = Some (W8 (getr regs 19))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E20 : rdn USEGS m3 (Z_to_bv 64 (usp - 48)) 8 = Some (W8 (getr regs 20))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E21 : rdn USEGS m3 (Z_to_bv 64 (usp - 56)) 8 = Some (W8 (getr regs 21))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E22 : rdn USEGS m3 (Z_to_bv 64 (usp - 64)) 8 = Some (W8 (getr regs 22))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E23 : rdn USEGS m3 (Z_to_bv 64 (usp - 72)) 8 = Some (W8 (getr regs 23))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E24 : rdn USEGS m3 (Z_to_bv 64 (usp - 80)) 8 = Some (W8 (getr regs 24))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E25 : rdn USEGS m3 (Z_to_bv 64 (usp - 88)) 8 = Some (W8 (getr regs 25))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E26 : rdn USEGS m3 (Z_to_bv 64 (usp - 96)) 8 = Some (W8 (getr regs 26))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (E27 : rdn USEGS m3 (Z_to_bv 64 (usp - 104)) 8 = Some (W8 (getr regs 27))) by (destruct Hm3' as [-> | [v ->]]; subst M; unfold m13; rdn_solve).
  assert (Hfm3 : frame_mod m m3 [(Z_to_bv 64 (usp - 112), 112%Z)]).
  { destruct Hm3' as [-> | [v ->]]; [exact Hfm | subst M; apply m13s_frame; lia]. }
  destruct (uepi_run r4 m3 rom retw usp _ _ _ _ _ _ _ _ _ _ _ _ _ R1 Hret V2 Husp
              E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27)
    as (r5 & M5 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K5).
  exists r5, m3. split; [|split; [|split]].
  - eapply msteps_trans; [exact M1|].
    stepb_ft F_14540 D_14540 ltac:(rwR; zcond).
    eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|]. eapply msteps_trans; [exact M4 | exact M5].
  - rewrite W10, V10, (ucrcT_model (byte_at USEGS m) adr len (byte_at_range USEGS m) Hlen c), bl_bytes_at. reflexivity.
  - intros rr Hin. cbv [callee_saved In] in Hin.
    repeat (destruct Hin as [<- | Hin]);
      first [ rewrite W2; symmetry; exact R2
            | rewrite W1; exact R1 || (rewrite W1; reflexivity)
            | kb_chain; first [ reflexivity | assumption ]
            | assumption
            | destruct Hin ].
  - exact Hfm3.
Qed.

Theorem u0_crc32_z_null : U0_crc32_z_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
  unfold U0_crc32_z_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 Husp Hstk.
  change (2 ^ 64) with two64 in Husp.
  set (M := m13 m usp regs).
  destruct (upro_run regs m rom usp R2 Husp Hstk) as (r1 & M1 & S2 & K1). fold M in M1.
  assert (S11 : getr r1 11 = Z_to_bv 64 0) by (kb_chain; exact R11).
  assert (PRE : exists r, msteps USEGS (mkst r1 (0x145a0 : word) M rom) (mkst r (0x14ca4 : word) M rom)
           /\ getr r 10 = Z_to_bv 64 0 /\ getr r 2 = Z_to_bv 64 (usp - 112) /\ lkeeps UKB r1 r).
  { eexists. split.
    - stepb_tk F_14540 D_14540 ltac:(rwR; zcond).
      stepz F_145c4 D_145c4.
      stepj F_145c8 D_145c8.
      apply mst_refl.
    - repeat split; gres; rwR; first [reflexivity | assumption | solve_lkeeps]. }
  destruct PRE as (r2 & M2 & T10 & T2 & K2).
  destruct (uepi_run r2 M rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
              (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
              (getr regs 26) (getr regs 27) R1 Hret T2 Husp)
    as (r3 & M3 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K3).
  1-13: subst M; unfold m13; rdn_solve.
  exists r3, M. split; [|split; [|split]].
  - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
  - rewrite W10. exact T10.
  - intros rr Hin. cbv [callee_saved In] in Hin.
    repeat (destruct Hin as [<- | Hin]);
      first [ rewrite W2; symmetry; exact R2
            | kb_chain; first [ reflexivity | assumption ]
            | assumption
            | destruct Hin ].
  - subst M. apply m13_frame. lia.
Qed.

Theorem u0_crc32 : U0_crc32_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom; @Hnw; @Himg; @Hrd]).
  unfold U0_crc32_stmt.
  intros regs m rom retw usp c adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Hc Hadr Hnw Husp Hstk Hapart Himg Hrd.
  pose proof (mod32_range v) as Hl. change (2 ^ 32) with two32 in Hvl. rewrite Hvl in Hl.
  assert (PRE : exists r, msteps USEGS (mkst regs (0x14ce4 : word) m rom) (mkst r (0x14568 : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 10 = Z_to_bv 64 c
               /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ keeps_cs regs r)).
  { eexists. split.
    - stepz F_14c84 D_14c84. stepz F_14c88 D_14c88. rewrite Hvl.
      stepz F_14c8c D_14c8c.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity. apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps. }
  destruct PRE as (r1 & M1 & S1 & S2 & S10 & S11 & S12 & K1).
  destruct (u0_crc32_z r1 m rom retw usp c adr len S1 Hret S2 S10 S11 S12 Hc Hadr ltac:(lia) Hnw Husp Hstk Hapart Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.

Theorem u0_crc32_null : U0_crc32_null_stmt.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @m; @rom]).
  unfold U0_crc32_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 Husp Hstk.
  assert (PRE : exists r, msteps USEGS (mkst regs (0x14ce4 : word) m rom) (mkst r (0x14568 : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 11 = Z_to_bv 64 0 /\ lkeeps callee_saved regs r
               /\ (forall k, getr r k = getr regs k \/ k = 12%bv))).
  { eexists. split.
    - stepi F_14c84 D_14c84. stepi F_14c88 D_14c88.
      stepj F_14c8c D_14c8c.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity; [solve_lkeeps|].
      intros k. destruct (decide (k = 12%bv)) as [-> | Hk]; [right; reflexivity | left].
      rewrite !getr_other by exact Hk. reflexivity. }
  destruct PRE as (r1 & M1 & S1 & S2 & S11 & K1 & Hsame).
  destruct (u0_crc32_z_null r1 m rom retw usp S1 Hret S2 S11 Husp Hstk) as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split.
  - eapply keeps_cs_trans; [apply (proj2 (keeps_cs_lkeeps _ _)); exact K1 | exact K2].
  -
    exact F2.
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
Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                       | eapply lkeeps_trans; [eassumption | solve_kb] ].
End S0UFuzz_crc.
