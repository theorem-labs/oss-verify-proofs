(*         2026-11-02 (HNE-2 plain P2): moved to gzio's plain image by                           (crc32 only). *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* mmap-port CkW_crcA (CK_P): checksum_fuzzer's S0Fuzz_crcA moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Ck Require Import CkWBase CkWCode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

Definition KB : list reg := [1; 2; 3; 4; 25; 26; 27]%bv.

Section CRC.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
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

  Lemma t1_body : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x608)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x630)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 16 = Z_to_bv 64 (a + 1)
      /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a R10 R11 R14 Hc Ha.
    destruct (rd1 a Ha) as (b & Hb & Eb).
    eexists. split.
    - lbu_pl F_1df9c D_1df9c Hb Eb.
      stepz F_1dfa0 D_1dfa0.
      stepz F_1dfa4 D_1dfa4.
      stepz F_1dfa8 D_1dfa8.
      stepz F_1dfac D_1dfac.
      lwu_ctab F_1dfb0 D_1dfb0 (Z.land (Z.lxor (BA a) c) 255).
      srli8 F_1dfb4 D_1dfb4 c.
      stepz F_1dfb8 D_1dfb8.
      stepz F_1dfbc D_1dfbc. fold_crc.
      stepz F_1dfc0 D_1dfc0.
      apply mst_refl.
    - post.
  Qed.

  Lemma t1_loop : forall (k : nat) regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 (a + Z.of_nat (S k)) ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x608)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x634)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (S k)))
      /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a R10 R11 R14 R12 Hc Ha Hk.
    - destruct (t1_body regs c a R10 R11 R14 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S12 & S13 & K1).
      rewrite R12 in S12.
      eexists. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1dfc4 D_1dfc4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
        apply mst_refl.
      + gres. rewrite S14. reflexivity.
      + gres. exact S13.
      + solve_kb.
    - destruct (t1_body regs c a R10 R11 R14 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S12 & S13 & K1).
      rewrite R12 in S12.
      assert (S12' : getr r1 12 = Z_to_bv 64 (a + 1 + Z.of_nat (S k))) by (rewrite S12; f_equal; lia).
      destruct (IH r1 (crc_byte c (BA a)) (a + 1) S10 S11 S14 S12' ltac:(crc_rng) ltac:(lia) ltac:(lia))
        as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1dfc4 D_1dfc4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
        exact M2.
      + exact T14.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma t8_h1 : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x570)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))) (BA (a + 3)))
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a R10 R11 R14 Hc Ha Ha8.
    destruct (rd1 a ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - lbu_pl F_1de84 D_1de84 Hb0 Eb0.
      lbu_pl F_1de88 D_1de88 Hb1 Eb1.
      lbu_pl F_1de8c D_1de8c Hb2 Eb2.
      lbu_pl F_1de90 D_1de90 Hb3 Eb3.
      stepz F_1de94 D_1de94. stepz F_1de98 D_1de98. stepz F_1de9c D_1de9c. stepz F_1dea0 D_1dea0.
      lwu_ctab F_1dea4 D_1dea4 (Z.land (Z.lxor (BA a) c) 255).
      srli8 F_1dea8 D_1dea8 c.
      stepz F_1deac D_1deac. fold_crc.
      stepz F_1deb0 D_1deb0. stepz F_1deb4 D_1deb4. stepz F_1deb8 D_1deb8. stepz F_1debc D_1debc.
      lwu_ctab F_1dec0 D_1dec0 (Z.land (Z.lxor (BA (a + 1)) (crc_byte c (BA a))) 255).
      srli8 F_1dec4 D_1dec4 (crc_byte c (BA a)).
      stepz F_1dec8 D_1dec8. fold_crc.
      stepz F_1decc D_1decc. stepz F_1ded0 D_1ded0. stepz F_1ded4 D_1ded4. stepz F_1ded8 D_1ded8.
      lwu_ctab F_1dedc D_1dedc (Z.land (Z.lxor (BA (a + 2)) (crc_byte (crc_byte c (BA a)) (BA (a + 1)))) 255).
      srli8 F_1dee0 D_1dee0 (crc_byte (crc_byte c (BA a)) (BA (a + 1))).
      stepz F_1dee4 D_1dee4. fold_crc.
      stepz F_1dee8 D_1dee8. stepz F_1deec D_1deec. stepz F_1def0 D_1def0. stepz F_1def4 D_1def4.
      lwu_ctab F_1def8 D_1def8 (Z.land (Z.lxor (BA (a + 3)) (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2)))) 255).
      srli8 F_1defc D_1defc (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))).
      stepz F_1df00 D_1df00. fold_crc.
      apply mst_refl.
    - post.
  Qed.

  Lemma t8_h2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x570)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x5f8)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))) (BA (a + 7)))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (rd1 (a + 4) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 5) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 6) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 7) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - lbu_pl F_1df04 D_1df04 Hb0 Eb0.
      lbu_pl F_1df08 D_1df08 Hb1 Eb1.
      lbu_pl F_1df0c D_1df0c Hb2 Eb2.
      lbu_pl F_1df10 D_1df10 Hb3 Eb3.
      stepz F_1df14 D_1df14. stepz F_1df18 D_1df18. stepz F_1df1c D_1df1c. stepz F_1df20 D_1df20.
      lwu_ctab F_1df24 D_1df24 (Z.land (Z.lxor (BA (a + 4)) c) 255).
      srli8 F_1df28 D_1df28 c.
      stepz F_1df2c D_1df2c. fold_crc.
      stepz F_1df30 D_1df30. stepz F_1df34 D_1df34. stepz F_1df38 D_1df38. stepz F_1df3c D_1df3c.
      lwu_ctab F_1df40 D_1df40 (Z.land (Z.lxor (BA (a + 5)) (crc_byte c (BA (a + 4)))) 255).
      srli8 F_1df44 D_1df44 (crc_byte c (BA (a + 4))).
      stepz F_1df48 D_1df48. fold_crc.
      stepz F_1df4c D_1df4c. stepz F_1df50 D_1df50. stepz F_1df54 D_1df54. stepz F_1df58 D_1df58.
      lwu_ctab F_1df5c D_1df5c (Z.land (Z.lxor (BA (a + 6)) (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5)))) 255).
      srli8 F_1df60 D_1df60 (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))).
      stepz F_1df64 D_1df64. fold_crc.
      stepz F_1df68 D_1df68. stepz F_1df6c D_1df6c. stepz F_1df70 D_1df70. stepz F_1df74 D_1df74.
      lwu_ctab F_1df78 D_1df78 (Z.land (Z.lxor (BA (a + 7)) (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6)))) 255).
      stepz F_1df7c D_1df7c.
      srli8 F_1df80 D_1df80 (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))).
      stepz F_1df84 D_1df84.
      stepz F_1df88 D_1df88. fold_crc.
      apply mst_refl.
    - post.
  Qed.

  Lemma bl8 : forall a, bl BA a 8 = [BA a; BA (a + 1); BA (a + 2); BA (a + 3); BA (a + 4); BA (a + 5); BA (a + 6); BA (a + 7)].
  Proof.
    intros a. cbn [bl].
    repeat match goal with
           | |- (_ :: _) = (_ :: _) => apply (f_equal2 (@cons Z))
           | |- byte_at _ _ _ = byte_at _ _ _ => f_equal; lia
           | |- @nil _ = @nil _ => reflexivity
           end.
  Qed.

  Lemma t8_iter : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x5f8)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a 8))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (t8_h1 regs c a R10 R11 R14 Hc Ha Ha8) as (r1 & M1 & S10 & S11 & S14 & S12 & S13 & S15 & K1).
    rewrite R12 in S12.
    destruct (t8_h2 r1 _ a n S10 S11 S14 S12 ltac:(crc_rng) Ha Ha8) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & T15 & K2).
    exists r2. split; [eapply msteps_trans; [exact M1 | exact M2]|].
    rewrite T13, T15, S13, S15. repeat split; try assumption.
    - rewrite T14, bl8, crc_bytes8. reflexivity.
    - solve_kb.
  Qed.

  Lemma t8_loop : forall (q : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 15 = Z_to_bv 64 7 ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 ->
    (1 <= q)%nat -> 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x5fc)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8 * Z.of_nat q)
      /\ getr r 12 = Z_to_bv 64 (n - 8 * Z.of_nat q)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (8 * q)))
      /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    induction q as [|q IH]; intros regs c a n R10 R11 R14 R12 R15 Hc Ha Han Hq Hn; [lia|].
    destruct (t8_iter regs c a n R10 R11 R14 R12 Hc Ha ltac:(lia)) as (r1 & M1 & S10 & S11 & S12 & S14 & S13 & S15 & K1).
    rewrite R15 in S15.
    destruct (Nat.eq_dec q 0) as [-> | Hq'].
    - eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1df8c D_1df8c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
        apply mst_refl.
      + gres. exact S10.
      + gres. rewrite S11. zbv.
      + gres. rewrite S12. zbv.
      + gres. rewrite S14. change (8 * 1)%nat with 8%nat. reflexivity.
      + gres. exact S13.
      + solve_kb.
    - destruct (IH r1 (crc_bytes c (bl BA a 8)) (a + 8) (n - 8) S10 S11 S14 S12 S15 ltac:(crc_rng) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & K2).
      exists r2. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1df8c D_1df8c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
        exact M2.
      + exact T10.
      + rewrite T11. zbv.
      + rewrite T12. zbv.
      + rewrite T14. replace (8 * S q)%nat with (8 + 8 * q)%nat by lia.
        rewrite bl_app, crc_bytes_app. change (Z.of_nat 8) with 8. reflexivity.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma tailB_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x5fc)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x634)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ getr r 13 = Z_to_bv 64 M32
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 R13 Hc Ha Han Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split; [|split]].
      + stepi F_1df90 D_1df90; znorm.
        replace (v_srli (Z_to_bv 64 (-1)) 32) with (Z_to_bv 64 M32) by (apply bv_eq; vm_compute; reflexivity).
        stepb_tk F_1df94 D_1df94 ltac:(rwR; rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + gres. rewrite R14. change (Z.to_nat 0) with 0%nat. rewrite crc_bytes_nil. reflexivity.
      + gres. reflexivity.
      + solve_kb.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x608)%Z) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 (a + Z.of_nat (S (Z.to_nat (n - 1)))) /\ getr r 13 = Z_to_bv 64 M32
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepi F_1df90 D_1df90; znorm.
          replace (v_srli (Z_to_bv 64 (-1)) 32) with (Z_to_bv 64 M32) by (apply bv_eq; vm_compute; reflexivity).
          stepb_ft F_1df94 D_1df94 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          stepz F_1df98 D_1df98.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & K1).
      destruct (t1_loop (Z.to_nat (n - 1)) r1 c a S10 S11 S14 S12 Hc Ha ltac:(lia)) as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [exact M2|]. split; [|split].
      + rewrite T14. replace (S (Z.to_nat (n - 1))) with (Z.to_nat n) by lia. reflexivity.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma tail_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x4e0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x634)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ getr r 13 = Z_to_bv 64 M32
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.lt_ge_cases n 8) as [Hs | Hb].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x5fc)%Z) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 13 = Z_to_bv 64 (-1) /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1de74 D_1de74. stepz F_1de78 D_1de78.
          stepb_tk F_1de7c D_1de7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & K1).
      destruct (tailB_run r1 c a n S10 S11 S14 S12 S13 Hc Ha Han Hn) as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [exact M2|]. split; [exact T14|]. split; [exact T13 | solve_kb].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 15 = Z_to_bv 64 7 /\ getr r 13 = Z_to_bv 64 (-1)
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1de74 D_1de74. stepz F_1de78 D_1de78.
          stepb_ft F_1de7c D_1de7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_1de80 D_1de80.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S15 & S13 & K1).
      set (q := Z.to_nat (n / 8)).
      assert (Hq : 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8).
      { subst q. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        pose proof (Z.div_mod n 8 ltac:(lia)). pose proof (Z.mod_pos_bound n 8 ltac:(lia)). lia. }
      destruct (t8_loop q r1 c a n S10 S11 S14 S12 S15 Hc Ha Han ltac:(subst q; pose proof (Z.div_le_lower_bound n 8 1 ltac:(lia) ltac:(lia)); lia) Hq)
        as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & K2).
      rewrite S13 in T13.
      destruct (tailB_run r2 _ (a + 8 * Z.of_nat q) (n - 8 * Z.of_nat q) T10 T11 T14 T12 T13 ltac:(crc_rng) ltac:(lia) ltac:(lia) ltac:(lia))
        as (r3 & M3 & U14 & U13 & K3).
      exists r3. split; [eapply msteps_trans; [exact M2 | exact M3]|]. split; [|split; [exact U13 | solve_kb]].
      rewrite U14. replace (Z.to_nat n) with (8 * q + Z.to_nat (n - 8 * Z.of_nat q))%nat by lia.
      rewrite bl_app, crc_bytes_app. replace (Z.of_nat (8 * q)) with (8 * Z.of_nat q) by lia. reflexivity.
  Qed.
End CRC.
End FXG.
