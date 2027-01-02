(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac
  FuzzLib FuzzZ FuzzCk FuzzMem S0FuzzBase S0Fuzz_code FuzzCrcLib S0Fuzz_crcA S0Fuzz_crcB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW.S1 Require Import LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW.S1.cks Require Import CkTables CkModel CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

Section CRCD.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).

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

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma al_step : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 13 = Z_to_bv 64 (a + 1) ->
    getr regs 15 = Z_to_bv 64 1 -> getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 -> 2 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x58)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x90)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 13 = Z_to_bv 64 (a + 1 + 1)
      /\ getr r 15 = Z_to_bv 64 1 /\ getr r 12 = Z_to_bv 64 (n - 1) /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 16 = Z_to_bv 64 ((a + 1) mod 4)
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R13 R15 R12 R14 Hc Ha Hn.
    destruct (rd1 m adr0 len0 Hrd a Ha) as (b & Hb & Eb).
    eexists. split.
    - lbu_pl F_1cb90 D_1cb90 Hb Eb.
      stepz F_1cb94 D_1cb94.
      stepz F_1cb98 D_1cb98. stepz F_1cb9c D_1cb9c. stepz F_1cba0 D_1cba0. stepz F_1cba4 D_1cba4.
      lwu_ctab F_1cba8 D_1cba8 (Z.land (Z.lxor (BA a) c) 255).
      stepz F_1cbac D_1cbac.
      stepi F_1cbb0 D_1cbb0; znorm. rewrite (zv_srli c 8) by crc_rng.
      stepz F_1cbb4 D_1cbb4.
      stepz F_1cbb8 D_1cbb8.
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor (BA a) c) 255))) with (crc_byte c (BA a)).
      stepb_ft F_1cbbc D_1cbbc ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
      stepz F_1cbc0 D_1cbc0. rewrite land_3_mod.
      stepz F_1cbc4 D_1cbc4.
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma al_loop : forall (k : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 13 = Z_to_bv 64 (a + 1) ->
    getr regs 15 = Z_to_bv 64 1 -> getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat k <= adr0 + len0 -> Z.of_nat k + 1 <= n < two64 ->
    a mod 4 <> 0 -> align4 a = Z.of_nat k ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x58)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + Z.of_nat k)
      /\ getr r 12 = Z_to_bv 64 (n - Z.of_nat k)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a k))
      /\ lkeeps KB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a n R10 R11 R13 R15 R12 R14 Hc Ha Hak Hn Hmod Hal.
    - exfalso. apply Hmod. apply (proj2 (align4_zero a)). exact Hal.
    - destruct (al_step regs c a n R10 R11 R13 R15 R12 R14 Hc ltac:(lia) ltac:(lia))
        as (r1 & M1 & S10 & S11 & S13 & S15 & S12 & S14 & S16 & K1).
      destruct (align4_cases a Hmod) as [[Ha1 Hz] | (Ha23 & Hnz & Hal')].
      + (* [comment removed for export] *)
        assert (k = 0%nat) by lia. subst k.
        eexists. split; [|split; [|split; [|split; [|split]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_ft F_1cbc8 D_1cbc8 ltac:(rwR; rewrite Hz; rewrite zc_eq by lia; reflexivity).
          apply mst_refl.
        * gres. exact S10.
        * gres. rewrite S11. zbv.
        * gres. rewrite S12. zbv.
        * gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
        * solve_kb.
      + pose proof (Z.mod_pos_bound (a + 1) 4 ltac:(lia)) as Hm4.
        destruct (IH r1 (crc_byte c (BA a)) (a + 1) (n - 1) S10 S11 S13 S15 S12 S14 ltac:(crc_rng)
                    ltac:(lia) ltac:(lia) ltac:(lia) Hnz ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
        exists r2. split; [|split; [|split; [|split; [|split]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_1cbc8 D_1cbc8 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          exact M2.
        * exact T10.
        * rewrite T11. zbv.
        * rewrite T12. zbv.
        * rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
        * solve_kb.
  Qed.

  (* [comment removed for export] *)
  Lemma al_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 23 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x48)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + align4 a)
      /\ getr r 12 = Z_to_bv 64 (n - align4 a)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat (align4 a))))
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hc Ha Han Hn.
    pose proof (align4_range a) as Har. pose proof (Z.mod_pos_bound a 4 ltac:(lia)) as Hm4.
    destruct (Z.eq_dec (a mod 4) 0) as [Hz | Hnz].
    - pose proof (proj1 (align4_zero a) Hz) as Ha0'.
      eexists. split; [|split; [|split; [|split; [|split]]]].
      + stepz F_1cb80 D_1cb80. rewrite land_3_mod, Hz.
        stepb_tk F_1cb84 D_1cb84 ltac:(rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + post.
      + post.
      + post.
      + gres. rewrite R14, Ha0'. cbn [Z.to_nat bl]. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x58)%Z) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 13 = Z_to_bv 64 (a + 1)
                         /\ getr r 15 = Z_to_bv 64 1 /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1cb80 D_1cb80. rewrite land_3_mod.
          stepb_ft F_1cb84 D_1cb84 ltac:(rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          stepz F_1cb88 D_1cb88. stepz F_1cb8c D_1cb8c.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S13 & S15 & S12 & S14 & K1).
      destruct (al_loop (Z.to_nat (align4 a)) r1 c a n S10 S11 S13 S15 S12 S14 Hc Ha ltac:(lia) ltac:(lia) Hnz ltac:(lia))
        as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      exists r2. split; [exact M2|]. rewrite Z2Nat.id in T11, T12 by lia.
      repeat split; try assumption. solve_kb.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition BK (regs r : bvmap 5 word) (c a n : Z) : Prop :=
    getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
    /\ getr r 6 = Z_to_bv 64 (n / 20) /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 16 = Z_to_bv 64 1
    /\ getr r 15 = Z_to_bv 64 (-20) /\ lkeeps KB regs r.

  Lemma blks_calc : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0xb8)%Z) : word) m rom)
      /\ BK regs r c a n.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hn.
    pose proof (mulhu_range n MAGIC20 ltac:(lia) ltac:(unfold MAGIC20; lia)) as Hm.
    eexists. split.
    - stepz F_1cbcc D_1cbcc. stepz F_1cbd0 D_1cbd0. stepz F_1cbd4 D_1cbd4. stepz F_1cbd8 D_1cbd8.
      stepz F_1cbdc D_1cbdc.
      replace (Z_to_bv 64 79228162529021732852511591629) with (Z_to_bv 64 14757395258967641293)
        by (apply zv_eq; vm_compute; reflexivity).
      stepi F_1cbe0 D_1cbe0; znorm. rewrite (zv_mulhu n 14757395258967641293) by lia.
      stepi F_1cbe4 D_1cbe4; znorm. change 14757395258967641293 with MAGIC20.
      rewrite (zv_srli (n * MAGIC20 / two64) 4) by exact Hm. rewrite (magic20_div n) by lia.
      stepz F_1cbe8 D_1cbe8.
      stepz F_1cbec D_1cbec.
      apply mst_refl.
    - unfold BK. post.
  Qed.

  (* [comment removed for export] *)
  Lemma blks_run2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 -> 2 <= n / 20 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) m rom)
      /\ BH r c 0 0 0 0 a
      /\ getr r 6 = Z_to_bv 64 (a + 20 * Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hn Hb.
    destruct (blks_calc regs c a n R10 R11 R12 R14 Hn) as (r1 & M1 & S10 & S11 & S12 & S14 & S6 & S13 & S16 & S15 & K1).
    pose proof (Z.div_le_upper_bound n 20 n ltac:(lia) ltac:(lia)) as Hq1.
    eexists. split.
    - eapply msteps_trans; [exact M1|].
      stepb_ft F_1cbf0 D_1cbf0 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
      stepz F_1cbf4 D_1cbf4. stepz F_1cbf8 D_1cbf8. stepz F_1cbfc D_1cbfc. stepz F_1cc00 D_1cc00.
      stepz F_1cc04 D_1cc04.
      stepi F_1cc08 D_1cc08; gres; match goal with |- context [v_auipc ?p ?i] => wlit_closed (v_auipc p i) end.
      stepz F_1cc0c D_1cc0c. stepz F_1cc10 D_1cc10.
      stepz F_1cc14 D_1cc14. stepz F_1cc18 D_1cc18. stepz F_1cc1c D_1cc1c. stepz F_1cc20 D_1cc20.
      stepz F_1cc24 D_1cc24. stepz F_1cc28 D_1cc28.
      apply mst_refl.
    - unfold BH. post.
  Qed.

  (* [comment removed for export] *)
  Lemma blks_run1 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> 0 <= n < two64 -> n / 20 = 1 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x2c0)%Z) : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 c /\ getr r 5 = Z_to_bv 64 0 /\ getr r 17 = Z_to_bv 64 0
          /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 0)
      /\ getr r 11 = Z_to_bv 64 a
      /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hn Hb.
    destruct (blks_calc regs c a n R10 R11 R12 R14 Hn) as (r1 & M1 & S10 & S11 & S12 & S14 & S6 & S13 & S16 & S15 & K1).
    eexists. split.
    - eapply msteps_trans; [exact M1|]. rewrite Hb in S6.
      stepb_tk F_1cbf0 D_1cbf0 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
      stepz F_1cde8 D_1cde8. stepz F_1cdec D_1cdec. stepz F_1cdf0 D_1cdf0. stepz F_1cdf4 D_1cdf4.
      apply mst_refl.
    - post.
  Qed.
End CRCD.
End GFX.
