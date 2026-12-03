(* reloc14 f4abe80cc132a56b3d343be336318c68 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                        
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]




 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_crcA U0Fuzz_crcB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

Lemma mod4_add20 : forall a k, a mod 4 = 0 -> (a + 20 * k) mod 4 = 0.
Proof. intros a k H. replace (a + 20 * k) with (a + (5 * k) * 4) by lia. rewrite Z.mod_add by lia. exact H. Qed.

Section CRCD.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).
  Lemma rng32_64' : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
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

  (* ===================================================================== *)
  (** ** the alignment pre-loop                                              *)
  (* ===================================================================== *)

  (** one iteration         -> states+0x3c *)
  Lemma ual_step : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 -> 2 <= n < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xb4)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 (a + 1) /\ getr r 5 = Z_to_bv 64 (a + 1)
      /\ getr r 16 = Z_to_bv 64 (n - 1) /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 12 = Z_to_bv 64 (n - 1)
      /\ getr r 6 = Z_to_bv 64 ((a + 1) mod 4)
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hn.
    destruct (rd1 m BA adr0 len0 Hrd Hba a Ha) as (b & Hb & Eb).
    eexists. split.
    - notrap F_crc32_z_x74 D_crc32_z_x74.
      lbu_pl F_crc32_z_x78 D_crc32_z_x78 Hb Eb.
      stepz F_crc32_z_x7c D_crc32_z_x7c. stepz F_crc32_z_x80 D_crc32_z_x80. stepz F_crc32_z_x84 D_crc32_z_x84. stepz F_crc32_z_x88 D_crc32_z_x88.
      lwu_ctab F_crc32_z_x8c D_crc32_z_x8c (Z.land (Z.lxor (BA a) c) 255).
      stepz F_crc32_z_x90 D_crc32_z_x90.
      stepi F_crc32_z_x94 D_crc32_z_x94; znorm. rewrite (zv_srli c 8) by crc_rng.
      stepz F_crc32_z_x98 D_crc32_z_x98.
      stepz F_crc32_z_x9c D_crc32_z_x9c.
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor (BA a) c) 255))) with (crc_byte c (BA a)).
      stepz F_crc32_z_xa0 D_crc32_z_xa0.
      stepb_ft F_crc32_z_xa4 D_crc32_z_xa4 ltac:(zcond).
      stepz F_crc32_z_xa8 D_crc32_z_xa8. rewrite land_3_mod.
      stepz F_crc32_z_xac D_crc32_z_xac. stepz F_crc32_z_xb0 D_crc32_z_xb0.
      apply mst_refl.
    - post.
  Qed.

  Lemma ual_loop : forall (k : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat k <= adr0 + len0 -> Z.of_nat k + 1 <= n < two64 ->
    a mod 4 <> 0 -> align4 a = Z.of_nat k ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + Z.of_nat k) /\ getr r 5 = Z_to_bv 64 (a + Z.of_nat k)
      /\ getr r 12 = Z_to_bv 64 (n - Z.of_nat k)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a k))
      /\ lkeeps UKB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hak Hn Hmod Hal.
    - exfalso. apply Hmod. apply (proj2 (align4_zero a)). exact Hal.
    - destruct (ual_step regs c a n R10 R17 R5 R16 R14 R13 R15 Hc ltac:(lia) ltac:(lia))
        as (r1 & M1 & S10 & S17 & S5 & S16 & S14 & S13 & S15 & S11 & S12 & S6 & K1).
      destruct (align4_cases a Hmod) as [[Ha1 Hz] | (Ha23 & Hnz & Hal')].
      + assert (k = 0%nat) by lia. subst k.
        eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_ft F_crc32_z_xb4 D_crc32_z_xb4 ltac:(rwR; rewrite Hz; zcond).
          stepj F_crc32_z_xb8 D_crc32_z_xb8.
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
          stepb_tk F_crc32_z_xb4 D_crc32_z_xb4 ltac:(zcond).
          exact M2.
        * exact T10.
        * rewrite T11. zbv.
        * rewrite T5. zbv.
        * rewrite T12. zbv.
        * rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
        * solve_kb.
  Qed.

  (**         -> states+0x50 *)
  Lemma ual_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 23 <= n < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x58)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + align4 a) /\ getr r 5 = Z_to_bv 64 (a + align4 a)
      /\ getr r 12 = Z_to_bv 64 (n - align4 a)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat (align4 a))))
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hc Ha Han Hn.
    pose proof (align4_range a) as Har. pose proof (Z.mod_pos_bound a 4 ltac:(lia)) as Hm4.
    destruct (Z.eq_dec (a mod 4) 0) as [Hz | Hnz].
    - pose proof (proj1 (align4_zero a) Hz) as Ha0'.
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + stepz F_crc32_z_x58 D_crc32_z_x58. rewrite land_3_mod, Hz.
        stepb_tk F_crc32_z_x5c D_crc32_z_x5c ltac:(zcond).
        stepz F_crc32_z_xc4 D_crc32_z_xc4.
        apply mst_refl.
      + post.
      + post.
      + post.
      + post.
      + gres. rewrite R14, Ha0'. cbn [Z.to_nat bl]. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
                         /\ getr r 16 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_crc32_z_x58 D_crc32_z_x58. rewrite land_3_mod.
          stepb_ft F_crc32_z_x5c D_crc32_z_x5c ltac:(zcond).
          stepz F_crc32_z_x60 D_crc32_z_x60. stepz F_crc32_z_x64 D_crc32_z_x64. stepz F_crc32_z_x68 D_crc32_z_x68. stepz F_crc32_z_x6c D_crc32_z_x6c.
          stepz F_crc32_z_x70 D_crc32_z_x70.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S17 & S5 & S16 & S14 & S13 & S15 & K1).
      destruct (ual_loop (Z.to_nat (align4 a)) r1 c a n S10 S17 S5 S16 S14 S13 S15 Hc Ha ltac:(lia) ltac:(lia) Hnz ltac:(lia))
        as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
      exists r2. split; [exact M2|]. rewrite Z2Nat.id in T11, T5, T12 by lia.
      repeat split; try assumption. solve_kb.
  Qed.

  (* ===================================================================== *)
  (** ** blks = len / 20, spilled to [sp + 0]                                *)
  (* ===================================================================== *)

  (** states+0x50 -> states+0x70 (the [beqz t2]); memory gets the spill *)
  Lemma ublks_calc : forall regs (c a n spv : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= n < two64 -> store_ok USEGS m (Z_to_bv 64 spv) 8 = true ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
                (mkst r ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) (wbytes m (Z_to_bv 64 spv) (word_to_le_bytes 8 (Z_to_bv 64 (n / 20)))) rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c /\ getr r 2 = Z_to_bv 64 spv
      /\ getr r 13 = Z_to_bv 64 (n / 20) /\ getr r 7 = Z_to_bv 64 (n / 20 - 1)
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n spv R10 R11 R5 R12 R14 R2 Hn Hst.
    pose proof (mulhu_range n MAGIC20 ltac:(lia) ltac:(unfold MAGIC20; lia)) as Hm.
    eexists. split.
    - stepz F_crc32_z_xc8 D_crc32_z_xc8. stepz F_crc32_z_xcc D_crc32_z_xcc. stepz F_crc32_z_xd0 D_crc32_z_xd0. stepz F_crc32_z_xd4 D_crc32_z_xd4.
      replace (Z_to_bv 64 79228162529021732852511591629) with (Z_to_bv 64 14757395258967641293)
        by (apply zv_eq; vm_compute; reflexivity).
      stepi F_crc32_z_xd8 D_crc32_z_xd8; znorm. rewrite (zv_mulhu n 14757395258967641293) by lia.
      stepi F_crc32_z_xdc D_crc32_z_xdc; znorm. change 14757395258967641293 with MAGIC20.
      rewrite (zv_srli (n * MAGIC20 / two64) 4) by exact Hm. rewrite (magic20_div n) by lia.
      stepz F_crc32_z_xe0 D_crc32_z_xe0.
      chain_step;
      [ reflexivity
      | eapply step_sd_at with (a := Z_to_bv 64 spv);
        [ exact F_crc32_z_xe4 | reflexivity | exact D_crc32_z_xe4
        | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
        | gres; reflexivity
        | exact Hst ]
      | step_simpl ].
      apply mst_refl.
    - post.
  Qed.

  (** blks >= 2: states+0x70 -> states+0xbc, lanes and table pointers initialised *)
  Lemma ublks_init2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (n / 20) -> getr regs 7 = Z_to_bv 64 (n / 20 - 1) ->
    0 <= n < two64 -> 2 <= n / 20 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom)
      /\ UBH r c 0 0 0 0 a
      /\ getr r 7 = Z_to_bv 64 (Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 5 = Z_to_bv 64 (a + 20 * Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R5 R12 R14 R13 R7 Hn Hb Hal.
    pose proof (Z.div_le_upper_bound n 20 n ltac:(lia) ltac:(lia)) as Hq1.
    eexists. split.
    - stepb_ft F_crc32_z_xe8 D_crc32_z_xe8 ltac:(zcond).
      stepz F_crc32_z_xec D_crc32_z_xec. stepz F_crc32_z_xf0 D_crc32_z_xf0. stepz F_crc32_z_xf4 D_crc32_z_xf4. stepz F_crc32_z_xf8 D_crc32_z_xf8.
      stepz F_crc32_z_xfc D_crc32_z_xfc. rewrite land_3_mod, Hal.
      stepz F_crc32_z_x100 D_crc32_z_x100. stepz F_crc32_z_x104 D_crc32_z_x104. stepz F_crc32_z_x108 D_crc32_z_x108. stepz F_crc32_z_x10c D_crc32_z_x10c.
      stepi F_crc32_z_x110 D_crc32_z_x110; gres; match goal with |- context [v_auipc ?p ?i] => wlit_closed (v_auipc p i) end.
      stepz F_crc32_z_x114 D_crc32_z_x114. stepz F_crc32_z_x118 D_crc32_z_x118. stepz F_crc32_z_x11c D_crc32_z_x11c. stepz F_crc32_z_x120 D_crc32_z_x120.
      stepz F_crc32_z_x124 D_crc32_z_x124. stepz F_crc32_z_x128 D_crc32_z_x128. stepz F_crc32_z_x12c D_crc32_z_x12c. stepz F_crc32_z_x130 D_crc32_z_x130.
      apply mst_refl.
    - unfold UBH. post.
  Qed.

  (** blks = 1: states+0x70 -> errmsgstr+0xd4 (zero lanes 1..4, alignment re-check falls through) *)
  Lemma ublks_init1 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 7 = Z_to_bv 64 (n / 20 - 1) -> n / 20 = 1 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 c /\ getr r 6 = Z_to_bv 64 0 /\ getr r 17 = Z_to_bv 64 0
          /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 0)
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R5 R12 R14 R7 Hb Hal.
    rewrite Hb in R7.
    eexists. split.
    - stepb_tk F_crc32_z_xe8 D_crc32_z_xe8 ltac:(zcond).
      stepz F_crc32_z_x314 D_crc32_z_x314. stepz F_crc32_z_x318 D_crc32_z_x318. stepz F_crc32_z_x31c D_crc32_z_x31c. stepz F_crc32_z_x320 D_crc32_z_x320.
      stepz F_crc32_z_x324 D_crc32_z_x324. rewrite land_3_mod, Hal.
      notrap F_crc32_z_x328 D_crc32_z_x328.
      apply mst_refl.
    - post.
  Qed.

  (** after the main loop: errmsgstr+0xac -> errmsgstr+0xd4 (cursor := end pointer, alignment re-check) *)
  Lemma upost_loop : forall regs (x0 x1 x2 x3 x4 e : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 6 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 5 = Z_to_bv 64 e ->
    e mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x304)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 x0 /\ getr r 6 = Z_to_bv 64 x1 /\ getr r 17 = Z_to_bv 64 x2
          /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4)
      /\ getr r 11 = Z_to_bv 64 e /\ getr r 12 = getr regs 12 /\ getr r 10 = getr regs 10 /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 e R14 R6 R17 R16 R15 R5 He.
    eexists. split.
    - stepz F_crc32_z_x304 D_crc32_z_x304.
      stepz F_crc32_z_x308 D_crc32_z_x308. rewrite land_3_mod, He.
      stepb_tk F_crc32_z_x30c D_crc32_z_x30c ltac:(zcond).
      apply mst_refl.
    - post.
  Qed.
End CRCD.
End FXG.
