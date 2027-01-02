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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW.S1.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

(* [comment removed for export] *)
Definition KBC : list reg := [1; 2; 3; 4; 25; 26; 27; 10; 13]%bv.
Definition KBC2 : list reg := [1; 2; 3; 4; 25; 26; 27; 10; 13; 12]%bv.

Lemma KBC2_KBC : forall regs r, lkeeps KBC2 regs r -> lkeeps KBC regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.
Lemma KBC_KB : forall regs r, lkeeps KBC regs r -> lkeeps KB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCC.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).
  #[local] Abbreviation WD := (Wd (byte_at RSEGS m)).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. intros; apply byte_at_range. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn RSEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof.
    intros a Ha Ha4. apply (rd4_bytes_at_v RSEGS m a (WD a)); [lia | lia | | reflexivity].
    intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
    replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Ltac mw1_step y F1 D1 F2 D2 F3 D3 F4 D4 F5 D5 F6 D6 :=
    stepz F1 D1; stepz F2 D2; stepz F3 D3;
    lw_ctab F4 D4 (Z.land y 255);
    stepz F5 D5; stepz F6 D6;
    change (Z.lxor (Z.shiftr (y mod two32) 8) (sx32 (ctab (Z.land y 255)))) with (mw1 y).

  (* [comment removed for export] *)
  Lemma lc1 : forall regs (x0 x1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 5 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x2c0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x33c)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 (Z.lxor (sx32 (WD a)) x0)) (Z.lxor x1 (sx32 (WD (a + 4)))))
      /\ getr r 17 = Z_to_bv 64 x2 /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 28 = Z_to_bv 64 (sx32 (WD (a + 8))) /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a R14 R5 R17 R16 R15 R11 R10 Ha Ha20.
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    set (y0 := Z.lxor (sx32 (WD a)) x0).
    eexists. split.
    - lw_pl F_1cdf8 D_1cdf8 Hbs0 Hv0.
      lw_pl F_1cdfc D_1cdfc Hbs1 Hv1.
      lw_pl F_1ce00 D_1ce00 Hbs2 Hv2.
      lw_pl F_1ce04 D_1ce04 Hbs3 Hv3.
      stepz F_1ce08 D_1ce08. fold y0.
      mw1_step y0 F_1ce0c D_1ce0c F_1ce10 D_1ce10 F_1ce14 D_1ce14 F_1ce18 D_1ce18 F_1ce1c D_1ce1c F_1ce20 D_1ce20.
      mw1_step (mw1 y0) F_1ce24 D_1ce24 F_1ce28 D_1ce28 F_1ce2c D_1ce2c F_1ce30 D_1ce30 F_1ce34 D_1ce34 F_1ce38 D_1ce38.
      mw1_step (mw1 (mw1 y0)) F_1ce3c D_1ce3c F_1ce40 D_1ce40 F_1ce44 D_1ce44 F_1ce48 D_1ce48 F_1ce4c D_1ce4c F_1ce50 D_1ce50.
      change (mw1 (mw1 (mw1 y0))) with (mw3 y0).
      stepz F_1ce54 D_1ce54. stepz F_1ce58 D_1ce58. stepz F_1ce5c D_1ce5c.
      lw_ctab F_1ce60 D_1ce60 (Z.land (mw3 y0) 255).
      stepz F_1ce64 D_1ce64.
      stepz F_1ce68 D_1ce68.
      stepz F_1ce6c D_1ce6c.
      stepz F_1ce70 D_1ce70.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y0) 255))) (Z.lxor (Z.lxor x1 (sx32 (WD (a + 4)))) (Z.shiftr (mw3 y0 mod two32) 8)))
        with (mw4 (mw3 y0) (Z.lxor x1 (sx32 (WD (a + 4))))).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma lc2 : forall regs (y1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y1 -> getr regs 17 = Z_to_bv 64 x2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 28 = Z_to_bv 64 (sx32 (WD (a + 8))) -> getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x33c)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x3a4)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y1) (Z.lxor x2 (sx32 (WD (a + 8)))))
      /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y1 x2 x3 x4 a R14 R17 R16 R15 R11 R10 R28 R29.
    eexists. split.
    - mw1_step y1 F_1ce74 D_1ce74 F_1ce78 D_1ce78 F_1ce7c D_1ce7c F_1ce80 D_1ce80 F_1ce84 D_1ce84 F_1ce88 D_1ce88.
      mw1_step (mw1 y1) F_1ce8c D_1ce8c F_1ce90 D_1ce90 F_1ce94 D_1ce94 F_1ce98 D_1ce98 F_1ce9c D_1ce9c F_1cea0 D_1cea0.
      mw1_step (mw1 (mw1 y1)) F_1cea4 D_1cea4 F_1cea8 D_1cea8 F_1ceac D_1ceac F_1ceb0 D_1ceb0 F_1ceb4 D_1ceb4 F_1ceb8 D_1ceb8.
      change (mw1 (mw1 (mw1 y1))) with (mw3 y1).
      stepz F_1cebc D_1cebc. stepz F_1cec0 D_1cec0. stepz F_1cec4 D_1cec4.
      lw_ctab F_1cec8 D_1cec8 (Z.land (mw3 y1) 255).
      stepz F_1cecc D_1cecc.
      stepz F_1ced0 D_1ced0.
      stepz F_1ced4 D_1ced4.
      stepz F_1ced8 D_1ced8.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y1) 255))) (Z.lxor (Z.lxor x2 (sx32 (WD (a + 8)))) (Z.shiftr (mw3 y1 mod two32) 8)))
        with (mw4 (mw3 y1) (Z.lxor x2 (sx32 (WD (a + 8))))).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma lc3 : forall regs (y2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x3a4)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x40c)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y2) (Z.lxor x3 (sx32 (WD (a + 12)))))
      /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y2 x3 x4 a R14 R16 R15 R11 R10 R29.
    eexists. split.
    - mw1_step y2 F_1cedc D_1cedc F_1cee0 D_1cee0 F_1cee4 D_1cee4 F_1cee8 D_1cee8 F_1ceec D_1ceec F_1cef0 D_1cef0.
      mw1_step (mw1 y2) F_1cef4 D_1cef4 F_1cef8 D_1cef8 F_1cefc D_1cefc F_1cf00 D_1cf00 F_1cf04 D_1cf04 F_1cf08 D_1cf08.
      mw1_step (mw1 (mw1 y2)) F_1cf0c D_1cf0c F_1cf10 D_1cf10 F_1cf14 D_1cf14 F_1cf18 D_1cf18 F_1cf1c D_1cf1c F_1cf20 D_1cf20.
      change (mw1 (mw1 (mw1 y2))) with (mw3 y2).
      stepz F_1cf24 D_1cf24. stepz F_1cf28 D_1cf28. stepz F_1cf2c D_1cf2c.
      lw_ctab F_1cf30 D_1cf30 (Z.land (mw3 y2) 255).
      stepz F_1cf34 D_1cf34.
      stepz F_1cf38 D_1cf38.
      stepz F_1cf3c D_1cf3c.
      stepz F_1cf40 D_1cf40.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y2) 255))) (Z.lxor (Z.lxor x3 (sx32 (WD (a + 12)))) (Z.shiftr (mw3 y2 mod two32) 8)))
        with (mw4 (mw3 y2) (Z.lxor x3 (sx32 (WD (a + 12))))).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma lc4 : forall regs (y3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x40c)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x478)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y3) (Z.lxor x4 (sx32 (WD (a + 16)))))
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y3 x4 a R14 R15 R11 R10 Ha Ha20.
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    eexists. split.
    - mw1_step y3 F_1cf44 D_1cf44 F_1cf48 D_1cf48 F_1cf4c D_1cf4c F_1cf50 D_1cf50 F_1cf54 D_1cf54 F_1cf58 D_1cf58.
      mw1_step (mw1 y3) F_1cf5c D_1cf5c F_1cf60 D_1cf60 F_1cf64 D_1cf64 F_1cf68 D_1cf68 F_1cf6c D_1cf6c F_1cf70 D_1cf70.
      stepz F_1cf74 D_1cf74. stepz F_1cf78 D_1cf78. stepz F_1cf7c D_1cf7c.
      lw_ctab F_1cf80 D_1cf80 (Z.land (mw1 (mw1 y3)) 255).
      lw_pl F_1cf84 D_1cf84 Hbs4 Hv4.
      stepz F_1cf88 D_1cf88. stepz F_1cf8c D_1cf8c.
      change (Z.lxor (Z.shiftr (mw1 (mw1 y3) mod two32) 8) (sx32 (ctab (Z.land (mw1 (mw1 y3)) 255)))) with (mw3 y3).
      stepz F_1cf90 D_1cf90. stepz F_1cf94 D_1cf94. stepz F_1cf98 D_1cf98.
      lw_ctab F_1cf9c D_1cf9c (Z.land (mw3 y3) 255).
      stepz F_1cfa0 D_1cfa0.
      stepz F_1cfa4 D_1cfa4.
      stepz F_1cfa8 D_1cfa8.
      stepz F_1cfac D_1cfac.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y3) 255))) (Z.lxor (Z.lxor x4 (sx32 (WD (a + 16)))) (Z.shiftr (mw3 y3 mod two32) 8)))
        with (mw4 (mw3 y3) (Z.lxor x4 (sx32 (WD (a + 16))))).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma lc5 : forall regs (y4 a n q : Z),
    getr regs 14 = Z_to_bv 64 y4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 q ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x478)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x4e0)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mwf (mw3 y4))
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q + n)
      /\ lkeeps KBC regs r.
  Proof.
    intros regs y4 a n q R14 R11 R10 R12 R13.
    eexists. split.
    - mw1_step y4 F_1cfb0 D_1cfb0 F_1cfb4 D_1cfb4 F_1cfb8 D_1cfb8 F_1cfbc D_1cfbc F_1cfc0 D_1cfc0 F_1cfc4 D_1cfc4.
      mw1_step (mw1 y4) F_1cfc8 D_1cfc8 F_1cfcc D_1cfcc F_1cfd0 D_1cfd0 F_1cfd4 D_1cfd4 F_1cfd8 D_1cfd8 F_1cfdc D_1cfdc.
      mw1_step (mw1 (mw1 y4)) F_1cfe0 D_1cfe0 F_1cfe4 D_1cfe4 F_1cfe8 D_1cfe8 F_1cfec D_1cfec F_1cff0 D_1cff0 F_1cff4 D_1cff4.
      change (mw1 (mw1 (mw1 y4))) with (mw3 y4).
      stepz F_1cff8 D_1cff8. stepz F_1cffc D_1cffc. stepz F_1d000 D_1d000.
      lwu_ctab F_1d004 D_1d004 (Z.land (mw3 y4) 255).
      stepz F_1d008 D_1d008.
      stepz F_1d00c D_1d00c.
      stepz F_1d010 D_1d010.
      change (Z.lxor (Z.shiftr (mw3 y4 mod two32) 8) (ctab (Z.land (mw3 y4) 255))) with (mwf (mw3 y4)).
      stepz F_1d014 D_1d014.
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma last_run : forall regs (x : lanes) (a n q : Z),
    (let '(x0, x1, x2, x3, x4) := x in
     getr regs 14 = Z_to_bv 64 x0 /\ getr regs 5 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
     /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4) ->
    getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 q ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x2c0)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x4e0)%Z) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mlastx BA x a)
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q + n)
      /\ lkeeps KBC regs r.
  Proof.
    intros regs [[[[x0 x1] x2] x3] x4] a n q (R14 & R5 & R17 & R16 & R15) R11 R10 R12 R13 Ha Ha20.
    destruct (lc1 regs x0 x1 x2 x3 x4 a R14 R5 R17 R16 R15 R11 R10 Ha Ha20) as (r1 & M1 & S14 & S17 & S16 & S15 & S11 & S10 & S28 & S29 & K1).
    destruct (lc2 r1 _ x2 x3 x4 a S14 S17 S16 S15 S11 S10 S28 S29) as (r2 & M2 & T14 & T16 & T15 & T11 & T10 & T29 & K2).
    destruct (lc3 r2 _ x3 x4 a T14 T16 T15 T11 T10 T29) as (r3 & M3 & U14 & U15 & U11 & U10 & K3).
    destruct (lc4 r3 _ x4 a U14 U15 U11 U10 Ha Ha20) as (r4 & M4 & V14 & V11 & V10 & K4).
    assert (K14 : lkeeps KBC2 regs r4).
    { eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4]. }
    assert (V12 : getr r4 12 = Z_to_bv 64 n) by (rewrite (K14 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R12).
    assert (V13 : getr r4 13 = Z_to_bv 64 q) by (rewrite (K14 13%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R13).
    destruct (lc5 r4 _ a n q V14 V11 V10 V12 V13) as (r5 & M5 & W14 & W11 & W10 & W12 & K5).
    exists r5. split; [|split; [|split; [|split; [|split]]]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4 | exact M5].
    - rewrite W14. reflexivity.
    - exact W11.
    - exact W10.
    - exact W12.
    - eapply lkeeps_trans; [apply KBC2_KBC; exact K14 | exact K5].
  Qed.
End CRCC.
End GFX.
