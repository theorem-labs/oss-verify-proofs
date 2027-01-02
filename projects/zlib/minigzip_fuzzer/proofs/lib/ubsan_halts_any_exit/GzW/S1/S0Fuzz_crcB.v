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
  FuzzLib FuzzZ FuzzCk FuzzMem S0FuzzBase S0Fuzz_code FuzzCrcLib S0Fuzz_crcA.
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
Definition KBB : list reg := [1; 2; 3; 4; 25; 26; 27; 6; 7; 10; 12; 13; 28; 29; 30]%bv.

Lemma KBB_KB : forall regs r, lkeeps KBB regs r -> lkeeps KB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (byte_at RSEGS m).
  #[local] Abbreviation WD := (Wd (byte_at RSEGS m)).

  Lemma BA_rng : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. apply BA_rng. Qed.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Definition BH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 5 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072).

  (* [comment removed for export] *)
  Definition B1 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 y0 /\ getr regs 5 = Z_to_bv 64 y1 /\ getr regs 17 = Z_to_bv 64 y2
    /\ getr regs 16 = Z_to_bv 64 y3 /\ getr regs 15 = Z_to_bv 64 y4 /\ getr regs 11 = Z_to_bv 64 (a + 20)
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (BTAB + Z.land y0 255 * 2 ^ 2)
    /\ getr regs 8 = Z_to_bv 64 (BTAB + Z.land y1 255 * 2 ^ 2)
    /\ getr regs 9 = Z_to_bv 64 (BTAB + Z.land y2 255 * 2 ^ 2)
    /\ getr regs 18 = Z_to_bv 64 (BTAB + Z.land y3 255 * 2 ^ 2)
    /\ getr regs 19 = Z_to_bv 64 (BTAB + Z.land y4 255 * 2 ^ 2)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y0 6) 1020)
    /\ getr regs 21 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y1 6) 1020)
    /\ getr regs 22 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y2 6) 1020)
    /\ getr regs 23 = Z_to_bv 64 (Z.shiftr y3 6)
    /\ getr regs 24 = Z_to_bv 64 (Z.shiftr y4 6).

  Lemma bb1 : forall regs (x0 x1 x2 x3 x4 a : Z),
    BH regs x0 x1 x2 x3 x4 a -> lrng (x0, x1, x2, x3, x4) -> adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x188)%Z) : word) m rom)
      /\ B1 r (Z.lxor (sx32 (WD a)) x0) (Z.lxor (sx32 (WD (a + 4))) x1) (Z.lxor (sx32 (WD (a + 8))) x2)
             (Z.lxor (sx32 (WD (a + 12))) x3) (Z.lxor (sx32 (WD (a + 16))) x4) a
      /\ lkeeps KBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a (R14 & R5 & R17 & R16 & R15 & R11 & R7 & R28 & R29 & R30) HL Ha Ha20.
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
    - lw_pl F_1cc2c D_1cc2c Hbs0 Hv0.
      lw_pl F_1cc30 D_1cc30 Hbs1 Hv1.
      lw_pl F_1cc34 D_1cc34 Hbs2 Hv2.
      lw_pl F_1cc38 D_1cc38 Hbs3 Hv3.
      lw_pl F_1cc3c D_1cc3c Hbs4 Hv4.
      stepz F_1cc40 D_1cc40.
      stepz F_1cc44 D_1cc44. fold y0.
      stepz F_1cc48 D_1cc48. fold y1.
      stepz F_1cc4c D_1cc4c. fold y2.
      stepz F_1cc50 D_1cc50. fold y3.
      stepz F_1cc54 D_1cc54. fold y4.
      stepz F_1cc58 D_1cc58. stepz F_1cc5c D_1cc5c. stepz F_1cc60 D_1cc60. stepz F_1cc64 D_1cc64. stepz F_1cc68 D_1cc68.
      srliR F_1cc6c D_1cc6c y0 Hy0. srliR F_1cc70 D_1cc70 y1 Hy1. srliR F_1cc74 D_1cc74 y2 Hy2.
      srliR F_1cc78 D_1cc78 y3 Hy3. srliR F_1cc7c D_1cc7c y4 Hy4.
      stepz F_1cc80 D_1cc80. stepz F_1cc84 D_1cc84. stepz F_1cc88 D_1cc88. stepz F_1cc8c D_1cc8c. stepz F_1cc90 D_1cc90.
      stepz F_1cc94 D_1cc94. stepz F_1cc98 D_1cc98. stepz F_1cc9c D_1cc9c.
      stepz F_1cca0 D_1cca0. stepz F_1cca4 D_1cca4. stepz F_1cca8 D_1cca8. stepz F_1ccac D_1ccac. stepz F_1ccb0 D_1ccb0.
      stepz F_1ccb4 D_1ccb4. stepz F_1ccb8 D_1ccb8. stepz F_1ccbc D_1ccbc.
      apply mst_refl.
    - unfold B1. post.
  Qed.

  (* [comment removed for export] *)
  Definition L01 (y : Z) : Z := Z.lxor (bT1 y) (bT0 y).

  Definition B2 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 (Z.shiftr (y0 mod two32) 24) /\ getr regs 5 = Z_to_bv 64 (Z.shiftr (y1 mod two32) 24)
    /\ getr regs 17 = Z_to_bv 64 (Z.shiftr (y2 mod two32) 24) /\ getr regs 16 = Z_to_bv 64 (Z.shiftr (y3 mod two32) 24)
    /\ getr regs 15 = Z_to_bv 64 (Z.shiftr (y4 mod two32) 24) /\ getr regs 11 = Z_to_bv 64 (a + 20)
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (L01 y0) /\ getr regs 8 = Z_to_bv 64 (L01 y1) /\ getr regs 9 = Z_to_bv 64 (L01 y2)
    /\ getr regs 18 = Z_to_bv 64 (L01 y3) /\ getr regs 19 = Z_to_bv 64 (L01 y4)
    /\ getr regs 20 = Z_to_bv 64 (bT2 y0) /\ getr regs 21 = Z_to_bv 64 (bT2 y1)
    /\ getr regs 22 = Z_to_bv 64 (Z.land (Z.shiftr y2 14) 1020)
    /\ getr regs 23 = Z_to_bv 64 (Z.land (Z.shiftr y3 14) 1020)
    /\ getr regs 24 = Z_to_bv 64 (Z.land (Z.shiftr y4 14) 1020).

  Lemma bb2 : forall regs (y0 y1 y2 y3 y4 a : Z),
    B1 regs y0 y1 y2 y3 y4 a ->
    0 <= y0 < two64 -> 0 <= y1 < two64 -> 0 <= y2 < two64 -> 0 <= y3 < two64 -> 0 <= y4 < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x188)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x220)%Z) : word) m rom)
      /\ B2 r y0 y1 y2 y3 y4 a
      /\ lkeeps KBB regs r.
  Proof.
    intros regs y0 y1 y2 y3 y4 a HB Hy0 Hy1 Hy2 Hy3 Hy4.
    destruct HB as (R14 & R5 & R17 & R16 & R15 & R11 & R7 & R28 & R29 & R30 & R31 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24).
    eexists. split.
    - lw_btab F_1ccc0 D_1ccc0 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_1ccc4 D_1ccc4 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_1ccc8 D_1ccc8 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_1cccc D_1cccc 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_1ccd0 D_1ccd0 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_1ccd4 D_1ccd4 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_1ccd8 D_1ccd8 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_1ccdc D_1ccdc 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_1cce0 D_1cce0. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_1cce4 D_1cce4 y0 Hy0.
      stepz F_1cce8 D_1cce8. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_1ccec D_1ccec y1 Hy1.
      stepz F_1ccf0 D_1ccf0. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_1ccf4 D_1ccf4 y2 Hy2.
      stepz F_1ccf8 D_1ccf8. stepz F_1ccfc D_1ccfc. stepz F_1cd00 D_1cd00. stepz F_1cd04 D_1cd04.
      stepz F_1cd08 D_1cd08. stepz F_1cd0c D_1cd0c. stepz F_1cd10 D_1cd10. stepz F_1cd14 D_1cd14.
      lw_btab F_1cd18 D_1cd18 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_1cd1c D_1cd1c 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_1cd20 D_1cd20 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_1cd24 D_1cd24 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_1cd28 D_1cd28. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_1cd2c D_1cd2c y3 Hy3.
      stepz F_1cd30 D_1cd30. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_1cd34 D_1cd34 y4 Hy4.
      stepz F_1cd38 D_1cd38. stepz F_1cd3c D_1cd3c. stepz F_1cd40 D_1cd40. stepz F_1cd44 D_1cd44. stepz F_1cd48 D_1cd48.
      stepz F_1cd4c D_1cd4c. stepz F_1cd50 D_1cd50. stepz F_1cd54 D_1cd54.
      apply mst_refl.
    - unfold B2. post.
  Qed.

  Lemma bb3 : forall regs (y0 y1 y2 y3 y4 a : Z),
    B2 regs y0 y1 y2 y3 y4 a ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0x220)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x29c)%Z) : word) m rom)
      /\ BH r (mlaneY y0) (mlaneY y1) (mlaneY y2) (mlaneY y3) (mlaneY y4) (a + 20)
      /\ lkeeps KBB regs r.
  Proof.
    intros regs y0 y1 y2 y3 y4 a HB.
    destruct HB as (R14 & R5 & R17 & R16 & R15 & R11 & R7 & R28 & R29 & R30 & R31 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24).
    eexists. split.
    - stepz F_1cd58 D_1cd58. stepz F_1cd5c D_1cd5c. stepz F_1cd60 D_1cd60. stepz F_1cd64 D_1cd64. stepz F_1cd68 D_1cd68.
      stepz F_1cd6c D_1cd6c. stepz F_1cd70 D_1cd70. stepz F_1cd74 D_1cd74.
      stepz F_1cd78 D_1cd78. stepz F_1cd7c D_1cd7c. stepz F_1cd80 D_1cd80. stepz F_1cd84 D_1cd84. stepz F_1cd88 D_1cd88.
      lw_btab F_1cd8c D_1cd8c 2 (Z.land (Z.shiftr y2 16) 255) (bT2 y2).
      lw_btab F_1cd90 D_1cd90 2 (Z.land (Z.shiftr y3 16) 255) (bT2 y3).
      lw_btab F_1cd94 D_1cd94 2 (Z.land (Z.shiftr y4 16) 255) (bT2 y4).
      lw_btab F_1cd98 D_1cd98 3 (Z.shiftr (y0 mod two32) 24) (bT3 y0).
      lw_btab F_1cd9c D_1cd9c 3 (Z.shiftr (y1 mod two32) 24) (bT3 y1).
      lw_btab F_1cda0 D_1cda0 3 (Z.shiftr (y2 mod two32) 24) (bT3 y2).
      lw_btab F_1cda4 D_1cda4 3 (Z.shiftr (y3 mod two32) 24) (bT3 y3).
      lw_btab F_1cda8 D_1cda8 3 (Z.shiftr (y4 mod two32) 24) (bT3 y4).
      stepz F_1cdac D_1cdac. stepz F_1cdb0 D_1cdb0. stepz F_1cdb4 D_1cdb4. stepz F_1cdb8 D_1cdb8. stepz F_1cdbc D_1cdbc.
      stepz F_1cdc0 D_1cdc0. change (Z.lxor (Z.lxor (bT3 y0) (bT2 y0)) (L01 y0)) with (mlaneY y0).
      stepz F_1cdc4 D_1cdc4. change (Z.lxor (Z.lxor (bT3 y1) (bT2 y1)) (L01 y1)) with (mlaneY y1).
      stepz F_1cdc8 D_1cdc8. change (Z.lxor (Z.lxor (bT3 y2) (bT2 y2)) (L01 y2)) with (mlaneY y2).
      stepz F_1cdcc D_1cdcc. change (Z.lxor (Z.lxor (bT3 y3) (bT2 y3)) (L01 y3)) with (mlaneY y3).
      stepz F_1cdd0 D_1cdd0. change (Z.lxor (Z.lxor (bT3 y4) (bT2 y4)) (L01 y4)) with (mlaneY y4).
      apply mst_refl.
    - unfold BH. post.
  Qed.

  (* [comment removed for export] *)
  Lemma bbody : forall regs (x0 x1 x2 x3 x4 a : Z),
    BH regs x0 x1 x2 x3 x4 a -> lrng (x0, x1, x2, x3, x4) -> adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x29c)%Z) : word) m rom)
      /\ BH r (mlane x0 (WD a)) (mlane x1 (WD (a + 4))) (mlane x2 (WD (a + 8))) (mlane x3 (WD (a + 12))) (mlane x4 (WD (a + 16))) (a + 20)
      /\ lkeeps KBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a HB HL Ha Ha20.
    pose proof HL as HL'. cbn [lrng] in HL'. destruct HL' as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (bb1 regs x0 x1 x2 x3 x4 a HB HL Ha Ha20) as (r1 & M1 & HB1 & K1).
    destruct (bb2 r1 _ _ _ _ _ a HB1
                (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4)) as (r2 & M2 & HB2 & K2).
    destruct (bb3 r2 _ _ _ _ _ a HB2) as (r3 & M3 & HB3 & K3).
    exists r3. split; [|split].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite !mlane_Y. exact HB3.
    - eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2 | exact K3].
  Qed.

  (* [comment removed for export] *)
  Lemma bloop : forall (k : nat) regs (x : lanes) (a : Z),
    (let '(x0, x1, x2, x3, x4) := x in BH regs x0 x1 x2 x3 x4 a) -> lrng x ->
    getr regs 6 = Z_to_bv 64 (a + 20 * Z.of_nat k) -> (1 <= k)%nat ->
    adr0 <= a -> a + 20 * Z.of_nat k <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) m rom) (mkst r ((symaddr (Symbols.Plain.s_crc32_z + 0x2a0)%Z) : word) m rom)
      /\ (let '(x0, x1, x2, x3, x4) := mrun BA k a x in BH r x0 x1 x2 x3 x4 (a + 20 * Z.of_nat k))
      /\ lkeeps KBB regs r.
  Proof.
    induction k as [|k IH]; intros regs x a HB HL R6 Hk Ha Hak; [lia|].
    destruct x as [[[[x0 x1] x2] x3] x4].
    destruct (bbody regs x0 x1 x2 x3 x4 a HB HL Ha ltac:(lia)) as (r1 & M1 & HB1 & K1).
    assert (S6 : getr r1 6 = Z_to_bv 64 (a + 20 * Z.of_nat (S k))) by (rewrite (K1 6%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R6).
    pose proof HB1 as HB1'. destruct HB1' as (S14 & S5 & S17 & S16 & S15 & S11 & _).
    destruct (Nat.eq_dec k 0) as [-> | Hk'].
    - eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1cdd4 D_1cdd4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
        apply mst_refl.
      + cbn [mrun mstep]. replace (a + 20 * Z.of_nat 1) with (a + 20) by lia. exact HB1.
      + exact K1.
    - destruct (IH r1 (mstep BA a (x0, x1, x2, x3, x4)) (a + 20)) as (r2 & M2 & HB2 & K2).
      + cbn [mstep]. exact HB1.
      + apply mstep_rng.
      + rewrite S6. zbv.
      + lia.
      + lia.
      + lia.
      + exists r2. split; [|split].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_1cdd4 D_1cdd4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.
End CRCB.
End GFX.
