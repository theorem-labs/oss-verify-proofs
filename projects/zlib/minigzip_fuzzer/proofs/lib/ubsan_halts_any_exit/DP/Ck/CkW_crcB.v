(*         2026-11-02 (HNE-2 plain P2): moved to gzio's plain image by                           (crc32 only). *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* mmap-port CkW_crcB (CK_P): checksum_fuzzer's S0Fuzz_crcB moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Ck Require Import CkWBase CkWCode CkW_crcA.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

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

  Definition BH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 5 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072).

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
    - lw_pl F_1da88 D_1da88 Hbs0 Hv0.
      lw_pl F_1da8c D_1da8c Hbs1 Hv1.
      lw_pl F_1da90 D_1da90 Hbs2 Hv2.
      lw_pl F_1da94 D_1da94 Hbs3 Hv3.
      lw_pl F_1da98 D_1da98 Hbs4 Hv4.
      stepz F_1da9c D_1da9c.
      stepz F_1daa0 D_1daa0. fold y0.
      stepz F_1daa4 D_1daa4. fold y1.
      stepz F_1daa8 D_1daa8. fold y2.
      stepz F_1daac D_1daac. fold y3.
      stepz F_1dab0 D_1dab0. fold y4.
      stepz F_1dab4 D_1dab4. stepz F_1dab8 D_1dab8. stepz F_1dabc D_1dabc. stepz F_1dac0 D_1dac0. stepz F_1dac4 D_1dac4.
      srliR F_1dac8 D_1dac8 y0 Hy0. srliR F_1dacc D_1dacc y1 Hy1. srliR F_1dad0 D_1dad0 y2 Hy2.
      srliR F_1dad4 D_1dad4 y3 Hy3. srliR F_1dad8 D_1dad8 y4 Hy4.
      stepz F_1dadc D_1dadc. stepz F_1dae0 D_1dae0. stepz F_1dae4 D_1dae4. stepz F_1dae8 D_1dae8. stepz F_1daec D_1daec.
      stepz F_1daf0 D_1daf0. stepz F_1daf4 D_1daf4. stepz F_1daf8 D_1daf8.
      stepz F_1dafc D_1dafc. stepz F_1db00 D_1db00. stepz F_1db04 D_1db04. stepz F_1db08 D_1db08. stepz F_1db0c D_1db0c.
      stepz F_1db10 D_1db10. stepz F_1db14 D_1db14. stepz F_1db18 D_1db18.
      apply mst_refl.
    - unfold B1. post.
  Qed.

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
    - lw_btab F_1db1c D_1db1c 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_1db20 D_1db20 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_1db24 D_1db24 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_1db28 D_1db28 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_1db2c D_1db2c 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_1db30 D_1db30 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_1db34 D_1db34 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_1db38 D_1db38 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_1db3c D_1db3c. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_1db40 D_1db40 y0 Hy0.
      stepz F_1db44 D_1db44. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_1db48 D_1db48 y1 Hy1.
      stepz F_1db4c D_1db4c. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_1db50 D_1db50 y2 Hy2.
      stepz F_1db54 D_1db54. stepz F_1db58 D_1db58. stepz F_1db5c D_1db5c. stepz F_1db60 D_1db60.
      stepz F_1db64 D_1db64. stepz F_1db68 D_1db68. stepz F_1db6c D_1db6c. stepz F_1db70 D_1db70.
      lw_btab F_1db74 D_1db74 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_1db78 D_1db78 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_1db7c D_1db7c 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_1db80 D_1db80 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_1db84 D_1db84. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_1db88 D_1db88 y3 Hy3.
      stepz F_1db8c D_1db8c. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_1db90 D_1db90 y4 Hy4.
      stepz F_1db94 D_1db94. stepz F_1db98 D_1db98. stepz F_1db9c D_1db9c. stepz F_1dba0 D_1dba0. stepz F_1dba4 D_1dba4.
      stepz F_1dba8 D_1dba8. stepz F_1dbac D_1dbac. stepz F_1dbb0 D_1dbb0.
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
    - stepz F_1dbb4 D_1dbb4. stepz F_1dbb8 D_1dbb8. stepz F_1dbbc D_1dbbc. stepz F_1dbc0 D_1dbc0. stepz F_1dbc4 D_1dbc4.
      stepz F_1dbc8 D_1dbc8. stepz F_1dbcc D_1dbcc. stepz F_1dbd0 D_1dbd0.
      stepz F_1dbd4 D_1dbd4. stepz F_1dbd8 D_1dbd8. stepz F_1dbdc D_1dbdc. stepz F_1dbe0 D_1dbe0. stepz F_1dbe4 D_1dbe4.
      lw_btab F_1dbe8 D_1dbe8 2 (Z.land (Z.shiftr y2 16) 255) (bT2 y2).
      lw_btab F_1dbec D_1dbec 2 (Z.land (Z.shiftr y3 16) 255) (bT2 y3).
      lw_btab F_1dbf0 D_1dbf0 2 (Z.land (Z.shiftr y4 16) 255) (bT2 y4).
      lw_btab F_1dbf4 D_1dbf4 3 (Z.shiftr (y0 mod two32) 24) (bT3 y0).
      lw_btab F_1dbf8 D_1dbf8 3 (Z.shiftr (y1 mod two32) 24) (bT3 y1).
      lw_btab F_1dbfc D_1dbfc 3 (Z.shiftr (y2 mod two32) 24) (bT3 y2).
      lw_btab F_1dc00 D_1dc00 3 (Z.shiftr (y3 mod two32) 24) (bT3 y3).
      lw_btab F_1dc04 D_1dc04 3 (Z.shiftr (y4 mod two32) 24) (bT3 y4).
      stepz F_1dc08 D_1dc08. stepz F_1dc0c D_1dc0c. stepz F_1dc10 D_1dc10. stepz F_1dc14 D_1dc14. stepz F_1dc18 D_1dc18.
      stepz F_1dc1c D_1dc1c. change (Z.lxor (Z.lxor (bT3 y0) (bT2 y0)) (L01 y0)) with (mlaneY y0).
      stepz F_1dc20 D_1dc20. change (Z.lxor (Z.lxor (bT3 y1) (bT2 y1)) (L01 y1)) with (mlaneY y1).
      stepz F_1dc24 D_1dc24. change (Z.lxor (Z.lxor (bT3 y2) (bT2 y2)) (L01 y2)) with (mlaneY y2).
      stepz F_1dc28 D_1dc28. change (Z.lxor (Z.lxor (bT3 y3) (bT2 y3)) (L01 y3)) with (mlaneY y3).
      stepz F_1dc2c D_1dc2c. change (Z.lxor (Z.lxor (bT3 y4) (bT2 y4)) (L01 y4)) with (mlaneY y4).
      apply mst_refl.
    - unfold BH. post.
  Qed.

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
        stepb_ft F_1dc30 D_1dc30 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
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
          stepb_tk F_1dc30 D_1dc30 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.
End CRCB.
End FXG.
