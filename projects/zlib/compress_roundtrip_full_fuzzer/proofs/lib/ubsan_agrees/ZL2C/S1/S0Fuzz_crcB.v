(*                    crc32 chain onto the 1.4 round-trip image (                     code +0xec, two addi words re-read) of live ZL2C/S1/S0Fuzz_crcB.v md5                                  *)
(*              crc32 port (                    ) of live GzW/S1/S0Fuzz_crcB.v md5                                  onto rt292 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.World Require Import SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1 Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2C.S1 Require Import S0FuzzBase S0Fuzz_code S0Fuzz_crcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1 Require Import LiaFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks Require Import CkTables CkModel.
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
    - lw_pl F_1b3b8 D_1b3b8 Hbs0 Hv0.
      lw_pl F_1b3bc D_1b3bc Hbs1 Hv1.
      lw_pl F_1b3c0 D_1b3c0 Hbs2 Hv2.
      lw_pl F_1b3c4 D_1b3c4 Hbs3 Hv3.
      lw_pl F_1b3c8 D_1b3c8 Hbs4 Hv4.
      stepz F_1b3cc D_1b3cc.
      stepz F_1b3d0 D_1b3d0. fold y0.
      stepz F_1b3d4 D_1b3d4. fold y1.
      stepz F_1b3d8 D_1b3d8. fold y2.
      stepz F_1b3dc D_1b3dc. fold y3.
      stepz F_1b3e0 D_1b3e0. fold y4.
      stepz F_1b3e4 D_1b3e4. stepz F_1b3e8 D_1b3e8. stepz F_1b3ec D_1b3ec. stepz F_1b3f0 D_1b3f0. stepz F_1b3f4 D_1b3f4.
      srliR F_1b3f8 D_1b3f8 y0 Hy0. srliR F_1b3fc D_1b3fc y1 Hy1. srliR F_1b400 D_1b400 y2 Hy2.
      srliR F_1b404 D_1b404 y3 Hy3. srliR F_1b408 D_1b408 y4 Hy4.
      stepz F_1b40c D_1b40c. stepz F_1b410 D_1b410. stepz F_1b414 D_1b414. stepz F_1b418 D_1b418. stepz F_1b41c D_1b41c.
      stepz F_1b420 D_1b420. stepz F_1b424 D_1b424. stepz F_1b428 D_1b428.
      stepz F_1b42c D_1b42c. stepz F_1b430 D_1b430. stepz F_1b434 D_1b434. stepz F_1b438 D_1b438. stepz F_1b43c D_1b43c.
      stepz F_1b440 D_1b440. stepz F_1b444 D_1b444. stepz F_1b448 D_1b448.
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
    - lw_btab F_1b44c D_1b44c 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_1b450 D_1b450 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_1b454 D_1b454 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_1b458 D_1b458 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_1b45c D_1b45c 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_1b460 D_1b460 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_1b464 D_1b464 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_1b468 D_1b468 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_1b46c D_1b46c. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_1b470 D_1b470 y0 Hy0.
      stepz F_1b474 D_1b474. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_1b478 D_1b478 y1 Hy1.
      stepz F_1b47c D_1b47c. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_1b480 D_1b480 y2 Hy2.
      stepz F_1b484 D_1b484. stepz F_1b488 D_1b488. stepz F_1b48c D_1b48c. stepz F_1b490 D_1b490.
      stepz F_1b494 D_1b494. stepz F_1b498 D_1b498. stepz F_1b49c D_1b49c. stepz F_1b4a0 D_1b4a0.
      lw_btab F_1b4a4 D_1b4a4 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_1b4a8 D_1b4a8 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_1b4ac D_1b4ac 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_1b4b0 D_1b4b0 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_1b4b4 D_1b4b4. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_1b4b8 D_1b4b8 y3 Hy3.
      stepz F_1b4bc D_1b4bc. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_1b4c0 D_1b4c0 y4 Hy4.
      stepz F_1b4c4 D_1b4c4. stepz F_1b4c8 D_1b4c8. stepz F_1b4cc D_1b4cc. stepz F_1b4d0 D_1b4d0. stepz F_1b4d4 D_1b4d4.
      stepz F_1b4d8 D_1b4d8. stepz F_1b4dc D_1b4dc. stepz F_1b4e0 D_1b4e0.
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
    - stepz F_1b4e4 D_1b4e4. stepz F_1b4e8 D_1b4e8. stepz F_1b4ec D_1b4ec. stepz F_1b4f0 D_1b4f0. stepz F_1b4f4 D_1b4f4.
      stepz F_1b4f8 D_1b4f8. stepz F_1b4fc D_1b4fc. stepz F_1b500 D_1b500.
      stepz F_1b504 D_1b504. stepz F_1b508 D_1b508. stepz F_1b50c D_1b50c. stepz F_1b510 D_1b510. stepz F_1b514 D_1b514.
      lw_btab F_1b518 D_1b518 2 (Z.land (Z.shiftr y2 16) 255) (bT2 y2).
      lw_btab F_1b51c D_1b51c 2 (Z.land (Z.shiftr y3 16) 255) (bT2 y3).
      lw_btab F_1b520 D_1b520 2 (Z.land (Z.shiftr y4 16) 255) (bT2 y4).
      lw_btab F_1b524 D_1b524 3 (Z.shiftr (y0 mod two32) 24) (bT3 y0).
      lw_btab F_1b528 D_1b528 3 (Z.shiftr (y1 mod two32) 24) (bT3 y1).
      lw_btab F_1b52c D_1b52c 3 (Z.shiftr (y2 mod two32) 24) (bT3 y2).
      lw_btab F_1b530 D_1b530 3 (Z.shiftr (y3 mod two32) 24) (bT3 y3).
      lw_btab F_1b534 D_1b534 3 (Z.shiftr (y4 mod two32) 24) (bT3 y4).
      stepz F_1b538 D_1b538. stepz F_1b53c D_1b53c. stepz F_1b540 D_1b540. stepz F_1b544 D_1b544. stepz F_1b548 D_1b548.
      stepz F_1b54c D_1b54c. change (Z.lxor (Z.lxor (bT3 y0) (bT2 y0)) (L01 y0)) with (mlaneY y0).
      stepz F_1b550 D_1b550. change (Z.lxor (Z.lxor (bT3 y1) (bT2 y1)) (L01 y1)) with (mlaneY y1).
      stepz F_1b554 D_1b554. change (Z.lxor (Z.lxor (bT3 y2) (bT2 y2)) (L01 y2)) with (mlaneY y2).
      stepz F_1b558 D_1b558. change (Z.lxor (Z.lxor (bT3 y3) (bT2 y3)) (L01 y3)) with (mlaneY y3).
      stepz F_1b55c D_1b55c. change (Z.lxor (Z.lxor (bT3 y4) (bT2 y4)) (L01 y4)) with (mlaneY y4).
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
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0.
    induction k as [|k IH]; intros regs x a HB HL R6 Hk Ha Hak; [lia|].
    destruct x as [[[[x0 x1] x2] x3] x4].
    destruct (bbody regs x0 x1 x2 x3 x4 a HB HL Ha ltac:(lia)) as (r1 & M1 & HB1 & K1).
    assert (S6 : getr r1 6 = Z_to_bv 64 (a + 20 * Z.of_nat (S k))) by (rewrite (K1 6%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R6).
    pose proof HB1 as HB1'. destruct HB1' as (S14 & S5 & S17 & S16 & S15 & S11 & _).
    destruct (Nat.eq_dec k 0) as [-> | Hk'].
    - eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1b560 D_1b560 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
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
          stepb_tk F_1b560 D_1b560 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.
End CRCB.
End GFX.
