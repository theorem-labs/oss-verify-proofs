(*                    crc32 chain onto the 1.4 round-trip image (                     code +0xec, two addi words re-read) of live ZL2C/S1/S0Fuzz_crcC.v md5                                  *)
(*              crc32 port (                    ) of live GzW/S1/S0Fuzz_crcC.v md5                                  onto rt292 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2C.S1 Require Import S0FuzzBase S0Fuzz_code S0Fuzz_crcA S0Fuzz_crcB.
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
    - lw_pl F_1b584 D_1b584 Hbs0 Hv0.
      lw_pl F_1b588 D_1b588 Hbs1 Hv1.
      lw_pl F_1b58c D_1b58c Hbs2 Hv2.
      lw_pl F_1b590 D_1b590 Hbs3 Hv3.
      stepz F_1b594 D_1b594. fold y0.
      mw1_step y0 F_1b598 D_1b598 F_1b59c D_1b59c F_1b5a0 D_1b5a0 F_1b5a4 D_1b5a4 F_1b5a8 D_1b5a8 F_1b5ac D_1b5ac.
      mw1_step (mw1 y0) F_1b5b0 D_1b5b0 F_1b5b4 D_1b5b4 F_1b5b8 D_1b5b8 F_1b5bc D_1b5bc F_1b5c0 D_1b5c0 F_1b5c4 D_1b5c4.
      mw1_step (mw1 (mw1 y0)) F_1b5c8 D_1b5c8 F_1b5cc D_1b5cc F_1b5d0 D_1b5d0 F_1b5d4 D_1b5d4 F_1b5d8 D_1b5d8 F_1b5dc D_1b5dc.
      change (mw1 (mw1 (mw1 y0))) with (mw3 y0).
      stepz F_1b5e0 D_1b5e0. stepz F_1b5e4 D_1b5e4. stepz F_1b5e8 D_1b5e8.
      lw_ctab F_1b5ec D_1b5ec (Z.land (mw3 y0) 255).
      stepz F_1b5f0 D_1b5f0.
      stepz F_1b5f4 D_1b5f4.
      stepz F_1b5f8 D_1b5f8.
      stepz F_1b5fc D_1b5fc.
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
    - mw1_step y1 F_1b600 D_1b600 F_1b604 D_1b604 F_1b608 D_1b608 F_1b60c D_1b60c F_1b610 D_1b610 F_1b614 D_1b614.
      mw1_step (mw1 y1) F_1b618 D_1b618 F_1b61c D_1b61c F_1b620 D_1b620 F_1b624 D_1b624 F_1b628 D_1b628 F_1b62c D_1b62c.
      mw1_step (mw1 (mw1 y1)) F_1b630 D_1b630 F_1b634 D_1b634 F_1b638 D_1b638 F_1b63c D_1b63c F_1b640 D_1b640 F_1b644 D_1b644.
      change (mw1 (mw1 (mw1 y1))) with (mw3 y1).
      stepz F_1b648 D_1b648. stepz F_1b64c D_1b64c. stepz F_1b650 D_1b650.
      lw_ctab F_1b654 D_1b654 (Z.land (mw3 y1) 255).
      stepz F_1b658 D_1b658.
      stepz F_1b65c D_1b65c.
      stepz F_1b660 D_1b660.
      stepz F_1b664 D_1b664.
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
    - mw1_step y2 F_1b668 D_1b668 F_1b66c D_1b66c F_1b670 D_1b670 F_1b674 D_1b674 F_1b678 D_1b678 F_1b67c D_1b67c.
      mw1_step (mw1 y2) F_1b680 D_1b680 F_1b684 D_1b684 F_1b688 D_1b688 F_1b68c D_1b68c F_1b690 D_1b690 F_1b694 D_1b694.
      mw1_step (mw1 (mw1 y2)) F_1b698 D_1b698 F_1b69c D_1b69c F_1b6a0 D_1b6a0 F_1b6a4 D_1b6a4 F_1b6a8 D_1b6a8 F_1b6ac D_1b6ac.
      change (mw1 (mw1 (mw1 y2))) with (mw3 y2).
      stepz F_1b6b0 D_1b6b0. stepz F_1b6b4 D_1b6b4. stepz F_1b6b8 D_1b6b8.
      lw_ctab F_1b6bc D_1b6bc (Z.land (mw3 y2) 255).
      stepz F_1b6c0 D_1b6c0.
      stepz F_1b6c4 D_1b6c4.
      stepz F_1b6c8 D_1b6c8.
      stepz F_1b6cc D_1b6cc.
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
    - mw1_step y3 F_1b6d0 D_1b6d0 F_1b6d4 D_1b6d4 F_1b6d8 D_1b6d8 F_1b6dc D_1b6dc F_1b6e0 D_1b6e0 F_1b6e4 D_1b6e4.
      mw1_step (mw1 y3) F_1b6e8 D_1b6e8 F_1b6ec D_1b6ec F_1b6f0 D_1b6f0 F_1b6f4 D_1b6f4 F_1b6f8 D_1b6f8 F_1b6fc D_1b6fc.
      stepz F_1b700 D_1b700. stepz F_1b704 D_1b704. stepz F_1b708 D_1b708.
      lw_ctab F_1b70c D_1b70c (Z.land (mw1 (mw1 y3)) 255).
      lw_pl F_1b710 D_1b710 Hbs4 Hv4.
      stepz F_1b714 D_1b714. stepz F_1b718 D_1b718.
      change (Z.lxor (Z.shiftr (mw1 (mw1 y3) mod two32) 8) (sx32 (ctab (Z.land (mw1 (mw1 y3)) 255)))) with (mw3 y3).
      stepz F_1b71c D_1b71c. stepz F_1b720 D_1b720. stepz F_1b724 D_1b724.
      lw_ctab F_1b728 D_1b728 (Z.land (mw3 y3) 255).
      stepz F_1b72c D_1b72c.
      stepz F_1b730 D_1b730.
      stepz F_1b734 D_1b734.
      stepz F_1b738 D_1b738.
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
    - mw1_step y4 F_1b73c D_1b73c F_1b740 D_1b740 F_1b744 D_1b744 F_1b748 D_1b748 F_1b74c D_1b74c F_1b750 D_1b750.
      mw1_step (mw1 y4) F_1b754 D_1b754 F_1b758 D_1b758 F_1b75c D_1b75c F_1b760 D_1b760 F_1b764 D_1b764 F_1b768 D_1b768.
      mw1_step (mw1 (mw1 y4)) F_1b76c D_1b76c F_1b770 D_1b770 F_1b774 D_1b774 F_1b778 D_1b778 F_1b77c D_1b77c F_1b780 D_1b780.
      change (mw1 (mw1 (mw1 y4))) with (mw3 y4).
      stepz F_1b784 D_1b784. stepz F_1b788 D_1b788. stepz F_1b78c D_1b78c.
      lwu_ctab F_1b790 D_1b790 (Z.land (mw3 y4) 255).
      stepz F_1b794 D_1b794.
      stepz F_1b798 D_1b798.
      stepz F_1b79c D_1b79c.
      change (Z.lxor (Z.shiftr (mw3 y4 mod two32) 8) (ctab (Z.land (mw3 y4) 255))) with (mwf (mw3 y4)).
      stepz F_1b7a0 D_1b7a0.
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
  Proof using fx m rom adr0 len0 Himg Hrd Hnw Ha0.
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
