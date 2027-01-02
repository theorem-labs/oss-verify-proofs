(*         2026-11-02 (HNE-2 plain P2): moved to gzio's plain image by                           (crc32 only). *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* mmap-port CkW_crcC (CK_P): checksum_fuzzer's S0Fuzz_crcC moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Ck Require Import CkWBase CkWCode CkW_crcA CkW_crcB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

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

  Ltac mw1_step y F1 D1 F2 D2 F3 D3 F4 D4 F5 D5 F6 D6 :=
    stepz F1 D1; stepz F2 D2; stepz F3 D3;
    lw_ctab F4 D4 (Z.land y 255);
    stepz F5 D5; stepz F6 D6;
    change (Z.lxor (Z.shiftr (y mod two32) 8) (sx32 (ctab (Z.land y 255)))) with (mw1 y).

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
    - lw_pl F_1dc54 D_1dc54 Hbs0 Hv0.
      lw_pl F_1dc58 D_1dc58 Hbs1 Hv1.
      lw_pl F_1dc5c D_1dc5c Hbs2 Hv2.
      lw_pl F_1dc60 D_1dc60 Hbs3 Hv3.
      stepz F_1dc64 D_1dc64. fold y0.
      mw1_step y0 F_1dc68 D_1dc68 F_1dc6c D_1dc6c F_1dc70 D_1dc70 F_1dc74 D_1dc74 F_1dc78 D_1dc78 F_1dc7c D_1dc7c.
      mw1_step (mw1 y0) F_1dc80 D_1dc80 F_1dc84 D_1dc84 F_1dc88 D_1dc88 F_1dc8c D_1dc8c F_1dc90 D_1dc90 F_1dc94 D_1dc94.
      mw1_step (mw1 (mw1 y0)) F_1dc98 D_1dc98 F_1dc9c D_1dc9c F_1dca0 D_1dca0 F_1dca4 D_1dca4 F_1dca8 D_1dca8 F_1dcac D_1dcac.
      change (mw1 (mw1 (mw1 y0))) with (mw3 y0).
      stepz F_1dcb0 D_1dcb0. stepz F_1dcb4 D_1dcb4. stepz F_1dcb8 D_1dcb8.
      lw_ctab F_1dcbc D_1dcbc (Z.land (mw3 y0) 255).
      stepz F_1dcc0 D_1dcc0.
      stepz F_1dcc4 D_1dcc4.
      stepz F_1dcc8 D_1dcc8.
      stepz F_1dccc D_1dccc.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y0) 255))) (Z.lxor (Z.lxor x1 (sx32 (WD (a + 4)))) (Z.shiftr (mw3 y0 mod two32) 8)))
        with (mw4 (mw3 y0) (Z.lxor x1 (sx32 (WD (a + 4))))).
      apply mst_refl.
    - post.
  Qed.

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
    - mw1_step y1 F_1dcd0 D_1dcd0 F_1dcd4 D_1dcd4 F_1dcd8 D_1dcd8 F_1dcdc D_1dcdc F_1dce0 D_1dce0 F_1dce4 D_1dce4.
      mw1_step (mw1 y1) F_1dce8 D_1dce8 F_1dcec D_1dcec F_1dcf0 D_1dcf0 F_1dcf4 D_1dcf4 F_1dcf8 D_1dcf8 F_1dcfc D_1dcfc.
      mw1_step (mw1 (mw1 y1)) F_1dd00 D_1dd00 F_1dd04 D_1dd04 F_1dd08 D_1dd08 F_1dd0c D_1dd0c F_1dd10 D_1dd10 F_1dd14 D_1dd14.
      change (mw1 (mw1 (mw1 y1))) with (mw3 y1).
      stepz F_1dd18 D_1dd18. stepz F_1dd1c D_1dd1c. stepz F_1dd20 D_1dd20.
      lw_ctab F_1dd24 D_1dd24 (Z.land (mw3 y1) 255).
      stepz F_1dd28 D_1dd28.
      stepz F_1dd2c D_1dd2c.
      stepz F_1dd30 D_1dd30.
      stepz F_1dd34 D_1dd34.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y1) 255))) (Z.lxor (Z.lxor x2 (sx32 (WD (a + 8)))) (Z.shiftr (mw3 y1 mod two32) 8)))
        with (mw4 (mw3 y1) (Z.lxor x2 (sx32 (WD (a + 8))))).
      apply mst_refl.
    - post.
  Qed.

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
    - mw1_step y2 F_1dd38 D_1dd38 F_1dd3c D_1dd3c F_1dd40 D_1dd40 F_1dd44 D_1dd44 F_1dd48 D_1dd48 F_1dd4c D_1dd4c.
      mw1_step (mw1 y2) F_1dd50 D_1dd50 F_1dd54 D_1dd54 F_1dd58 D_1dd58 F_1dd5c D_1dd5c F_1dd60 D_1dd60 F_1dd64 D_1dd64.
      mw1_step (mw1 (mw1 y2)) F_1dd68 D_1dd68 F_1dd6c D_1dd6c F_1dd70 D_1dd70 F_1dd74 D_1dd74 F_1dd78 D_1dd78 F_1dd7c D_1dd7c.
      change (mw1 (mw1 (mw1 y2))) with (mw3 y2).
      stepz F_1dd80 D_1dd80. stepz F_1dd84 D_1dd84. stepz F_1dd88 D_1dd88.
      lw_ctab F_1dd8c D_1dd8c (Z.land (mw3 y2) 255).
      stepz F_1dd90 D_1dd90.
      stepz F_1dd94 D_1dd94.
      stepz F_1dd98 D_1dd98.
      stepz F_1dd9c D_1dd9c.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y2) 255))) (Z.lxor (Z.lxor x3 (sx32 (WD (a + 12)))) (Z.shiftr (mw3 y2 mod two32) 8)))
        with (mw4 (mw3 y2) (Z.lxor x3 (sx32 (WD (a + 12))))).
      apply mst_refl.
    - post.
  Qed.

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
    - mw1_step y3 F_1dda0 D_1dda0 F_1dda4 D_1dda4 F_1dda8 D_1dda8 F_1ddac D_1ddac F_1ddb0 D_1ddb0 F_1ddb4 D_1ddb4.
      mw1_step (mw1 y3) F_1ddb8 D_1ddb8 F_1ddbc D_1ddbc F_1ddc0 D_1ddc0 F_1ddc4 D_1ddc4 F_1ddc8 D_1ddc8 F_1ddcc D_1ddcc.
      stepz F_1ddd0 D_1ddd0. stepz F_1ddd4 D_1ddd4. stepz F_1ddd8 D_1ddd8.
      lw_ctab F_1dddc D_1dddc (Z.land (mw1 (mw1 y3)) 255).
      lw_pl F_1dde0 D_1dde0 Hbs4 Hv4.
      stepz F_1dde4 D_1dde4. stepz F_1dde8 D_1dde8.
      change (Z.lxor (Z.shiftr (mw1 (mw1 y3) mod two32) 8) (sx32 (ctab (Z.land (mw1 (mw1 y3)) 255)))) with (mw3 y3).
      stepz F_1ddec D_1ddec. stepz F_1ddf0 D_1ddf0. stepz F_1ddf4 D_1ddf4.
      lw_ctab F_1ddf8 D_1ddf8 (Z.land (mw3 y3) 255).
      stepz F_1ddfc D_1ddfc.
      stepz F_1de00 D_1de00.
      stepz F_1de04 D_1de04.
      stepz F_1de08 D_1de08.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y3) 255))) (Z.lxor (Z.lxor x4 (sx32 (WD (a + 16)))) (Z.shiftr (mw3 y3 mod two32) 8)))
        with (mw4 (mw3 y3) (Z.lxor x4 (sx32 (WD (a + 16))))).
      apply mst_refl.
    - post.
  Qed.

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
    - mw1_step y4 F_1de0c D_1de0c F_1de10 D_1de10 F_1de14 D_1de14 F_1de18 D_1de18 F_1de1c D_1de1c F_1de20 D_1de20.
      mw1_step (mw1 y4) F_1de24 D_1de24 F_1de28 D_1de28 F_1de2c D_1de2c F_1de30 D_1de30 F_1de34 D_1de34 F_1de38 D_1de38.
      mw1_step (mw1 (mw1 y4)) F_1de3c D_1de3c F_1de40 D_1de40 F_1de44 D_1de44 F_1de48 D_1de48 F_1de4c D_1de4c F_1de50 D_1de50.
      change (mw1 (mw1 (mw1 y4))) with (mw3 y4).
      stepz F_1de54 D_1de54. stepz F_1de58 D_1de58. stepz F_1de5c D_1de5c.
      lwu_ctab F_1de60 D_1de60 (Z.land (mw3 y4) 255).
      stepz F_1de64 D_1de64.
      stepz F_1de68 D_1de68.
      stepz F_1de6c D_1de6c.
      change (Z.lxor (Z.shiftr (mw3 y4 mod two32) 8) (ctab (Z.land (mw3 y4) 255))) with (mwf (mw3 y4)).
      stepz F_1de70 D_1de70.
      apply mst_refl.
    - post.
  Qed.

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
End FXG.
