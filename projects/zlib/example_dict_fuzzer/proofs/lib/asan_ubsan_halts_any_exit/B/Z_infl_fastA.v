(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA.
Import ListNotations.
Open Scope Z_scope.
Ltac gi_split_hyps := repeat match goal with H : _ /\ _ |- _ => let H1 := fresh "GS" in let H2 := fresh "GS" in destruct H as [H1 H2] end.
Ltac gi_lia_lean :=
  first [ solve [ trg_prune_nm; Zify.zify; xlia zchecker ]
        | solve [ trg_lia_d1 ]
        | solve [ gi_split_hyps; trg_prune_nm; Zify.zify; xlia zchecker ] ].
Ltac gi_lia_lean_st :=
  first [ gi_lia_lean
        | solve [ lazymatch goal with XO : ix_ok _ |- _ => pose proof (xo_stack' _ XO) end;
                  gi_split_hyps; trg_prune_nm; Zify.zify; xlia zchecker ] ].

Ltac gi_lia_full :=
  first [ zify_prune; first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker
                            | Zify.zify; xlia zchecker ]
        | Zify.zify; xlia zchecker ].
Ltac gi_lia_tuned := first [ gi_lia_lean_st | gi_lia_full ].
Ltac gi_lia := first [ gi_lia_lean | gi_lia_full ].
Ltac gi_isep_with XO f := let H := fresh "SEP" in pose proof (f _ XO) as H; unfold apart in H; gi_lia.
Ltac gi_isep_win XO f :=
  lazymatch goal with
  | HASW : ix_hasw _ = true |- _ =>
      let H := fresh "SEP" in let H2 := fresh "SEPW" in
      pose proof (f _ XO HASW) as H; pose proof (xo_win _ XO HASW) as H2; unfold apart, sh_apart in H, H2; gi_lia
  end.
Ltac gi_islia :=
  first [ exact I
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | gi_lia_lean | zsepA | isep ] ]
        | gi_lia_full
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | gi_lia_full | zsepA | isep ] ] ].
Ltac gi_cell_eq :=
  first [ reflexivity
        | solve [ repeat f_equal; first [ assumption | symmetry; assumption | gi_lia_lean ] ]
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by gi_lia; first [ reflexivity | Z.div_mod_to_equations; gi_lia ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; gi_lia
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; gi_lia
        | f_equal; gi_lia_full ].
Ltac ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(gi_lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); pose proof (FSL q l INq) as H1; pose proof (FRL q l INq) as H2;
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].
Ltac ck_close_commonF RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(gi_lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); pose proof (FSL q l INq) as H1; pose proof (FRL q l INq) as H2;
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; rewrite ?wz_wrap64; close_cells ZS end
          | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        rewrite ?wz_wrap64; lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].
Ltac gi_close_pre RT AF m :=
  lazymatch goal with |- _ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
    let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
    pose proof (xo_laysep _ XO) as XSEP;
    itr_groupsA MU WM;
    clear SEPNI SEPNO XSEP
  end end.
Lemma gi_EUB : forall X, ix_ok X -> bv_unsigned (Z_to_bv 64 (ix_spb X)) = ix_spb X.
Proof. intros X XO. pose proof (xo_stack _ XO). apply unsigned_lit. unfold STACK_WIN in *. lia. Qed.
Ltac gi_with k :=
  lazymatch goal with XO : ix_ok ?X |- _ =>
  lazymatch goal with HS : IΣ ?RT X ?Σ, AF : art_facts ?RT, HA : ART ?RT _ ?m, MU : munch _ ?m ?m1, WM : wmono bsegs ?m ?m1 |- _ =>
    k RT AF X Σ m m1 MU WM XO HS HA end end.
Ltac gi_s_intro il := apply il; ired.
Ltac gi_s_frame_imem := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM; shelve end).
Ltac gi_s_frame_imeml := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM; shelve end).
Ltac gi_s_saved := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]).
Ltac gi_s_fake := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
    let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(gi_lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); pose proof (FSL q l INq) as H1; pose proof (FRL q l INq) as H2;
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end).
Ltac gi_s_zs_with pre := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; pre; close_cells ZS; shelve end
        | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]).
Ltac gi_s_zs := gi_s_zs_with idtac.
Ltac gi_s_zs_ck := gi_s_zs_with ltac:(rewrite ?wz_wrap64).
Ltac gi_s_ist := constructor; ired.
Ltac gi_s_isA_with pre := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
  try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
  pre; lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32; shelve).
Ltac gi_s_isA := gi_s_isA_with idtac.
Ltac gi_s_isA_ck := gi_s_isA_with ltac:(rewrite ?wz_wrap64).
Ltac gi_s_isT := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT; shelve end ]).
Ltac gi_s_iwin := first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ].
Ltac gi_s_ilay := first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ].
Ltac gi_s_out := unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ].
Ltac gi_s_cp := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA =>
  lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end).
Ltac gi_itr1 MU WM :=
  lazymatch type of MU with
  | munch ?W ?ma ?mb =>
      match goal with
      | H : isA ?I ?sg ma ?L ?s |- _ => apply (isA_munch I sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : isT ?sg ma ?L ?s |- _ => apply (isT_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : ilens ?sg ma ?L ?s |- _ => apply (ilens_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iwork ?sg ma ?L ?s |- _ => apply (iwork_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : icodes ?sg ma ?L ?s |- _ => apply (icodes_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iwin ?sg ma ?L ?s |- _ => apply (iwin_munch sg ma mb L s W) in H;
          [ | exact MU
            | let NE := fresh "NEw" in intros NE;
              try (match goal with P : is_window_blk s <> None -> _ = true |- _ => let HW := fresh "HASW" in pose proof (P NE) as HW end);
              cbn [disjoint_from]; slia ]
      | H : izs ?I ?sg ma ?L ?c |- _ => apply (izs_munch I sg ma mb L W c) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iin ma ?X |- _ => unfold iin in H; apply (u8ro_transport bsegs W ma mb) in H; [ | exact MU | rewrite av8_length, Z2Nat.id by lia; cbn [disjoint_from]; slia ]; fold (iin mb X) in H
      | H : iout ma ?L ?rest0 ?c ?put |- _ => unfold iout in H; apply (u8arr_transport bsegs W ma mb) in H;
          [ | exact MU | exact WM | rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; slia ]; fold (iout mb L rest0 c put) in H
      end
  end.
Ltac gi_close_pre0 RT AF m :=
  lazymatch goal with |- _ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
    let SEPNI := fresh "GSEPNI" in let SEPNO := fresh "GSEPNO" in let XSEP := fresh "GXSEP" in
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
    pose proof (xo_laysep _ XO) as XSEP
  end end.
Ltac gi_itr2 := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA => do 2 try gi_itr1 MU WM).
Ltac gi_itr_rest := gi_with ltac:(fun RT AF X Σ m m1 MU WM XO HS HA => itr_groupsA MU WM).
