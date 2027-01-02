(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments that say nothing
   about the proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_copy.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Local Ltac ffregA :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?ffromA_add, ?ffromA_succ, ?Z2Nat.id by lia; lia
        | Zg_inffast_defs.ffreg ].

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DO3.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_openk XO; pose proof HSg as (LV & FRS & SP0).
Local Ltac w3_fin MU WM FRM OUT HOBT :=
  apply evt_done; unfold w3_postA; do 10 eexists;
  split; [eapply FFLA_intro; cbn [f_hold f_in f_out f_bits]; unfold ff_spA; Zg_inffast_defs.ffreg|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|];
  split; [exact OUT| exact HOBT].

Definition DO3st (fin hold bits : Z) (pc : Z) (out0 i len dist : Z) (x1 x6 x7 x10 x11 x15 x21 : word) (m : mem) : machine_state :=
  FFCA X s c r F fc fin hold bits pc x1 x6 x7 (wz len) x10 x11 (wz (0 + - dist)) x15
       (wz (il_NO (ix_L X) + out0 + - dist + 1)) (wz (il_NO (ix_L X) + out0)) (wz (il_NO (ix_L X) + out0 + - dist)) x21
       (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) (wz i) (wz (il_S (ix_L X) + 8)) m.

Lemma ffA_do3t : forall out0 i ob out len dist hold bits fin obF outF (x1 x6 x7 x10 x11 x15 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv (wz (il_S (ix_L X) + 32)) m -> OUTA X c ob out m -> mem_inv asegs m ->
  out = out0 + i -> 0 <= i -> 0 <= out0 ->
  out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (DO3st fin hold bits 0xa4138 out0 i len dist x1 x6 x7 x10 x11 x15 x21 m).
Proof.
  intros out0 i ob out len dist hold bits fin obF outF x1 x6 x7 x10 x11 x15 x21 me m HS HSg HA Gwin MU WM FRM OUT MI Eout Hi Ho0 Hol Hlen Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO. unfold DO3st, FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.
  assert (SR : srcn s out (FOut (out - dist)) len) by (cbn; lia).
  subst obF outF.
  zs. zs. br_cases K0.
  -
    assert (E0 : len = 0) by lia. subst len.
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r.
    replace (il_NO (ix_L X) + out0 + i) with (il_NO (ix_L X) + out) by lia.
    w3_fin MU WM FRM OUT HOBT.
  -
    zs.
    pose proof (src_acc1 RT AF X Σ s _ out (FOut (out - dist)) len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC. unfold ffromA in ACC. cbn [faddr] in ACC.
    sh_fact ACC (il_NO (ix_L X) + out0 + - dist + i) RS OK BB. clear ACC.
    sh_load RS. sh_br OK BB 11 0xa4154.
    zs. zs.
    pose proof (out_acc1 RT AF X Σ _ out XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
    sh_fact ACC (il_NO (ix_L X) + out0 + i) RS OK BB. clear ACC.
    sh_load RS.
    cp_rd HS OUT Gwin MU WM HOBT SR (FOut (out - dist)) ob out len (il_NO (ix_L X) + out0 + i + (0 + - dist)) RD RV. cp_ld RD RV.
    sh_br OK BB 7 0xa4170.
    set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
    cp_st OUT LOB ob out v0 RV.
    pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
    zs. zs. br_cases K1.
    +
      assert (E1 : len = 1) by lia. subst len.
      zs. zs. zs. zs. zs. zs. zs. zs.
      change (Z.to_nat 1) with 1%nat. cbn [cblit]. subst v0.
      w3_fin MU WM FRM OUT OBT1.
    + assert (E2 : len = 2) by lia. subst len.
      pose proof (srcn_succ s out (FOut (out - dist)) 2 SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.

      zs.
      pose proof (src_acc1 RT AF X Σ s _ (out + 1) (FOut (out - dist + 1)) 1 HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. unfold ffromA in ACC. cbn [faddr] in ACC.
      sh_fact ACC (il_NO (ix_L X) + out0 + - dist + i + 1) RS OK BB. clear ACC.
      sh_load RS. zs. sh_br OK BB 15 0xa4194.
      zs. zs. zs.
      pose proof (out_acc1 RT AF X Σ _ (out + 1) XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
      sh_fact ACC (il_NO (ix_L X) + out0 + i + 1) RS OK BB. clear ACC.
      sh_load RS.
      cp_rd HS OUT Gwin MU WM OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) 1 (il_NO (ix_L X) + out0 + (0 + - dist) + i + 1) RD RV0. cp_ld RD RV0.
      zs. zs. zs.
      sh_br OK BB 15 0xa41c0.
      set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
      zs. cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
      pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
      zs. zs.
      change (Z.to_nat 2) with 2%nat. cbn [cblit from_succ]. subst v0 v1.
      replace (out + 2) with (out + 1 + 1) by lia.
      w3_fin MU WM FRM OUT OBT2.
Qed.

Lemma ffA_do3l : forall k out0 i ob out len dist hold bits fin obF outF (x1 x6 x7 x10 x11 x15 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv (wz (il_S (ix_L X) + 32)) m -> OUTA X c ob out m -> mem_inv asegs m ->
  out = out0 + i -> 0 <= i -> 0 <= out0 ->
  out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (DO3st fin hold bits 0xa404c out0 i len dist x1 x6 x7 x10 x11 x15 x21 m).
Proof.
  intros k. induction k as [|k IH]; intros out0 i ob out len dist hold bits fin obF outF x1 x6 x7 x10 x11 x15 x21 me m
    HS HSg HA Gwin MU WM FRM OUT MI Eout Hi Ho0 Hol H3 Hk Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF; [lia|].
  w3_open HS HSg XO. unfold DO3st, FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.
  assert (SR : srcn s out (FOut (out - dist)) len) by (cbn; lia).

  zs.
  pose proof (src_acc1 RT AF X Σ s _ out (FOut (out - dist)) len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC. unfold ffromA in ACC. cbn [faddr] in ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + - dist + i) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 11 0xa4060.
  zs. zs.
  pose proof (out_acc1 RT AF X Σ _ out XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR (FOut (out - dist)) ob out len (il_NO (ix_L X) + out0 + - dist + 1 + i + -1) RD RV. cp_ld RD RV.
  sh_br OK BB 21 0xa407c.
  set (v0 := fval (is_window s) ob (FOut (out - dist))) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out (FOut (out - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.

  zs.
  pose proof (src_acc1 RT AF X Σ s _ (out + 1) (FOut (out - dist + 1)) (len - 1) HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. unfold ffromA in ACC. cbn [faddr] in ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + - dist + i + 1) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 21 0xa4094.
  zs.
  pose proof (out_acc1 RT AF X Σ _ (out + 1) XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i + 1) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT1 SR1 (FOut (out - dist + 1)) (arr_set ob out v0) (out + 1) (len - 1) (il_NO (ix_L X) + out0 + - dist + 1 + i) RD RV0. cp_ld RD RV0.
  sh_br OK BB 1 0xa40ac.
  set (v1 := fval (is_window s) (arr_set ob out v0) (FOut (out - dist + 1))) in *.
  cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (FOut (out - dist + 1)) (len - 1) SR1 ltac:(lia)) as SR2. cbn [from_succ] in SR2.
  replace (out - dist + 1 + 1) with (out - dist + 2) in SR2 by lia.

  zs.
  pose proof (src_acc1 RT AF X Σ s _ (out + 1 + 1) (FOut (out - dist + 2)) (len - 1 - 1) HS HSg (AM _ MU WM) SR2 ltac:(lia) ltac:(lia)) as ACC. unfold ffromA in ACC. cbn [faddr] in ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + - dist + i + 2) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 7 0xa40c4.
  zs.
  pose proof (out_acc1 RT AF X Σ _ (out + 1 + 1) XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out0 + i + 2) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT2 SR2 (FOut (out - dist + 2)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (il_NO (ix_L X) + out0 + - dist + 1 + i + 1) RD RV1. cp_ld RD RV1.
  sh_br OK BB 15 0xa40dc.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (FOut (out - dist + 2))) in *.
  cp_st OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (FOut (out + 1 + 1 + 1 - dist)) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit from_succ].
    replace (out - dist + 1 + 1 + 1) with (out + 1 + 1 + 1 - dist) by lia. replace (out - dist + 1 + 1) with (out - dist + 2) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  clearbody ob3. clear HOBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0 RV1.

  zs. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH out0 (i + 3) ob3 (out + 1 + 1 + 1) (len - 3) dist);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact EobF3 | exact OBT3 | exact Lob3 | exact OUT | assumption | lia] ].
    unfold DO3st. eapply FFCA_intro; ffregA.
  - zs.
    eapply evt_eq; [| eapply (ffA_do3t out0 (i + 3) ob3 (out + 1 + 1 + 1) (len - 3) dist);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact EobF3 | exact OBT3 | exact Lob3 | exact OUT | assumption | lia] ].
    unfold DO3st. eapply FFCA_intro; ffregA.
Qed.

Lemma ffA_do3 : forall ob out len dist hold bits fin obF outF sv0 (x1 x6 x10 x11 x13 x15 x16 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt asegs (w3_postA X s c r sv F fc hold bits fin obF outF me)
    (FFCA X s c r F fc fin hold bits PA_FF_OUT x1 x6 (wz (il_S (ix_L X) + 8)) (wz len) x10 x11 x13 x15 x16 (wz (il_NO (ix_L X) + out)) (wz dist) x21
          (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros ob out len dist hold bits fin obF outF sv0 x1 x6 x10 x11 x13 x15 x16 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol H3 Lob HOBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO. unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA, PA_FF_OUT in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU.

  zs. zs. zs. zs. zs. zs. zs.
  eapply evt_eq; [| eapply (ffA_do3l (Z.to_nat len) out 0 ob out len dist);
    first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EobF | exact HOBT | assumption | lia] ].
  unfold DO3st. eapply FFCA_intro; ffregA.
Qed.
End DO3.
End RTS.
