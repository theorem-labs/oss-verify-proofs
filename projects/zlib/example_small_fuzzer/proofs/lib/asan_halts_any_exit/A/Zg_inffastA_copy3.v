(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_inffast_copy.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 183 of its 224 lines of code are new or changed and 436 lines of the source are left out. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_copy.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Zg_adler32_kitA.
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
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.slia ::= islia.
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
Section OPC.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31); ix_openk XO; pose proof HSg as (LV & FRS & SP0).

Definition opc_memA (sv0 : word) (obF : arr) (outF : Z) (me m' : mem) : Prop :=
  munch (ffWl X) me m' /\ wmono asegs me m' /\ mem_inv asegs m' /\ FRMC X s c r sv sv0 m' /\ OUTA X c obF outF m' /\ OBT obF outF.

Definition opcAB_post (fin hold bits len opv : Z) (x1 x18 : word) (frF : fromptr) (obF : arr) (outF : Z) (sv0 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x16 x21 m',
    ms' = FFCA X s c r F fc fin hold bits 0xa3a64 x1 (wz (ffromA X frF)) (wz (il_NO (ix_L X) + outF)) (wz len) x10 (wz (ffromA X frF)) (wz opv) (wz 0) x16
            (wz (il_NO (ix_L X) + outF)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_NO (ix_L X) + outF)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m'
    /\ opc_memA sv0 obF outF me m'.

Local Ltac opcAB_tac IH PC1 PC2 :=
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in let ACC := fresh "ACC" in let RD := fresh "RD" in let RV := fresh "RV" in let K := fresh "K" in
  let XO := fresh "XO" in
  intros fr ob out cnt len opv hold bits fin frF obF outF sv0 x1 x7 x10 x16 x18 x21 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol Hc Hk Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF;
  w3_open HS HSg XO; unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *; unfold ff_spA in *;
  pose proof (ffromA_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR;
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB; apply (f_equal Z.of_nat) in LOB;
  pose proof (xo_win _ XO) as XW;
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM'));
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0; unfold SHB, K_HIGH_SHADOW_hi in SR0;
  unfold ffWl, ff_spA in MU, AM;

  pose proof (src_acc1 RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC;
  sh_fact ACC (ffromA X fr) RS OK BB; clear ACC;
  sh_load RS; sh_br OK BB 16 PC1;

  pose proof (out_acc1 RT AF X Σ _ out XO HSg (AM _ MU WM) ltac:(lia)) as ACC;
  sh_fact ACC (il_NO (ix_L X) + out) RS OK BB; clear ACC;
  sh_load RS;
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromA X fr) RD RV; cp_ld RD RV;
  sh_br OK BB 7 PC2;

  zs; zs;
  set (v0 := fval (is_window s) ob fr) in *;
  cp_st OUT LOB ob out v0 RV;
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1;
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1;
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob);
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity);
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity);
  zs; zs; zs; zs; zs; br_cases K;
  [
    eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | assumption | lia] ];
    eapply FFCA_intro; ffregA
  |
    assert (E1 : cnt = 1) by lia;
    zs; apply evt_done; unfold opcAB_post, opc_memA; do 4 eexists;
    split; [ rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; rewrite EoutF, E1; eapply FFCA_intro; ffregA |];
    split; [exact MU|]; split; [exact WM|]; split; [assumption|];
    split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|];
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit];
    split; [exact OUT| exact OBT1] ].

Lemma ffA_opcA : forall k fr ob out cnt len opv hold bits fin frF obF outF sv0 (x1 x7 x10 x16 x18 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt asegs (opcAB_post fin hold bits len opv x1 x18 frF obF outF sv0 me)
    (FFCA X s c r F fc fin hold bits 0xa38e4 x1 (wz (ffromA X fr)) x7 (wz len) x10 (wz (ffromA X fr)) (wz opv) (wz cnt) x16
          (wz (il_NO (ix_L X) + out)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_NO (ix_L X) + out)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof. intros k; induction k as [|k IH]; [intros; lia| opcAB_tac IH 0xa38f4 0xa3908]. Qed.

Lemma ffA_opcB : forall k fr ob out cnt len opv hold bits fin frF obF outF sv0 (x1 x7 x10 x16 x18 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt asegs (opcAB_post fin hold bits len opv x1 x18 frF obF outF sv0 me)
    (FFCA X s c r F fc fin hold bits 0xa397c x1 (wz (ffromA X fr)) x7 (wz len) x10 (wz (ffromA X fr)) (wz opv) (wz cnt) x16
          (wz (il_NO (ix_L X) + out)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_NO (ix_L X) + out)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof. intros k; induction k as [|k IH]; [intros; lia| opcAB_tac IH 0xa398c 0xa39a0]. Qed.

Definition opcC_post (fin hold bits len opv : Z) (x1 x18 : word) (frF : fromptr) (obF : arr) (outF : Z) (sv0 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x21 m',
    ms' = FFCA X s c r F fc fin hold bits 0xa3b84 x1 (wz (ffromA X frF)) (wz (ffromA X frF)) (wz len) (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF + 1))
            (wz (il_NO (ix_L X) + outF)) (wz opv) (wz 0) (wz (il_NO (ix_L X) + outF)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_NO (ix_L X) + outF))
            (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m'
    /\ opc_memA sv0 obF outF me m'.

Lemma ffA_opcC : forall k fr ob out cnt len opv hold bits fin frF obF outF sv0 (x1 x10 x13 x18 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt asegs (opcC_post fin hold bits len opv x1 x18 frF obF outF sv0 me)
    (FFCA X s c r F fc fin hold bits 0xa3698 x1 (wz (ffromA X fr)) (wz (ffromA X fr)) (wz len) x10 (wz (il_NO (ix_L X) + out + 1)) x13 (wz opv) (wz cnt)
          (wz (il_NO (ix_L X) + out)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_NO (ix_L X) + out)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros fr ob out cnt len opv hold bits fin frF obF outF sv0 x1 x10 x13 x18 x21 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol Hc Hk Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF.
  w3_open HS HSg XO. unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (ffromA_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.

  pose proof (src_acc1 RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC.
  sh_fact ACC (ffromA X fr) RS OK BB. clear ACC.
  sh_load RS. zs. sh_br OK BB 11 0xa36ac.

  pose proof (out_acc1 RT AF X Σ _ out XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromA X fr) RD RV. cp_ld RD RV.
  sh_br OK BB 21 0xa36c0.
  zs. zs.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  zs. zs. zs. zs. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | assumption | lia] ].
    eapply FFCA_intro; ffregA.
  - assert (E1 : cnt = 1) by lia.
    zs. apply evt_done. unfold opcC_post, opc_memA. do 2 eexists.
    split; [ rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; rewrite EoutF, E1; eapply FFCA_intro; ffregA |].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|].
    rewrite EobF1, EoutF, E1. change (Z.to_nat (1 - 1)) with 0%nat. cbn [cblit].
    split; [exact OUT| exact OBT1].
Qed.

Definition opcD_post (fin hold bits len : Z) (x1 x18 x29 : word) (frF : fromptr) (obF : arr) (outF : Z) (sv0 : word) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x11 x21 m',
    ms' = FFCA X s c r F fc fin hold bits 0xa3c10 x1 x6 (wz (il_NO (ix_L X) + outF)) (wz len) (wz (il_NO (ix_L X) + outF)) x11
            (wz (il_NO (ix_L X) + outF)) (wz 0) (wz (ffromA X frF)) (wz (ffromA X frF)) x18 x21 (wz (il_S (ix_L X) + 32)) x29
            (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m'
    /\ opc_memA sv0 obF outF me m'.

Lemma ffA_opcD : forall k fr ob out cnt len hold bits fin frF obF outF sv0 (x1 x6 x7 x11 x18 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c ob out m -> mem_inv asegs m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt asegs (opcD_post fin hold bits len x1 x18 x29 frF obF outF sv0 me)
    (FFCA X s c r F fc fin hold bits 0xa3b98 x1 x6 x7 (wz len) (wz (il_NO (ix_L X) + out)) x11 (wz (il_NO (ix_L X) + out)) (wz cnt)
          (wz (ffromA X fr)) (wz (ffromA X fr)) x18 x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros k; induction k as [|k IH]; [intros; lia|].
  intros fr ob out cnt len hold bits fin frF obF outF sv0 x1 x6 x7 x11 x18 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI Ho Hol Hc Hk Lob HOBT SR Rh Rb Rfin EfrF EobF EoutF.
  w3_open HS HSg XO. unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (ffromA_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU, AM.

  pose proof (src_acc1 RT AF X Σ s _ out fr cnt HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC.
  sh_fact ACC (ffromA X fr) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 6 0xa3ba8.

  pose proof (out_acc1 RT AF X Σ _ out XO HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out cnt (ffromA X fr) RD RV. cp_ld RD RV.
  sh_br OK BB 7 0xa3bbc.
  zs. zs.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  zs. zs. zs. zs. zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | assumption | lia] ].
    eapply FFCA_intro; ffregA.
  - assert (E1 : cnt = 1) by lia.
    zs. apply evt_done. unfold opcD_post, opc_memA. do 4 eexists.
    split; [ rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; rewrite EoutF, E1; eapply FFCA_intro; ffregA |].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|].
    rewrite EobF1, EoutF, E1. change (Z.to_nat (1 - 1)) with 0%nat. cbn [cblit].
    split; [exact OUT| exact OBT1].
Qed.
End OPC.
End RTS.
