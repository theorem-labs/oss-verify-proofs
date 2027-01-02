(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_ukit Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Local Notation HKq := (HK L flush rest0 lo r fj F fc me).
Local Notation HKr := (HKret L flush rest0 lo r fj F fc me).

Lemma huff_aexit : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> HKr Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> HKq Q Z_HUFF_HEAD Z0) ->
  HKq Q Z_HUFF_AOUT Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR KH0. unfold HK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. lay_open LAY. pose proof (lo_S _ LAY) as BKS.
  open_zs ZS. open_A GA. unfold huffR, Z_HUFF_AOUT. unfold HKret, Z_HUFF_EPI, huffR in KR. unfold HK, huffR, Z_HUFF_HEAD in KH0.
  zs. gF. zstep. al8 (dl_S L). gF.
  zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI.
  - zstep. replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
Qed.

Lemma huff_tail1 : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= flush <= 5 ->
  (flush = Z_FINISH -> HKq Q Z_HUFF_FBB (set_insert Y 0)) ->
  (flush <> Z_FINISH -> HKq Q Z_HUFF_SYMC (set_insert Y 0)) ->
  HKq Q Z_HUFF_TAIL Y.
Proof using CTX inp.
  intros Q Y HFL KB KS. unfold HK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold huffR, Z_HUFF_TAIL. unfold huff_frame in FR. unfold slow_W in MU. unfold Z_FINISH in KB, KS.
  unfold HK, huffR, Z_HUFF_FBB, Z_HUFF_SYMC in KB, KS.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. name_mem mB. zstep.
  assert (SI : HINV L flush rest0 lo r fj me (set_insert Y 0) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - eapply (KS ltac:(lia)). exact SI.
  - eapply (KB ltac:(lia)). exact SI.
Qed.

Lemma huff_symC : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^32 ->
  (ds_sym_next Z1 = 0 -> HKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> HKq Q Z_HUFF_FBC Z1) ->
  HKq Q Z_HUFF_SYMC Z1.
Proof using.
  intros Q Z1 Rsn K0 KC. unfold HK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_D GD. unfold huffR, Z_HUFF_SYMC.
  unfold HKret, Z_HUFF_EPI, huffR in K0. unfold HK, huffR, Z_HUFF_FBC in KC.
  destruct (Z_lt_le_dec (ds_sym_next Z1) (2^31)) as [SNs|SNb].
  - zs. rewrite ?sx32_wz by lia. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    +
      zs. eapply (K0 ltac:(lia)). exact SI.
    + eapply (KC ltac:(lia)). exact SI.
  -
    zs. rewrite ?(sx32_wz_big (ds_sym_next Z1)) by lia. zstep. if_cases KS; [kill_brh KS| clear KS].
    eapply (KC ltac:(lia)). exact SI.
Qed.

Lemma huff_finB : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> - 2 <= ds_wrap Z0 <= 2 -> ds_wrap Z0 <> 0 ->
  HKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  HKq Q Z_HUFF_FINB Z0.
Proof using CTX inp.
  intros Q Z0 Rao Rw Wn KR. unfold HK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. lay_open LAY. pose proof (lo_S _ LAY) as BKS.
  open_zs ZS. open_A GA. unfold huffR, Z_HUFF_FINB. unfold HKret, Z_HUFF_EPI, huffR in KR.
  zs. gF. zstep. al8 (dl_S L). gF.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - zs. zstep. zstep. if_cases KP; [|].
    + replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
      eapply KR. exact SI.
    + zs. rewrite ?sx32_wz by lia. zstep. if_cases KW; zify_cond KW; rewrite ?unsigned_lit in KW by lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
        eapply KR. exact SI.
      * exfalso. apply Wn. lia.
  - zs.
    replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zstep. eapply KR. exact SI.
Qed.

Lemma huff_finC : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  HKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  HKq Q Z_HUFF_FINC Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR. unfold HK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. lay_open LAY. pose proof (lo_S _ LAY) as BKS.
  open_zs ZS. open_A GA. unfold huffR, Z_HUFF_FINC. unfold HKret, Z_HUFF_EPI, huffR in KR.
  zs. gF. zstep. al8 (dl_S L). gF.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); f_equal; lia).
    eapply KR. exact SI.
  - zstep. replace (wz 1) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.
End HTAIL.
