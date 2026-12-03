(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Startup_glue Zd_sdkit Zd_sdfill.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz Deflate FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzUD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation dl_iop := P.Zd_sdkit.dl_iop.

Lemma dchunks_iop : forall L ni no, dchunks (dl_iop L ni no) = dchunks L.
Proof.
  intros L ni no. destruct L. reflexivity.
Qed.
Lemma fw_W_iop : forall L ni no lo sp, fw_W (dl_iop L ni no) lo sp = fw_W L lo sp.
Proof.
  intros L ni no lo sp. destruct L. reflexivity.
Qed.
Lemma dlay_below_iop : forall L ni no lo hi, dlay_below L lo hi -> dlay_below (dl_iop L ni no) lo hi.
Proof.
  intros L ni no lo hi H. destruct L. exact H.
Qed.

Lemma DST_iopA : forall I segs (m : mem) L s ni no, DST I segs m L s -> DST I segs m (dl_iop L ni no) s.
Proof.
  intros I segs m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  destruct L. unfold P.Zd_sdkit.dl_iop. cbn.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.
Lemma DST_iop_backA : forall I segs (m : mem) L s ni no, DST I segs m (dl_iop L ni no) s -> DST I segs m L s.
Proof.
  intros I segs m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  destruct L. unfold P.Zd_sdkit.dl_iop in *. cbn in *.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.

Lemma DST_strmA : forall I segs (m : mem) L s c, DST I segs m L s -> DST I segs m L (set_strm s c).
Proof.
  intros I segs m L s c [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct s.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens; constructor; assumption.
Qed.
Lemma DST_strm_backA : forall I segs (m : mem) L s c, DST I segs m L (set_strm s c) -> DST I segs m L s.
Proof.
  intros I segs m L s c [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct s.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens; constructor; assumption.
Qed.

Lemma DST_oa_backA : forall I segs (m : mem) L T o a, DST I segs m L (ZSetDictFrameD.set_oa T o a) -> DST I segs m L T.
Proof.
  intros I segs m L T o a H. unfold ZSetDictFrameD.set_oa in H. exact (DST_strm_backA _ _ _ _ _ _ H).
Qed.

Lemma denvA_iop : forall RT Σ (m : mem) L ni no sp lo, denvA RT Σ m L sp lo -> denvA RT Σ m (dl_iop L ni no) sp lo.
Proof.
  intros RT Σ m L ni no sp lo H. destruct H. destruct L. constructor; assumption.
Qed.

Lemma sdA_dio_sep : forall L DD n lo hi,
  dlay_okA haI L -> dlay_below L lo hi -> 0x7fff7f800000 <= lo -> 0 < DD -> 0 <= n -> DD + n <= lo ->
  (apart DD n (dl_As L) DS_SIZE /\ apart DD n (dl_Aw L) (DS_WIN L) /\ apart DD n (dl_Ap L) (2 * DS_NPREV L) /\ apart DD n (dl_Ah L) (2 * DS_NHEAD L)
   /\ apart DD n (dl_Ab L) (DS_PEND L) /\ apart DD n (dl_S L) 112) ->
  dio_sep haI (dl_iop L DD lo) n 0 lo.
Proof.
  intros L DD n lo hi LAY BEL HLO HDD Hn HDn (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (dlayA_ranges _ _ LAY) as (R1 & R2 & R3 & R4 & R5 & R6).
  destruct L. unfold P.Zd_sdkit.dl_iop. unfold dlay_below in BEL. cbn in *.
  constructor; cbn; unfold apart in *; try lia.
  all: unfold sh_apart, shad, SHB; right; Z.div_mod_to_equations; lia.
Qed.

Lemma sdA_drep1 : forall (m : mem) (L : dlay) (sa : deflate_state) (z : zstrm) (DD no lo ao adler' : Z) (dict : list Z)
    (p1 p2 p3 : list byte) (resv : word),
  DST haI bsegs m L (set_wrap sa 0) ->
  rw_cells bsegs m (dl_S L) (zs_pub DD (zlength dict) (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
  rw_cells bsegs m (dl_S L + 48) (zs_priv_cells haI L (zs_msg z) (zs_data_type z) adler' p3 resv) ->
  DREP haI bsegs m (dl_iop L DD lo) (P.Zd_sdfill.sd_d0 sa dict no lo ao z adler').
Proof.
  intros until resv. intros ST PUB ZQ. unfold P.Zd_sdfill.sd_d0.
  split.
  -
    exists p1, p2, p3, resv.
    assert (ZS : rw_cells bsegs m (dl_S L) (zs_pub DD (zlength dict) (zs_total_in z) no ao (zs_total_out z) p1 p2
                                             ++ zs_priv_cells haI L (zs_msg z) (zs_data_type z) adler' p3 resv)).
    { apply (proj2 (Startup_glue.rw_cells_app bsegs m (dl_S L) _ _)). split; [exact PUB|].
      lazymatch goal with |- rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 by reflexivity end. exact ZQ. }
    unfold P.Zd_sdkit.dl_iop, zs_call_cells, zs_priv_cells, P.Zd_sdkit.sd_cs. unfold zs_pub, zs_priv_cells in ZS.
    cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm set_wrap cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out
         cs_total_out cs_msg cs_data_type cs_adler app] in ZS |- *.
    rewrite P.Zd_sdkit.outj_cell. rewrite Z.add_0_r. exact ZS.
  -
    apply DST_iopA. apply DST_strmA. exact ST.
Qed.

