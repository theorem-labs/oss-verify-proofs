(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/A/Zc_zrdA.v from cmpb:B/Zc_zrdA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZTaintC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition zr_dCA (m : mem) (S : Z) (ch : list (Z * Z)) (x : dstream) : Prop :=
  exists (L : dlay) (sa : deflate_state),
    ch = dchunks L /\ dl_S L = S /\ DREPq haI bsegs m L sa (dz_z x) /\ DREL sa x /\ PATG2 sa /\ zstrm_okP (dz_z x).

Lemma zr_dCA_intro : forall m L sa x, DREPq haI bsegs m L sa (dz_z x) -> DREL sa x -> PATG2 sa -> zstrm_okP (dz_z x) ->
  zr_dCA m (dl_S L) (dchunks L) x.
Proof.
  intros m L sa x H1 H2 H3 H4. exists L, sa. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1|]. split; [exact H2|].
  split; [exact H3| exact H4].
Qed.

Lemma zr_dCA_frame : forall m m' S ch x, zr_dCA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_dCA m' S ch x.
Proof.
  intros m m' S ch x (L & sa & -> & <- & DQ & DR & PT & ZP) AG. exists L, sa.
  split; [reflexivity|]. split; [reflexivity|]. split; [| split; [exact DR| split; [exact PT| exact ZP]]].
  pose proof (st_lay _ _ _ _ _ _ (proj2 DQ)) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  apply (DREPq_agree haI bsegs m m' L sa (dz_z x) DQ).
  - apply (ag_blocks_of_pw haI _ m m' L LAY AG). intros a Ha. right. exact (in_dchunks L a Ha).
  - apply (agree_iv_of_pw _ m m' _ _ AG); [lia| lia|]. intros a Ha. left. unfold ZS_PUB, ZS_SIZEOF. lia.
Qed.

Lemma zr_dCA_stream : forall m S ch x, zr_dCA m S ch x -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j].
Proof.
  intros m S ch x (L & sa & _ & <- & ((p3 & resv & DZ) & _) & _).
  destruct (rw_cells_forget bsegs m _ _ DZ) as (j & H). exists j. unfold ZS_PUB. exact H.
Qed.

Lemma zr_dCA_shape : forall m S ch x, zr_dCA m S ch x ->
  exists L sa, ch = dchunks L /\ dl_S L = S /\ DREPq haI bsegs m L sa (dz_z x) /\ DREL sa x /\ zstrm_okP (dz_z x).
Proof.
  intros m S ch x (L & sa & E1 & E2 & DQ & DR & _ & ZP). exists L, sa.
  split; [exact E1|]. split; [exact E2|]. split; [exact DQ|]. split; [exact DR| exact ZP].
Qed.

Theorem zr_dCA_init : forall m L (G : N -> Z -> Z) lv, 0 <= lv <= 9 ->
  DREPq haI bsegs m L (dinitG_of G lv) zsG -> zr_dCA m (dl_S L) (dchunks L) (zdc_init lv).
Proof.
  intros m L G lv Hl DQ. change (dinitG_of G lv) with (dinitC_of G lv) in DQ. unfold zsG in DQ.
  apply (zr_dCA_intro m L (dinitC_of G lv) (zdc_init lv)).
  - rewrite (W5P.P.Zc_zrd.dzC_init_scalars lv Hl). exact DQ.
  - exact (DREL_initC G lv Hl).
  - exact (PATG2_dinitC G lv Hl).
  - rewrite (W5P.P.Zc_zrd.dzC_init_scalars lv Hl). exact W5P.P.Zc_zrd.zsC_init_okP.
Qed.

Lemma zr_dCA_dend2 : forall sa x, DREL sa x -> PATG2 sa ->
  (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else Z_OK) = ZApiC.dc_end ZApiInstC.zinstC x.
Proof. intros sa x DR PT. exact (W5P.P.Zc_zrd.zr_dC_dend2 sa x DR PT). Qed.

Lemma zr_dCA_dend_ne : forall m S ch x, zr_dCA m S ch x -> ZApiC.dc_end ZApiInstC.zinstC x <> Z_STREAM_ERROR.
Proof.
  intros m S ch x (L & sa & _ & _ & _ & DR & PT & _). rewrite <- (zr_dCA_dend2 sa x DR PT).
  destruct (ds_status sa =? BUSY_STATE); unfold Z_DATA_ERROR, Z_OK, Z_STREAM_ERROR; lia.
Qed.

Definition RCA : zrepsA := mkZrepsA zr_dCA Z_zriA.zr_iA zr_dCA_frame Z_zriA.zr_iA_frame zr_dCA_stream Z_zriA.zr_iA_stream.

Lemma RCA_d : Zlib_iface.zr_dA RCA = zr_dCA.
Proof. reflexivity. Qed.
Lemma RCA_i : Zlib_iface.zr_iA RCA = Z_zriA.zr_iA.
Proof. reflexivity. Qed.
