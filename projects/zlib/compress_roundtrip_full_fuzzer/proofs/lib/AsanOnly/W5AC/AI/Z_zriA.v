(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (1) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.v,
  source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.ZApiInst. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.   (* [N6a] ZG *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition zr_iA {ALLOC : allocator} (m : mem) (S : Z) (ch : list (Z * Z)) (x : istream) : Prop :=
  exists (L : ilay) (sa : inflate_state),
    ch = ichunks L sa /\ il_S L = S /\ IREPq haII asegs m L sa (iz_z x) /\ IREL sa x /\ ATY sa /\ PATIq sa.

Lemma zr_iA_intro {ALLOC : allocator} : forall m L sa x, IREPq haII asegs m L sa (iz_z x) -> IREL sa x -> ATY sa ->
  PATIq sa ->
  zr_iA m (il_S L) (ichunks L sa) x.
Proof.
  intros m L sa x H1 H2 H3 H4. exists L, sa. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1|]. split; [exact H2|].
  split; [exact H3| exact H4].
Qed.

Lemma zr_iA_frame {ALLOC : allocator} : forall m m' S ch x, zr_iA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_iA m' S ch x.
Proof.
  intros m m' S ch x (L & sa & -> & <- & IQ & IR & TY & PT) AG. exists L, sa.
  split; [reflexivity|]. split; [reflexivity|]. split; [| split; [exact IR| split; [exact TY| exact PT]]].
  pose proof (ist_lay _ _ _ _ _ (proj2 IQ)) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  apply (IREPq_agree haII asegs m m' L sa (iz_z x) IQ).
  - apply (iag_blocks_of_pw haII _ m m' L sa LAY AG). intros a Ha. right. exact (in_ichunks L sa a Ha).
  - apply (agree_iv_of_pw _ m m' _ _ AG); [lia| lia|]. intros a Ha. left. unfold ZS_PUB, ZS_SIZEOF. lia.
Qed.

Lemma zr_iA_stream {ALLOC : allocator} : forall m S ch x, zr_iA m S ch x -> exists j : list byte, rw_cells asegs m (S +
  ZS_PUB) [CB 64 j].
Proof.
  intros m S ch x (L & sa & _ & <- & ((dt & p3 & resv & ZQ) & _) & _).
  destruct (rw_cells_forget asegs m _ _ ZQ) as (j & H). exists j. unfold ZS_PUB. exact H.
Qed.

Local Transparent the_zapi.
Lemma ichunks_eq_inv : forall L sa (w : option Z) As, ichunks L sa = i_chunks w As ->
  As = il_As L /\ match w with Some Aw => is_window_blk sa <> None /\ Aw = il_Aw L | None => is_window_blk sa = None end.
Proof.
  intros L sa w As E. unfold ichunks, i_chunks in E. cbv [z_wsize z_isize the_zapi zinst] in E.
  destruct (is_window_blk sa) eqn:EW; destruct w as [Aw|]; cbn [app] in E.
  - injection E as E1 EWZ E2. split; [symmetry; exact E2| split; [congruence| symmetry; exact E1]].   (* [N4a] the window size eq EWZ *)
  - discriminate E.
  - discriminate E.
  - injection E as E2. split; [symmetry; exact E2| reflexivity].
Qed.
