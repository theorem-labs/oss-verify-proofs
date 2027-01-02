(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live ZL2W/RtM0DRep.v md5
   c9aee6d2a048f0765c7804664a473229: the 1.4 deflate_state is 5968 bytes (1.3.1: 5952), the size the 1.4 deflateInit
   allocates (as              rt14v9eh's r2 copy of this file has it).  Edits marked [14]. *)
(* unit-d            (          s1: the output-total premise is false at every size): on               's W3 rebase (M0J/DRebaseStmt.dm0w, DRebaseDone.dm0w_call: one call with NO output-total premise) and unit-d's M0J/DRebaseFaces (                 ). *)
(** * ZL2W.RtM0DRep — M0 deflate (              ,           , r2; r3             [dsr_elim] gives D6's walk
      invariant in its every-geometry form [Dinv6G.dinvq6G], as M0J.DM0Pure r2's [dm0_inv] does): the deflate stream's private part [dsr] and its
      owned blocks [dsown], the two deflate slots of           's RtM2ZDefs, in unit-d's form (          s3).

    r2 (      ): [dsr ds m S] is: the five blocks are there ([fst ds = Some b]) at a W5R layout [L] with stream at
    [S] and under the allocation ceiling, W5R's [DREPq] holds at [L] for the memory's S5 state [sa] with its own
    stream scalars, and [sa] is related to M1's RT state [snd ds] by M0J.DM0Pure's [dm0] (deflateInit2's junk
    relation DJR6 at every wrapper, J2's r3 relation, RT's total_in invariant).  The 48 public bytes are unit-d's
    bridge's (the contract's zpub).  D6's walk invariant on [sa] (DD, PATG6, the 15 / 8 sizes, zstrm_okP, QZ) comes
    with it ([dsr_elim]).
    - [dsr_intro] / [dsr_elim]: in and out of the existential;
    - [dsr_init]: deflateInit2's W5R post (Zr_dinit_tailS.deflateInit_postGAS: DREPq at [dinitGS_of G lv st] with
      [zsG]) gives [dsr] against RT's reset at the same level and strategy, zlib 15 / 8;
    - the call and the end: unit-d's bridge runs D6's machine on [sa] and rebuilds [dsr] with [dsr_intro] from
      DM0Pure's [dm0_call]; deflateEnd reads [dm0_status].
    GEOMETRY: 15 / 8 (W5R's DREPq sizes); the booked geometry pin widens Z_drep's sizes and [dsown]'s. r1 is kept at
                 (pilot/ovl/m0d/ZL2W/RtM0DRep.v). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseStmt Core.M0J.DRebaseTz
  Core.M0J.DRebaseFaces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkit_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkit_tac.slia_W5R_P_Z_dkit. (* slia pin (
  applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Local Open Scope Z_scope.


Local Notation mem := (word -> option byte).

Section M0D.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

(** the five blocks of deflateInit2, in RtMSpec.dblk's order *)
Definition dblk5 : Type := (gptr * gptr * gptr * gptr * gptr)%type.

(** the blocks sit where layout [L] says *)
Definition dblk_at (b : dblk5) (L : ubsan_halts.W5R.P.Z_drep.dlay) : Prop :=
  let '(b0, b1, b2, b3, b4) := b in
  gaddr b0 = ubsan_halts.W5R.P.Z_drep.dl_As L /\ gaddr b1 = ubsan_halts.W5R.P.Z_drep.dl_Aw L /\ gaddr b2 =
    ubsan_halts.W5R.P.Z_drep.dl_Ap L /\ gaddr b3 = ubsan_halts.W5R.P.Z_drep.dl_Ah L
  /\ gaddr b4 = ubsan_halts.W5R.P.Z_drep.dl_Ab L.

(** the private part of a deflate stream at [S], between calls *)
Definition dsr (ds : option dblk5 * PngModel.Deflate.DSt) (m : mem) (S : Z) : Prop :=
  exists b L sa,
    fst ds = Some b /\ dblk_at b L /\ ubsan_halts.W5R.P.Z_drep.dl_S L = S
    /\ ubsan_halts.W5R.P.Z_drep.DREPq m L sa
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm sa))
    /\ W5R.P.Z_zrd.dlay_ceil L
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseStmt.dm0w sa (snd ds).

(** zlib's blocks of a deflate stream, in allocation order *)
Definition dsown (ds : option dblk5 * PngModel.Deflate.DSt) : list (gptr * Z) :=
  match fst ds with
  | Some (b0, b1, b2, b3, b4) => [(b0, 5968); (b1, 65536); (b2, 65536); (b3, 65536); (b4, 65536)]   (* [14] *)
  | None => []
  end.

Definition dsz5 : list Z := [5968; 65536; 65536; 65536; 65536].   (* [14] *)

Lemma dsz5_drep :
  dsz5 = [ubsan_halts.W5R.P.Z_drep.DS_SIZE; ubsan_halts.W5R.P.Z_drep.DS_WIN; 2 * ubsan_halts.W5R.P.Z_drep.DS_NPREV; 2 *
    ubsan_halts.W5R.P.Z_drep.DS_NHEAD; ubsan_halts.W5R.P.Z_drep.DS_PEND].
Proof. reflexivity. Qed.

Lemma dsown_sizes : forall b t, map snd (dsown (Some b, t)) = dsz5.
Proof. intros [[[[b0 b1] b2] b3] b4] t. reflexivity. Qed.

Lemma dsown_none : forall t, dsown (None, t) = [].
Proof. reflexivity. Qed.

Lemma dsr_some : forall ob t m S, dsr (ob, t) m S -> exists b, ob = Some b.
Proof. intros ob t m S (b & _ & _ & E & _). exists b. exact E. Qed.

Lemma dsr_intro : forall b L sa t m,
  dblk_at b L -> ubsan_halts.W5R.P.Z_drep.DREPq m L sa
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm sa)) ->
    W5R.P.Z_zrd.dlay_ceil L -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseStmt.dm0w sa t
    ->
  dsr (Some b, t) m (ubsan_halts.W5R.P.Z_drep.dl_S L).
Proof.
  intros b L sa t m Hb Hr Hc Hd. exists b, L, sa.
  split; [reflexivity|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hr|]. split; [exact Hc | exact Hd].
Qed.

Lemma dsr_elim : forall ob t m S, dsr (ob, t) m S ->
  exists b L sa, ob = Some b /\ dblk_at b L /\ ubsan_halts.W5R.P.Z_drep.dl_S L = S
    /\ ubsan_halts.W5R.P.Z_drep.DREPq m L sa
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm sa)) /\
      W5R.P.Z_zrd.dlay_ceil L
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseStmt.dm0w sa t /\ Dinv6G.dinvq6G sa.
Proof.
  intros ob t m S (b & L & sa & E & Hb & HS & Hr & Hc & Hd). exists b, L, sa.
  split; [exact E|]. split; [exact Hb|]. split; [exact HS|]. split; [exact Hr|]. split; [exact Hc|].
  split; [exact Hd | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseFaces.dm0w_inv sa t
    Hd)].
Qed.

(** ** deflateInit2 (zlib, 15 / 8): W5R's post to [dsr] *)

(** W5R's S5 init state is MEntryG's at wrap 1 (the empty init stream is MEntryGz's, by conversion) *)
Lemma dinitGS_eq : forall G lv st,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zr_dmodelS.dinitGS_of G lv st =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryG.dinitG G 1 15 8 lv st.
Proof. intros G lv st. reflexivity. Qed.

(** W5R's post names the stream scalars [zsG]: they are the state's own *)
Lemma zsG_eq : forall G lv st, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zg_dinit_modelG.zsG =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zr_dmodelS.dinitGS_of G lv st)).
Proof. intros G lv st. reflexivity. Qed.

Theorem dsr_init : forall (G : N -> Z -> Z) (lv st : Z) b S As Aw Ap Ah Ab (m : mem),
  0 <= lv <= 9 -> 0 <= st <= 4 ->
  dblk_at b (ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) ->
  ubsan_halts.W5R.P.Z_drep.DREPq m (ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zr_dmodelS.dinitGS_of G lv st)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zg_dinit_modelG.zsG ->
  W5R.P.Z_zrd.dlay_ceil (ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) ->
  dsr (Some b, PngModel.Deflate.deflate_reset (cf_geom_g 1 lv 15 8 st) 1) m S.
Proof.
  intros G lv st b S As Aw Ap Ah Ab m Hl Hs Hb Hr Hc.
  rewrite (zsG_eq G lv st) in Hr.
  apply (dsr_intro b (ubsan_halts.W5R.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zr_dmodelS.dinitGS_of G lv st)); [exact Hb |
    exact Hr | exact Hc|].
  rewrite (dinitGS_eq G lv st). apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseTz.dm0_dm0w_proved. apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0Pure.dm0_init; lia.
Qed.

End M0D.
