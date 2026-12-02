(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bComp31 — I3b's D = 2^w half under route (B): BaseD31 at the round-trip harness's fresh handle
      (pc-inflate,           ;        I3b,                 ). NEW.

    [baseD31_zga] / [baseD31_raw]: ZL2/UB.ZL2.I4bS2l31.BaseD31 W at [iW [] p iwb] (zlib / gzip / auto-detect, and raw
    windowBits; zero junk), given RT's one call at every room n with |x| <= n < 2^31 answering Z_STREAM_END with all of
    F and output x, together with link 1's RtDistW2 W at that room. That premise is link 1's r3 as filed at
                       s4 (               to confirm); W is 2 ^ j1_weff w there. Room by room: ZL2/UB.ZL2.I3bComp.futW_room
    / futW_roomR. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZRepro.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bComp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtEntry.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtEntry expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n expanded *)
(* kitfix4 alias stage: Module WW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD expanded *)

(** The base only grows with the bound (link 1 gives 2 ^ j1_weff w; a session at wbits WB reads 2 ^ WB). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma FutOK_mono : forall D D' fl w, D <= D' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.FutOK D fl w -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.FutOK D' fl w.
Proof.
  intros D D' fl w HD H v S. destruct (H v S) as (A & B). split.
  - intros M. specialize (A M). lia.
  - intros L u' Hu'. destruct (B L u' Hu') as (B1 & B2). split; [exact B1|]. intros M. specialize (B2 M). lia.
Qed.

Lemma BaseD31_mono : forall (ptr : Type) D D' (i : istate ptr) F x, D <= D' ->
  UB.ZL2.I4bS2l31.BaseD31 D i F x -> UB.ZL2.I4bS2l31.BaseD31 D' i F x.
Proof. intros ptr D D' i F x HD H Rz HRz. exact (FutOK_mono D D' _ _ HD (H Rz HRz)). Qed.

(** RT at every room below 2^31, with link 1's fact there (r3's conclusion, at one stream). *)
Definition RT_ROOMS (iwb : Z) (F x : list Z) (W : Z) : Prop :=
  forall n, zlength x <= n < 2 ^ 31 ->
    exists s' z', ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (RBa.Z_STREAM_END, zlength F, s', z', x)
      /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtEntry.RtDistW2 W (RI.inf_ctx (rt_argsW iwb F n)) (RI.inf_st0 (rt_argsW iwb F n)).

Theorem baseD31_zga : forall (ptr : Type) (p : ptr) WB iwb F x W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_zga iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> hdr_ok iwb F -> 0 <= W ->
  RT_ROOMS iwb F x W -> UB.ZL2.I4bS2l31.BaseD31 W (iW [] p iwb) F x.
Proof.
  intros ptr p WB iwb F x W HWB T HS Hdec Hz Hb HF Hgz HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (s' & z' & E & HD).
  exact (UB.ZL2.I3bComp.futW_room ptr p WB iwb F x Rz s' z' W HWB T HS Hdec Hz Hb ltac:(clear - rtbud_ge__ HF; lia) ltac:(clear - rtbud_ge__ HRz; lia) Hgz E HW0 HD).
Qed.

Theorem baseD31_raw : forall (ptr : Type) (p : ptr) WB iwb F x W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_raw iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> 0 <= W ->
  RT_ROOMS iwb F x W -> UB.ZL2.I4bS2l31.BaseD31 W (iW [] p iwb) F x.
Proof.
  intros ptr p WB iwb F x W HWB T HS Hdec Hr Hb HF HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (s' & z' & E & HD).
  exact (UB.ZL2.I3bComp.futW_roomR ptr p WB iwb F x Rz s' z' W HWB T HS Hdec Hr Hb ltac:(clear - rtbud_ge__ HF; lia) ltac:(clear - rtbud_ge__ HRz; lia) E HW0 HD).
Qed.

(** ** P6b (pc-inflate           ): the base at every room. RT at every room below 2^64 (the P6b ask of the RT
    side: r3 with no 2^31 / 2^32 cap) gives R2W/ZS2n's BaseD, the base the every-size tops (UB.ZL2.Z1fZ31.Z1A_stmtz64,
    UB.ZL2.Z1fW0d.Z1A_w0_64) take. The bridge under it (BridgeW's lockstep, I3Top / I3Raw / I3bComp) takes every
    size since P6b. *)
Definition RT_ROOMS64 (iwb : Z) (F x : list Z) (W : Z) : Prop :=
  forall n, zlength x <= n < 2 ^ 64 ->
    exists s' z', ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F n = Some (RBa.Z_STREAM_END, zlength F, s', z', x)
      /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtEntry.RtDistW2 W (RI.inf_ctx (rt_argsW iwb F n)) (RI.inf_st0 (rt_argsW iwb F n)).

Theorem baseD64_zga : forall (ptr : Type) (p : ptr) WB iwb F x W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_zga iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> hdr_ok iwb F -> 0 <= W ->
  RT_ROOMS64 iwb F x W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD W (iW [] p iwb) F x.
Proof.
  intros ptr p WB iwb F x W HWB T HS Hdec Hz Hb HF Hgz HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (s' & z' & E & HD).
  exact (UB.ZL2.I3bComp.futW_room ptr p WB iwb F x Rz s' z' W HWB T HS Hdec Hz Hb HF HRz Hgz E HW0 HD).
Qed.

Theorem baseD64_raw : forall (ptr : Type) (p : ptr) WB iwb F x W,
  0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
  iwb_raw iwb -> Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= W ->
  RT_ROOMS64 iwb F x W -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD W (iW [] p iwb) F x.
Proof.
  intros ptr p WB iwb F x W HWB T HS Hdec Hr Hb HF HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (s' & z' & E & HD).
  exact (UB.ZL2.I3bComp.futW_roomR ptr p WB iwb F x Rz s' z' W HWB T HS Hdec Hr Hb HF HRz E HW0 HD).
Qed.

End RtBudS.
