(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistX — layer 2: DIST runs into DISTEXT and MATCH (pc-inflate,           ; Z1's S2)

    WIP r0: the decode facts first ([dist_leaf]); [LockR_DIST] follows the step plan in STATE. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** The distance decode's result is a leaf of a well-formed distance table. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma dist_root_entry : forall s ext w here w',
  tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true ->
  (forall i, code_at (w_s w) (is_distcode s) i = cat (is_codes s) (is_distcode s) i) ->
  DECODE1 (is_distcode s) (is_distbits s) w = ARun here w' ->
  BFr w w' /\ exists i, 0 <= i < 2 ^ is_distbits s /\ here = cat (is_codes s) (is_distcode s) i.
Proof.
  intros s ext w here w' T Hc E. unfold DECODE1 in E.
  destruct (decode_k_entry 8 (is_distcode s) (fun h => BITSv h (is_distbits s)) code_bits w here w' E)
    as ((h & Eh) & F).
  destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  split; [exact F|]. exists (BITSv h (is_distbits s)). split; [apply BITSv_root; lia|]. rewrite Eh. apply Hc.
Qed.

(** Through a link: the second decode reads the link's sub-table. *)
Lemma dist_sub_entry : forall s w last here w',
  (forall i, code_at (w_s w) (is_distcode s) i = cat (is_codes s) (is_distcode s) i) ->
  0 <= code_bits last -> 0 <= code_op last ->
  DECODE2 (is_distcode s) last w = ARun here w' ->
  BFr w w' /\ exists j, 0 <= j < 2 ^ code_op last /\ here = cat (is_codes s) (is_distcode s) (code_val last + j).
Proof.
  intros s w last here w' Hc Hb Ho E. unfold DECODE2 in E.
  destruct (decode_k_entry 8 (is_distcode s)
              (fun hold => code_val last + Z.shiftr (BITSv hold (code_bits last + code_op last)) (code_bits last))
              (fun here => wrap32 (code_bits last + code_bits here)) w here w' E) as ((h & Eh) & F).
  split; [exact F|]. exists (Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last)).
  split; [apply shiftr_BITSv_sub; lia|]. rewrite Eh. apply Hc.
Qed.

(** DIST's condition: a well-formed distance table, and the MATCH facts that do not involve the offset. *)
Definition QDIST (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = DIST
  /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true)
  /\ (32768 <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 1 <= is_length s <= ir_left r /\ is_length s < 2 ^ 32
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + is_length s <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

(** [QDIST] survives a change of the [back] field (it reads no [back]). *)
Lemma QDIST_back : forall a b y u v v', QDIST a b y u ->
  QDIST a b (wset_s y (iset_back (w_s y) v)) (wset_s u (iset_back (w_s u) v')).
Proof. intros a b y u v v' Q. exact Q. Qed.

(** [QDIST] survives bit-buffer steps on both sides. *)
Lemma QDIST_frame : forall a b y u y' u', QDIST a b y u -> BFr y y' -> BFr u u' -> QDIST a b y' u'.
Proof.
  intros a b y u y' u' Q (Y1 & Y2 & Y3 & Y4 & Y5) (U1 & U2 & U3 & U4 & U5).
  unfold QDIST in *. rewrite Y1, Y2, Y3, Y4, Y5, U1, U3, U5. exact Q.
Qed.

(** The table of [s], seen from either run. *)
Lemma tab_of : forall a b y u s, RelH a b y u -> w_s u = s -> QDIST a b y u ->
  exists ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true.
Proof.
  intros a b y u s R Hus Q. destruct Q as (_ & (ext & T) & _). exists ext.
  rewrite (rh_s _ _ _ _ R) in T. rewrite <- Hus. exact T.
Qed.

Lemma codes_y : forall a b y u s, RelH a b y u -> w_s u = s ->
  forall i, code_at (w_s y) (is_distcode s) i = cat (is_codes s) (is_distcode s) i.
Proof. intros a b y u s R Hus i. rewrite code_at_cat, (rh_s _ _ _ _ R), <- Hus. reflexivity. Qed.

Lemma codes_u : forall u s, w_s u = s -> forall i, code_at (w_s u) (is_distcode s) i = cat (is_codes s) (is_distcode s) i.
Proof. intros u s Hus i. rewrite code_at_cat, Hus. reflexivity. Qed.

End RtBudS.
