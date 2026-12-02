(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistW — layer 2: DISTEXT runs into MATCH (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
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

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma LockR_gs_dep : forall Q fl (k : inflate_state -> AM unit), (forall s T, k (patch s T) = k s) ->
  (forall s, LockR (fun a b y u => Q a b y u /\ w_s u = s) fl (k s)) -> LockR Q fl (abind (gs (fun s => s)) k).
Proof.
  intros Q fl k Hk Hks a b y u R Qy. unfold abind, gs. cbv beta iota.
  rewrite (rh_s _ _ _ _ R), Hk. exact (Hks (w_s u) a b y u R (conj Qy eq_refl)).
Qed.

(** DISTEXT's condition: the facts MATCH will need, with the offset not yet extended. *)
Definition QDX (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = DISTEXT /\ 1 <= is_offset s /\ 0 <= is_extra s <= 15 /\ is_offset s + 2 ^ is_extra s - 1 <= 32768
  /\ (32768 <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 1 <= is_length s <= ir_left r /\ is_length s < 2 ^ 32
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + is_length s <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

(** [MOk] without the mode clause. *)
Definition QM (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  1 <= is_offset s < 2 ^ 32
  /\ (is_offset s <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 1 <= is_length s <= ir_left r /\ is_length s < 2 ^ 32
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + is_length s <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

Lemma LockR_to_MATCH : forall fl, LockR QM fl (set_mode MATCH ;; arm_MATCH ivar_slow).
Proof.
  intros fl. apply (LockR_bind _ (fun _ a b y u => MOk a b y u)).
  - apply LockH_set_mode.
  - intros a b y u x y' u' Q R Ey Eu R'. unfold set_mode, us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15).
    assert (E1 : forall s m, is_offset (iset_mode s m) = is_offset s) by reflexivity.
    assert (E2 : forall s m, is_wsize (iset_mode s m) = is_wsize s) by reflexivity.
    assert (E3 : forall s m, is_whave (iset_mode s m) = is_whave s) by reflexivity.
    assert (E4 : forall s m, is_wnext (iset_mode s m) = is_wnext s) by reflexivity.
    assert (E5 : forall s m, is_sane (iset_mode s m) = is_sane s) by reflexivity.
    assert (E6 : forall s m, is_length (iset_mode s m) = is_length s) by reflexivity.
    unfold MOk. cbn [w_s w_c w_r wset_s]. rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6.
    split; [reflexivity|]. repeat split; first [lia | tauto | assumption].
  - intros _. apply LockR_MATCH.
Qed.

Theorem LockR_DISTEXT : forall fl, LockR QDX fl (arm_DISTEXT ivar_slow).
Proof.
  intros fl. unfold arm_DISTEXT. apply LockR_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockR_bind _ (fun _ a b y u => QM a b y u)).
  - lockh.
  - intros a b y u x y' u' (Q & Hus) R Ey Eu R'.
    destruct Q as (Hm & Ho & He & Hoe & Hw & Hsn & HL & HL2 & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
    assert (Exs : is_extra s = is_extra (w_s y)) by (rewrite <- Hus, (rh_s _ _ _ _ R); reflexivity).
    assert (Eos : is_offset (w_s u) = is_offset (w_s y)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
    assert (P2 : 0 < 2 ^ is_extra s) by (apply Z.pow_pos_nonneg; lia).
    destruct (distext_block ivar_slow s y y' x Ey ltac:(lia) ltac:(lia) ltac:(rewrite Exs; lia))
      as (O1 & M1 & L1 & Z1 & H1 & N1 & S1 & C1 & Pt1 & Lf1 & Ot1).
    destruct (distext_block ivar_slow s u u' x Eu ltac:(lia) ltac:(lia) ltac:(rewrite Eos, Exs; lia))
      as (O2 & M2 & L2 & Z2 & H2 & N2 & S2 & C2 & Pt2 & Lf2 & Ot2).
    rewrite Exs in O1. unfold QM. rewrite L1, Z1, H1, N1, S1, C1, Pt1, Lf1, Ot1, H2, N2, Ot2, Pt2.
    repeat split; try lia; try tauto.
    all: destruct Hw as [Hw | Hw]; [left; lia | right; exact Hw].
  - intros _. apply LockR_to_MATCH.
Qed.

End RtBudS.
