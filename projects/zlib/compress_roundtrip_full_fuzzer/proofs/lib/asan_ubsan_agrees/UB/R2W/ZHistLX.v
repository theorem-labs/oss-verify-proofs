(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistLX — layer 2: LENEXT runs into DIST, DISTEXT and MATCH (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistWG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistYG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistTG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** LENEXT's prefix: the length grows by less than [2 ^ extra]; nothing else DIST reads moves. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma lenext_block : forall iv (s : inflate_state) w w' x,
  (if negb (is_extra s =? 0) then
     NEEDBITS (is_extra s) ;;
     do v <- BITS (is_extra s) ;
     us (fun s => iset_length s (wrap32 (is_length s + v))) ;;
     DROPBITS (is_extra s) ;;
     add_back iv (is_extra s)
   else aret tt) w = ARun x w' ->
  0 <= is_extra s -> 0 <= is_length (w_s w) -> is_length (w_s w) + 2 ^ is_extra s - 1 < 2 ^ 32 ->
  is_length (w_s w) <= is_length (w_s w') <= is_length (w_s w) + 2 ^ is_extra s - 1
  /\ is_mode (w_s w') = is_mode (w_s w) /\ is_codes (w_s w') = is_codes (w_s w)
  /\ is_distcode (w_s w') = is_distcode (w_s w) /\ is_distbits (w_s w') = is_distbits (w_s w)
  /\ is_wsize (w_s w') = is_wsize (w_s w) /\ is_whave (w_s w') = is_whave (w_s w) /\ is_wnext (w_s w') = is_wnext (w_s w)
  /\ is_sane (w_s w') = is_sane (w_s w) /\ w_c w' = w_c w
  /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w) /\ ir_out (w_r w') = ir_out (w_r w).
Proof.
  intros iv s w w' x E He Ho Hb.
  destruct (Z.eqb_spec (is_extra s) 0) as [E0|E0]; cbn [negb] in E.
  - unfold aret in E. injection E as _ <-. rewrite E0. cbn [Z.pow Z.pow_pos]. repeat split; lia.
  - cbv [abind] in E. unfold NEEDBITS in E.
    destruct (NEEDBITS_k 8 (is_extra s) w) as [x1 w1 | w1 | rc w1] eqn:En; try discriminate E.
    destruct (needbits_frame 8 (is_extra s) w x1 w1 En) as (F1 & F2 & F3 & F4 & F5).
    cbv [BITS gr us DROPBITS ur add_back aux aret abind] in E.
    pose proof (BITSv_bound (ir_hold (w_r w1)) (is_extra s) He) as BV.
    destruct (iv_aux iv); injection E as _ <-; cbn [w_s w_c w_r wset_s wset_r];
      rewrite F1; cbn [is_length is_mode is_codes is_distcode is_distbits is_wsize is_whave is_wnext is_sane
                       iset_length iset_back ir_put ir_left ir_out irset_bits irset_hold];
      rewrite ?F2, ?F3, ?F4, ?F5;
      (rewrite ?(wrap32_id (is_length (w_s w) + BITSv (ir_hold (w_r w1)) (is_extra s))) by lia);
      repeat split; try lia; reflexivity.
Qed.

Definition QLENEXTG (D a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = LENEXT
  /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true)
  /\ 3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + 2 ^ is_extra s - 1 <= 258
  /\ (D <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 0 <= ir_left r
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + ir_left r <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

(** After the block: QDISTG once the mode is DIST. *)
Definition QPRE_DIST (D a b : Z) (y u : iw) : Prop :=
  QDISTG D a b (wset_s y (iset_mode (w_s y) DIST)) (wset_s u (iset_mode (w_s u) DIST)).

Theorem LockR_LENEXT_g : forall D fl, LockRD D (QLENEXTG D) fl (arm_LENEXT ivar_slow).
Proof.
  intros D fl. unfold arm_LENEXT. apply LockRD_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockRD_bind D _ (fun _ => QPRE_DIST D)).
  - lockh.
  - intros a b y u x y' u' (Q & Hus) R Ey Eu R'.
    destruct Q as (Hm & (ext & T) & H3 & He & H258 & Hw & Hsn & Hl & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
    assert (Exs : is_extra s = is_extra (w_s y)) by (rewrite <- Hus, (rh_s _ _ _ _ R); reflexivity).
    assert (Els : is_length (w_s u) = is_length (w_s y)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
    assert (P2 : 0 < 2 ^ is_extra s) by (apply Z.pow_pos_nonneg; lia).
    destruct (lenext_block ivar_slow s y y' x Ey ltac:(lia) ltac:(lia) ltac:(rewrite Exs; lia))
      as (O1 & M1 & Cd1 & Dc1 & Db1 & Z1 & H1 & N1 & S1 & C1 & Pt1 & Lf1 & Ot1).
    destruct (lenext_block ivar_slow s u u' x Eu ltac:(lia) ltac:(lia) ltac:(rewrite Els, Exs; lia))
      as (O2 & M2 & Cd2 & Dc2 & Db2 & Z2 & H2 & N2 & S2 & C2 & Pt2 & Lf2 & Ot2).
    rewrite Exs in O1. unfold QPRE_DIST, QDISTG. cbn [w_s w_c w_r wset_s].
    change (is_mode (iset_mode (w_s y') DIST)) with DIST.
    change (is_codes (iset_mode (w_s y') DIST)) with (is_codes (w_s y')).
    change (is_distcode (iset_mode (w_s y') DIST)) with (is_distcode (w_s y')).
    change (is_distbits (iset_mode (w_s y') DIST)) with (is_distbits (w_s y')).
    change (is_wsize (iset_mode (w_s y') DIST)) with (is_wsize (w_s y')).
    change (is_whave (iset_mode (w_s y') DIST)) with (is_whave (w_s y')).
    change (is_wnext (iset_mode (w_s y') DIST)) with (is_wnext (w_s y')).
    change (is_sane (iset_mode (w_s y') DIST)) with (is_sane (w_s y')).
    change (is_length (iset_mode (w_s y') DIST)) with (is_length (w_s y')).
    change (is_whave (iset_mode (w_s u') DIST)) with (is_whave (w_s u')).
    change (is_wnext (iset_mode (w_s u') DIST)) with (is_wnext (w_s u')).
    rewrite Cd1, Dc1, Db1, Z1, H1, N1, S1, C1, Pt1, Lf1, Ot1, H2, N2, Ot2, Pt2.
    split; [reflexivity|]. split; [exists ext; exact T|]. repeat split; try lia; try tauto.
  - intros _. apply (LockRD_bind D _ (fun _ => QPRE_DIST D)).
    + unfold aux. cbn [iv_aux ivar_slow]. apply LockH_us. usok_tac.
    + intros a b y u x y' u' Q R Ey Eu R'. unfold aux, us in Ey, Eu. cbn [iv_aux ivar_slow] in Ey, Eu.
      injection Ey as _ <-. injection Eu as _ <-. exact Q.
    + intros _. apply (LockRD_bind D _ (fun _ => QDISTG D)).
      * apply LockH_set_mode.
      * intros a b y u x y' u' Q R Ey Eu R'. unfold set_mode, us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
        exact Q.
      * intros _. apply LockR_DIST_g.
Qed.

End RtBudS.
