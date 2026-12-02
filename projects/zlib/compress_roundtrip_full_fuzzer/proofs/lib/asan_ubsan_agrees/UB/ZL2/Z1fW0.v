(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; at 1.4 both iv_16 branches of
   HEAD check the window size before the wbits store, so the iv_16 = false case takes the iv_16 proof.  Edit marked
   [14]. *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fW0 — trips from a state that starts with wbits 0, at every format (pc-inflate,           ;        I4c).
      NEW.

    windowBits 0 (zlib), 16 (gzip) and 32 (auto-detect) leave wbits 0 until HEAD reads the header: the gzip branch
    sets wbits 15, the zlib branch sets the header's window [CINFO + 8]. R2W/ZW0 pairs a gzip-only state at wbits 0
    with the same state at wbits 15. Here the pair is with the same state at wbits [k = kof wrap h], where [h] is the
    stream's first two bytes ([kof]: 15 for the gzip magic when gzip is allowed, else CINFO + 8). Until HEAD has
    both bytes, the state's hold / bits and the call's input hold the header's bytes in order ([HDRr]); once HEAD
    reads them, the two states become equal (wbits 15, or wbits [len = k]), or both go BAD. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZW0.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** The window the header sets, from its two bytes [h] (low byte first). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition kof (wrap h : Z) : Z :=
  if negb (Z.land wrap 2 =? 0) && (h =? 35615) then 15 else Z.shiftr (Z.land h 255) 4 + 8.

(** The header's bytes, in the registers and the input: none read yet, or the first one in hold. *)
Definition HDRr (h : Z) (r : iregs) (c : icall) : Prop :=
  (ir_bits r = 0 /\ ir_hold r = 0
   /\ (0 < ir_have r -> arr_get (ic_input c) (ir_next r) = Z.land h 255)
   /\ (1 < ir_have r -> arr_get (ic_input c) (ir_next r + 1) = Z.shiftr h 8))
  \/ (ir_bits r = 8 /\ ir_hold r = Z.land h 255
      /\ (0 < ir_have r -> arr_get (ic_input c) (ir_next r) = Z.shiftr h 8)).

Lemma land255_rng : forall h, 0 <= Z.land h 255 < 256.
Proof.
  intros h. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound h (2 ^ 8) ltac:(lia)) as M. change (2 ^ 8) with 256 in M. exact M.
Qed.

Lemma shr8_rng : forall h, 0 <= h < 65536 -> 0 <= Z.shiftr h 8 < 256.
Proof.
  intros h Hh. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma h_split : forall h, 0 <= h < 65536 -> Z.land h 255 + Z.shiftr h 8 * 256 = h.
Proof.
  intros h Hh. change 255 with (Z.ones 8). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  pose proof (Z.div_mod h 256 ltac:(lia)). lia.
Qed.

(** One byte pulled at bits 0 (hold 0) or bits 8 (hold below 256). *)
Lemma pull_hb : forall w b, ir_have (w_r w) <> 0 -> 0 <= ir_have (w_r w) < rt_bud ->
  arr_get (ic_input (w_c w)) (ir_next (w_r w)) = b -> 0 <= b < 256 ->
  (ir_bits (w_r w) = 0 /\ ir_hold (w_r w) = 0) \/ (ir_bits (w_r w) = 8 /\ 0 <= ir_hold (w_r w) < 256) ->
  PULLBYTE w = ARun tt (wset_r w (mkIR (ir_next (w_r w) + 1) (ir_have (w_r w) - 1) (ir_put (w_r w)) (ir_left (w_r w))
                                   (ir_hold (w_r w) + b * 2 ^ ir_bits (w_r w)) (ir_bits (w_r w) + 8)
                                   (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w)))).
Proof.
  intros w b Hv Hvr Eb Hb HB. unfold PULLBYTE. cbv zeta.
  destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [X | _]; [contradiction|]. rewrite Eb.
  assert (Bnn : 0 <= ir_bits (w_r w) <= 8) by (destruct HB as [(B & _) | (B & _)]; rewrite B; lia).
  unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hl : 0 <= ir_hold (w_r w) + b * 2 ^ ir_bits (w_r w) < 2 ^ 64).
  { destruct HB as [(B & H0) | (B & H8)]; rewrite B; [rewrite H0; cbn | change (2 ^ 8) with 256]; lia. }
  assert (Hm : 0 <= b * 2 ^ ir_bits (w_r w) < 2 ^ 64).
  { destruct HB as [(B & _) | (B & _)]; rewrite B; [cbn | change (2 ^ 8) with 256]; lia. }
  rewrite (wrap64_id (b * 2 ^ ir_bits (w_r w))) by exact Hm.
  rewrite (wrap64_id (ir_hold (w_r w) + b * 2 ^ ir_bits (w_r w))) by exact Hl.
  rewrite ?(wrap32_id (ir_have (w_r w) - 1)) by lia.
  rewrite ?(wrap32_id (ir_bits (w_r w) + 8)) by lia.
  reflexivity.
Qed.

Lemma nb_S : forall k n w, NEEDBITS_k (S k) n w =
  if ir_bits (w_r w) <? n then
    match PULLBYTE w with ARun _ w1 => NEEDBITS_k k n w1 | ALeave w1 => ALeave w1 | ARet rc w1 => ARet rc w1 end
  else ARun tt w.
Proof. intros k n w. cbn [NEEDBITS_k]. cbv [abind gr aret]. destruct (_ <? _); reflexivity. Qed.

Lemma pb_leave : forall w, ir_have (w_r w) = 0 -> PULLBYTE w = ALeave w.
Proof. intros w H. unfold PULLBYTE. rewrite H. reflexivity. Qed.

(** NEEDBITS 16 at HEAD from the header's registers: it reads both bytes (hold = h), or leaves with the header's
    registers again. *)
Lemma nb16_hdr : forall h w, 0 <= h < 65536 -> HDRr h (w_r w) (w_c w) -> 0 <= ir_have (w_r w) < rt_bud ->
  (exists w1, NEEDBITS 16 w = ARun tt w1 /\ w_s w1 = w_s w /\ w_c w1 = w_c w /\ ir_hold (w_r w1) = h
     /\ ir_out (w_r w1) = ir_out (w_r w) /\ ir_left (w_r w1) = ir_left (w_r w))
  \/ (exists w1, NEEDBITS 16 w = ALeave w1 /\ w_s w1 = w_s w /\ w_c w1 = w_c w /\ HDRr h (w_r w1) (w_c w1)
     /\ 0 <= ir_have (w_r w1) < rt_bud /\ ir_out (w_r w1) = ir_out (w_r w) /\ ir_left (w_r w1) = ir_left (w_r w)
     /\ ir_bits (w_r w1) - 8 * ir_next (w_r w1) = ir_bits (w_r w) - 8 * ir_next (w_r w)
     /\ ir_next (w_r w) <= ir_next (w_r w1)
     /\ ir_next (w_r w1) + ir_have (w_r w1) = ir_next (w_r w) + ir_have (w_r w)).
Proof.
  intros h w Hh HD Hvr. unfold NEEDBITS. pose proof (land255_rng h) as L. pose proof (shr8_rng h Hh) as S8.
  pose proof (h_split h Hh) as HS.
  destruct HD as [(B0 & H0 & I0 & I1) | (B8 & H8 & I0)].
  - rewrite nb_S, B0. change (0 <? 16) with true. cbv iota.
    destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [V0 | V0].
    + rewrite (pb_leave w V0). right. exists w. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [left; split; [exact B0|]; split; [exact H0|]; split; [exact I0 | exact I1]|].
      split; [exact Hvr|]. split; [reflexivity|]. split; [reflexivity|]. split; lia.
    + rewrite (pull_hb w (Z.land h 255) V0 Hvr (I0 ltac:(lia)) L (or_introl (conj B0 H0))).
      cbv iota. rewrite nb_S. cbn [w_r wset_r ir_bits]. rewrite B0. change (0 + 8 <? 16) with true. cbv iota.
      set (w1 := wset_r w _).
      destruct (Z.eqb_spec (ir_have (w_r w1)) 0) as [V1 | V1].
      * rewrite (pb_leave w1 V1). right. exists w1. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split.
        { right. unfold w1. cbn [w_r wset_r ir_bits ir_hold ir_have]. rewrite ?B0, ?H0. split; [reflexivity|].
          split; [cbn; lia|]. intros X. unfold w1 in V1. cbn [w_r wset_r ir_have] in V1. lia. }
        split; [unfold w1; cbn [w_r wset_r ir_have]; lia|]. split; [reflexivity|]. split; [reflexivity|].
        unfold w1; cbn [w_r wset_r ir_bits ir_next ir_have]. rewrite ?B0. split; [lia|]. split; lia.
      * assert (V1' : 1 < ir_have (w_r w)) by (unfold w1 in V1; cbn [w_r wset_r ir_have] in V1; lia).
        rewrite (pull_hb w1 (Z.shiftr h 8) V1 ltac:(unfold w1; cbn [w_r wset_r ir_have]; lia)
                   ltac:(unfold w1; cbn [w_c w_r wset_r ir_next]; exact (I1 V1')) S8
                   ltac:(right; unfold w1; cbn [w_r wset_r ir_bits ir_hold]; rewrite ?B0, ?H0; cbn; lia)).
        cbv iota. cbn [NEEDBITS_k]. cbv [abind gr aret].
        unfold w1. cbn [w_r wset_r ir_bits]. rewrite ?B0. change (0 + 8 + 8 <? 16) with false. cbv iota.
        left. eexists. split; [reflexivity|]. cbn [w_s w_c w_r wset_r ir_hold ir_out ir_left ir_bits].
        split; [reflexivity|]. split; [reflexivity|]. split; [| split; reflexivity].
        rewrite ?B0, ?H0. repeat match goal with |- context [2 ^ ?e] => let v := eval vm_compute in (2 ^ e) in change (2 ^ e) with v end. lia.
  - rewrite nb_S, B8. change (8 <? 16) with true. cbv iota.
    destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [V0 | V0].
    + rewrite (pb_leave w V0). right. exists w. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [right; split; [exact B8|]; split; [exact H8 | exact I0]|].
      split; [exact Hvr|]. split; [reflexivity|]. split; [reflexivity|]. split; lia.
    + assert (H8r : 0 <= ir_hold (w_r w) < 256) by (rewrite H8; exact L).
      rewrite (pull_hb w (Z.shiftr h 8) V0 Hvr (I0 ltac:(lia)) S8 (or_intror (conj B8 H8r))).
      cbv iota. rewrite nb_S. cbn [w_r wset_r ir_bits]. rewrite B8. change (8 + 8 <? 16) with false. cbv iota.
      left. eexists. split; [reflexivity|]. cbn [w_s w_c w_r wset_r ir_hold ir_out ir_left].
      split; [reflexivity|]. split; [reflexivity|]. split; [| split; reflexivity].
      rewrite ?B8, ?H8. change (2 ^ 8) with 256. lia.
Qed.

(** ** The window the twin starts with *)

(** The header's window, or 15 when the header's is above 15 (both sides go BAD then). *)
Definition kcof (wrap h : Z) : Z := Z.min 15 (kof wrap h).

Lemma kof_ge8 : forall wrap h, 8 <= kof wrap h.
Proof.
  intros wrap h. unfold kof. destruct (_ && _); [lia|].
  assert (0 <= Z.shiftr (Z.land h 255) 4) by (apply Z.shiftr_nonneg; pose proof (land255_rng h); lia). lia.
Qed.

Lemma kcof_rng : forall wrap h, 8 <= kcof wrap h <= 15.
Proof. intros wrap h. unfold kcof. pose proof (kof_ge8 wrap h). lia. Qed.

(** CINFO, read the way HEAD reads it (after DROPBITS 4), is the high nibble of the first byte. *)
Lemma cinfo : forall h, 0 <= h -> Z.land (Z.shiftr h 4) 15 = Z.shiftr (Z.land h 255) 4.
Proof.
  intros h Hh. apply Z.bits_inj'. intros n Hn.
  change 15 with (Z.ones 4). change 255 with (Z.ones 8).
  rewrite Z.land_spec, !Z.shiftr_spec, Z.land_spec by lia.
  rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 4), (Z.ltb_spec (n + 4) 8); try lia; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.

Lemma shr4_rng : forall h, 0 <= h < 65536 -> 0 <= Z.shiftr h 4 < 2 ^ 32.
Proof.
  intros h Hh. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. change (2 ^ 32) with 4294967296.
  assert (0 <= h / 16 <= h) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]). lia.
Qed.

(** HEAD's zlib branch: the window it reads is [kof]. *)
Lemma len_kof : forall wrap h, 0 <= h < 65536 -> (negb (Z.land wrap 2 =? 0) && (h =? 35615)) = false ->
  BITSv (Z.shiftr h 4) 4 + 8 = kof wrap h.
Proof.
  intros wrap h Hh E. unfold kof. rewrite E. unfold BITSv.
  rewrite ?(wrap32_id (Z.shiftr h 4)) by exact (shr4_rng h Hh). change (zmask 4) with 15.
  rewrite cinfo by lia. reflexivity.
Qed.

(** ** The pair: a state at wbits 0 and the same state at wbits [kc] *)

(** At HEAD the left state holds the header's registers ([HDRr]); [B] is the bits the call started with and [N] the
    call's input length, so that the bytes this call took are [ir_next]. At BAD and MEM the two states differ only in
    wbits, whatever the left one's. *)
Definition W0h (h kc B N : Z) (w w' : iw) : Prop :=
  w' = setwb w kc /\ is_wsize (w_s w) = 0 /\ ir_out (w_r w) = ir_left (w_r w)
  /\ ((is_mode (w_s w) = HEAD /\ is_wbits (w_s w) = 0 /\ is_wrap (w_s w) <> 0 /\ kc = kcof (is_wrap (w_s w)) h
       /\ 0 <= h < 65536 /\ HDRr h (w_r w) (w_c w) /\ 0 <= ir_have (w_r w) < rt_bud
       /\ ir_bits (w_r w) = B + 8 * ir_next (w_r w) /\ 0 <= ir_next (w_r w) /\ ir_next (w_r w) + ir_have (w_r w) = N
       /\ ((B = 0 /\ is_bits (w_s w) = 0 /\ is_hold (w_s w) = 0)
           \/ (B = 8 /\ is_bits (w_s w) = 8 /\ is_hold (w_s w) = Z.land h 255))
       /\ ic_next_in (w_c w) = 0)
      \/ is_mode (w_s w) = BAD \/ is_mode (w_s w) = MEM).

Definition WRh (h kc B N : Z) (w w' : iw) : Prop := w' = w \/ W0h h kc B N w w'.

Definition RRh (h kc B N : Z) (r r' : ares unit) : Prop :=
  match r, r' with
  | ARun _ w, ARun _ w' => WRh h kc B N w w'
  | ALeave w, ALeave w' => WRh h kc B N w w'
  | ARet rc w, ARet rc' w' => rc = rc' /\ WRh h kc B N w w'
  | _, _ => False
  end.

Lemma RRh_refl : forall h kc B N r, RRh h kc B N r r.
Proof. intros h kc B N [a w | w | rc w]; cbn; [left | left | split; [| left]]; reflexivity. Qed.

(** go_bad from a pair: the pair at BAD. *)
Lemma go_bad_pair : forall h kc B N msg s c r, is_wsize s = 0 -> ir_out r = ir_left r ->
  RRh h kc B N (go_bad msg (mkW s c r)) (go_bad msg (mkW (iset_wbits s kc) c r)).
Proof.
  intros h kc B N msg s c r Hws Hol. unfold go_bad, set_msg, set_mode. rewrite !abind_run.
  cbn [uc us w_s w_c w_r wset_s wset_c RRh]. right. unfold W0h, setwb. cbn [w_s w_c w_r wset_s wset_c].
  split; [reflexivity|]. split; [exact Hws|]. split; [exact Hol|]. right; left; reflexivity.
Qed.

(** HEAD, at wbits 0 against [kc]: once both header bytes are in, the two states are equal (wbits 15 from the gzip
    magic, or the header's window), or both go BAD; a leave keeps the pair. *)
Lemma head_w0h : forall iv h kc B N s c r, W0h h kc B N (mkW s c r) (mkW (iset_wbits s kc) c r) ->
  is_mode s = HEAD -> RRh h kc B N (arm_HEAD iv (mkW s c r)) (arm_HEAD iv (mkW (iset_wbits s kc) c r)).
Proof.
  intros iv h kc B N s c r (_ & Hws & Hol & HC) Hm. cbn [w_s w_c w_r] in Hws, Hol, HC.
  destruct HC as [(_ & Hwb & Hw0 & Hkc & Hh & HD & Hvr & HB & Hn0 & HN & HSB & HNI) | [Hm' | Hm']];
    [| rewrite Hm in Hm'; discriminate | rewrite Hm in Hm'; discriminate].
  assert (Kr : 8 <= kc <= 15) by (rewrite Hkc; apply kcof_rng).
  destruct (WsT_NEEDBITS_k 8 16 (mkW s c r) (iset_wbits s kc)) as (N1 & _ & _ & _).
  unfold arm_HEAD. rewrite !abind_run. cbn [gs w_s].
  change (is_wrap (iset_wbits s kc)) with (is_wrap s).
  destruct (is_wrap s =? 0) eqn:Ew0; [exfalso; apply Hw0; apply Z.eqb_eq; exact Ew0|].
  rewrite !abind_run. unfold NEEDBITS.
  change (mkW (iset_wbits s kc) c r) with (wset_s (mkW s c r) (iset_wbits s kc)). rewrite N1.
  destruct (nb16_hdr h (mkW s c r) Hh HD Hvr)
    as [(w1 & E1 & S1 & C1 & H1 & O1 & L1) | (w1 & E1 & S1 & C1 & HD1 & V1 & O1 & L1 & B1 & X1 & Y1)];
    unfold NEEDBITS in E1; rewrite E1; cbn [ares_set];
    destruct w1 as [s1 c1 r1]; cbn [w_s w_c w_r] in S1, C1, O1, L1 |- *; subst s1 c1.
  - (* both header bytes in: hold = h *)
    cbn [w_r] in H1. change (wset_s (mkW s c r1) (iset_wbits s kc)) with (mkW (iset_wbits s kc) c r1).
    change (is_wrap (iset_wbits s kc)) with (is_wrap s). change (is_wbits (iset_wbits s kc)) with kc.
    assert (Hol1 : ir_out r1 = ir_left r1) by (rewrite O1, L1; exact Hol).
    rewrite !abind_run. cbn [HOLD gr w_r]. rewrite H1.
    destruct (negb (Z.land (is_wrap s) 2 =? 0) && (h =? 35615)) eqn:Eg.
    + (* gzip: both at wbits 15 *)
      assert (K15 : kc = 15) by (rewrite Hkc; unfold kcof, kof; rewrite Eg; reflexivity). clear Hkc Kr. subst kc.
      rewrite !abind_run. rewrite Hwb. cbn [Z.eqb us aret wset_s w_s]. apply RRh_refl.
    + (* zlib *)
      pose proof (len_kof (is_wrap s) h Hh Eg) as Hlen.
      rewrite !abind_run. cbn [BITS gr w_r]. rewrite H1.
      destruct ((Z.land (is_wrap s) 1 =? 0) || negb (wrap64 (shl32 (BITSv h 8) 8 + Z.shiftr h 8) mod 31 =? 0)) eqn:Et.
      { exact (go_bad_pair h kc B N _ s c r1 Hws Hol1). }
      rewrite !abind_run. cbn [BITS gr w_r]. rewrite H1.
      destruct (negb (BITSv h 4 =? Z_DEFLATED)) eqn:Ec.
      { exact (go_bad_pair h kc B N _ s c r1 Hws Hol1). }
      rewrite !abind_run. cbn [DROPBITS ur wset_r w_r].
      set (r2 := irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (wrap32 (ir_bits r1 - 4))).
      assert (Hol2 : ir_out r2 = ir_left r2) by exact Hol1.
      assert (Ehr : ir_hold r2 = Z.shiftr h 4) by (unfold r2; cbn; rewrite H1; reflexivity).
      change (wset_r (mkW s c r1) r2) with (mkW s c r2).
      change (wset_r (mkW (iset_wbits s kc) c r1) r2) with (mkW (iset_wbits s kc) c r2).
      rewrite !abind_run. cbn [BITS gr w_r]. rewrite Ehr, Hlen.
      set (K := kof (is_wrap s) h). unfold kcof in Hkc. fold K in Hkc.
      destruct (iv_16 iv).
      * rewrite !abind_run. cbn [gs w_s]. change (is_wbits (iset_wbits s kc)) with kc. rewrite Hwb.
        destruct (Z.ltb_spec 15 K) as [GK | GK].
        { cbn [orb]. exact (go_bad_pair h kc B N _ s c r2 Hws Hol2). }
        assert (Ek : kc = K) by lia. rewrite Ek. rewrite Z.ltb_irrefl.
        assert (EK0 : (K =? 0) = false) by (apply Z.eqb_neq; lia).
        rewrite EK0. cbn [orb andb negb Z.eqb]. rewrite !abind_run. cbn [us aret wset_s w_s]. apply RRh_refl.
      * (* [14] rt14: the iv_16 = false branch is the 1.4 order too (check, then store), so the iv_16 proof *)
        rewrite !abind_run. cbn [gs w_s]. change (is_wbits (iset_wbits s kc)) with kc. rewrite Hwb.
        destruct (Z.ltb_spec 15 K) as [GK | GK].
        { cbn [orb]. exact (go_bad_pair h kc B N _ s c r2 Hws Hol2). }
        assert (Ek : kc = K) by lia. rewrite Ek. rewrite Z.ltb_irrefl.
        assert (EK0 : (K =? 0) = false) by (apply Z.eqb_neq; lia).
        rewrite EK0. cbn [orb andb negb Z.eqb]. rewrite !abind_run. cbn [us aret wset_s w_s]. apply RRh_refl.
  - (* a leave: the pair, at HEAD *)
    cbn [RRh wset_s]. right. unfold W0h, setwb. cbn [w_s w_c w_r wset_s].
    split; [reflexivity|]. split; [exact Hws|]. split; [rewrite O1, L1; exact Hol|]. left.
    split; [exact Hm|]. split; [exact Hwb|]. split; [exact Hw0|]. split; [exact Hkc|]. split; [exact Hh|].
    split; [exact HD1|]. split; [exact V1|]. cbn [w_r] in B1, X1, Y1. split; [lia|]. split; [lia|].
    split; [lia|]. split; [exact HSB | exact HNI].
Qed.

Lemma bad_w0h : forall h kc B N s c r, W0h h kc B N (mkW s c r) (mkW (iset_wbits s kc) c r) -> is_mode s = BAD ->
  RRh h kc B N (arm_BAD (mkW s c r)) (arm_BAD (mkW (iset_wbits s kc) c r)).
Proof.
  intros h kc B N s c r (_ & Hws & Hol & _) Hm. cbn [w_s w_r] in Hws, Hol.
  unfold arm_BAD, abind, ur, aleave. cbn. right. unfold W0h, setwb. cbn.
  split; [reflexivity|]. split; [exact Hws|]. split; [exact Hol|]. right; left; exact Hm.
Qed.

Lemma mem_w0h : forall h kc B N w w', W0h h kc B N w w' -> RRh h kc B N (arm_MEM w) (arm_MEM w').
Proof. intros h kc B N w w' H. unfold arm_MEM, areturn. cbn [RRh]. split; [reflexivity | right; exact H]. Qed.

Theorem dispatch_w0h : forall iv fl h kc B N w w', WRh h kc B N w w' ->
  RRh h kc B N (dispatch iv fl w) (dispatch iv fl w').
Proof.
  intros iv fl h kc B N w w' [-> | H]; [apply RRh_refl|].
  pose proof H as (E & _ & _ & HC). subst w'. destruct w as [s c r].
  change (setwb (mkW s c r) kc) with (mkW (iset_wbits s kc) c r) in *.
  destruct HC as [(Hm & _) | [Hm | Hm]]; cbn [w_s] in Hm.
  - rewrite (dispatch_HEAD iv fl (mkW s c r) Hm), (dispatch_HEAD iv fl (mkW (iset_wbits s kc) c r) Hm).
    exact (head_w0h iv h kc B N s c r H Hm).
  - rewrite (dispatch_BAD iv fl (mkW s c r) Hm), (dispatch_BAD iv fl (mkW (iset_wbits s kc) c r) Hm).
    exact (bad_w0h h kc B N s c r H Hm).
  - rewrite (dispatch_MEM iv fl (mkW s c r) Hm), (dispatch_MEM iv fl (mkW (iset_wbits s kc) c r) Hm).
    exact (mem_w0h h kc B N _ _ H).
Qed.

(** ** The loop *)

Definition RKh (h kc B N : Z) (x y : iw + (istop * iw)) : Prop :=
  match x, y with
  | inl a, inl b => WRh h kc B N a b
  | inr (st, a), inr (st', b) => st' = st /\ WRh h kc B N a b
  | _, _ => False
  end.

Lemma lstep_w0h : forall iv fl h kc B N w w', WRh h kc B N w w' ->
  RKh h kc B N (lstep iv fl w) (lstep iv fl w').
Proof.
  intros iv fl h kc B N w w' H. pose proof (dispatch_w0h iv fl h kc B N w w' H) as D. unfold lstep.
  destruct (dispatch iv fl w) as [a x | x | rc x]; destruct (dispatch iv fl w') as [a' x' | x' | rc' x'];
    cbn [RRh] in D; cbn [RKh]; try contradiction.
  - exact D.
  - split; [reflexivity | exact D].
  - destruct D as (-> & D). split; [reflexivity | exact D].
Qed.

Lemma iterK_w0h : forall iv fl h kc B N n w w', WRh h kc B N w w' ->
  RKh h kc B N (iterK_nat n (lstep iv fl) w) (iterK_nat n (lstep iv fl) w').
Proof.
  intros iv fl h kc B N n. induction n as [|n IH]; intros w w' H; [exact H|]. cbn [iterK_nat].
  pose proof (lstep_w0h iv fl h kc B N w w' H) as L.
  destruct (lstep iv fl w) as [a | [st a]]; destruct (lstep iv fl w') as [b | [st' b]]; cbn [RKh] in L;
    try contradiction.
  - exact (IH a b L).
  - cbn [RKh]. exact L.
Qed.

Lemma WRh_c : forall h kc B N w w', WRh h kc B N w w' -> w_c w' = w_c w.
Proof. intros h kc B N w w' [-> | (-> & _)]; reflexivity. Qed.

Theorem inf_loop_w0h : forall iv fl h kc B N w w', WRh h kc B N w w' ->
  fst (inf_loop iv fl w') = fst (inf_loop iv fl w)
  /\ WRh h kc B N (snd (inf_loop iv fl w)) (snd (inf_loop iv fl w')).
Proof.
  intros iv fl h kc B N w w' H.
  change (inf_loop iv fl w) with (iterZ (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) (lstep iv fl)
                                    (fun w => (SLeave, w)) w).
  change (inf_loop iv fl w') with (iterZ (64 * (ic_avail_in (w_c w') + ic_avail_out (w_c w') + 64)) (lstep iv fl)
                                     (fun w => (SLeave, w)) w').
  rewrite (WRh_c h kc B N w w' H), !iterZ_nat.
  pose proof (iterK_w0h iv fl h kc B N (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w w' H)
    as K.
  destruct (iterK_nat _ (lstep iv fl) w) as [a | [st a]]; destruct (iterK_nat _ (lstep iv fl) w') as [b | [st' b]];
    cbn [RKh] in K; try contradiction; cbn [fst snd].
  - split; [reflexivity | exact K].
  - exact K.
Qed.

End RtBudS.
