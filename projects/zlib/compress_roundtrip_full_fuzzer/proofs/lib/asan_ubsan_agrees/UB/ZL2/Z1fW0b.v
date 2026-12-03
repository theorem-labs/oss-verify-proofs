(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fW0b — one inflate call from a state at wbits 0, against the same state at wbits [kc] (pc-inflate,
                ;        I4c). NEW.

    ZL2/Z1fW0's trip pair, lifted to a call (inflate_p, inflate_den) and a session call (UB.ZL2.I4bRun.zstep), as R2W/ZW0
    lifts its own. Between calls the left state is [S0h]: at HEAD with wbits 0 and none or the first of the header's
    two bytes in hold, or at BAD or MEM. [HDRc]: the call's input holds the header's bytes the state has not taken. A
    call keeps the pair or makes the two equal, with the same bytes taken, the same output and the same return; while
    the pair is at HEAD, the bits held are 8 per byte the call took ([SRh]). *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2g.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZW0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fW0.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma BAD_HEAD : BAD <> HEAD. Proof. cbv. discriminate. Qed.
Lemma MEM_HEAD : MEM <> HEAD. Proof. cbv. discriminate. Qed.

(** ** The pair between calls *)

Definition S0h (h kc : Z) (s : inflate_state) : Prop :=
  is_wsize s = 0
  /\ ((is_mode s = HEAD /\ is_wbits s = 0 /\ is_wrap s <> 0 /\ kc = kcof (is_wrap s) h /\ 0 <= h < 65536
       /\ ((is_bits s = 0 /\ is_hold s = 0) \/ (is_bits s = 8 /\ is_hold s = Z.land h 255)))
      \/ is_mode s = BAD \/ is_mode s = MEM).

Definition HDRc (h : Z) (s : inflate_state) (inp : list Z) : Prop :=
  is_mode s = HEAD ->
  (is_bits s = 0 -> (0 < zlength inp -> nth 0 inp 0 = Z.land h 255) /\ (1 < zlength inp -> nth 1 inp 0 = Z.shiftr h 8))
  /\ (is_bits s = 8 -> 0 < zlength inp -> nth 0 inp 0 = Z.shiftr h 8).

(** The left state [s] after a call that took [u] bytes, the call having started with [B] bits and [N] bytes. *)
Definition SRh (h kc B N u : Z) (s s' : inflate_state) : Prop :=
  s' = s \/ (s' = iset_wbits s kc /\ S0h h kc s /\ (is_mode s = HEAD -> is_bits s = B + 8 * u /\ 0 <= u <= N)).

(** ** The call's start *)

Lemma start_parts : forall s zc,
  w_s (start s (icall_of_zcall zc)) = s /\ w_c (start s (icall_of_zcall zc)) = icall_of_zcall zc
  /\ w_r (start s (icall_of_zcall zc))
     = mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold s) (is_bits s) (zlength (zc_input zc))
            (zc_avail_out zc) Z_OK.
Proof. intros s zc. split; [reflexivity|]. split; reflexivity. Qed.

(** [B]: the bits the call starts with, when it starts at HEAD (any value otherwise). *)
Lemma start_w0h : forall h kc B s zc, S0h h kc s -> HDRc h s (zc_input zc) -> zlength (zc_input zc) < rt_bud ->
  (is_mode s = HEAD -> B = is_bits s) ->
  W0h h kc B (zlength (zc_input zc)) (start s (icall_of_zcall zc)) (start (iset_wbits s kc) (icall_of_zcall zc)).
Proof.
  intros h kc B s zc (Hws & HC) HD HN HB. pose proof (zlength_nonneg (zc_input zc)) as N0.
  split; [reflexivity|].
  destruct (start_parts s zc) as (Es & Ec & Er). rewrite Es, Ec, Er.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  change (ic_input (icall_of_zcall zc)) with (arr_of_list (zc_input zc)).
  change (ic_next_in (icall_of_zcall zc)) with 0.
  split; [exact Hws|]. split; [reflexivity|].
  destruct HC as [(Hm & Hwb & Hw0 & Hkc & Hh & HSB) | [Hm | Hm]]; [left | right; left; exact Hm | right; right; exact Hm].
  rewrite (HB Hm).
  split; [exact Hm|]. split; [exact Hwb|]. split; [exact Hw0|]. split; [exact Hkc|]. split; [exact Hh|].
  split.
  { destruct (HD Hm) as (D0 & D8). unfold HDRr. cbn [ir_next ir_have ir_hold ir_bits].
    change (ic_input (icall_of_zcall zc)) with (arr_of_list (zc_input zc)).
    destruct HSB as [(B0 & H0) | (B8 & H8)]; [left | right].
    - split; [exact B0|]. split; [exact H0|]. rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2g.aol_get.
      split; intros X.
      + destruct (Z.leb_spec 0 0) as [_ | Y]; [| lia]. destruct (Z.ltb_spec 0 (zlength (zc_input zc))) as [_ | Y]; [| lia].
        exact (proj1 (D0 B0) X).
      + destruct (Z.leb_spec 0 (0 + 1)) as [_ | Y]; [| lia].
        destruct (Z.ltb_spec (0 + 1) (zlength (zc_input zc))) as [_ | Y]; [| lia].
        exact (proj2 (D0 B0) X).
    - split; [exact B8|]. split; [exact H8|]. rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2g.aol_get. intros X.
      destruct (Z.leb_spec 0 0) as [_ | Y]; [| lia]. destruct (Z.ltb_spec 0 (zlength (zc_input zc))) as [_ | Y]; [| lia].
      exact (D8 B8 X). }
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [| reflexivity].
  destruct HSB as [(B0 & H0) | (B8 & H8)]; [left | right]; repeat split; assumption.
Qed.

(** ** The leave *)

Lemma leave_tail_wk : forall fl s c r k,
  leave_tail fl (iset_wbits s k) c r = (iset_wbits (fst (leave_tail fl s c r)) k, snd (leave_tail fl s c r)).
Proof.
  intros fl s c r k. unfold leave_tail. cbn [is_wrap is_total iset_total iset_wbits].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

Lemma leave_tail_fields : forall fl s c r,
  is_mode (fst (leave_tail fl s c r)) = is_mode s /\ is_wbits (fst (leave_tail fl s c r)) = is_wbits s
  /\ is_wsize (fst (leave_tail fl s c r)) = is_wsize s /\ is_wrap (fst (leave_tail fl s c r)) = is_wrap s
  /\ is_bits (fst (leave_tail fl s c r)) = is_bits s /\ is_hold (fst (leave_tail fl s c r)) = is_hold s
  /\ zr_consumed (snd (leave_tail fl s c r)) = ic_next_in c.
Proof.
  intros fl s c r. unfold leave_tail. cbn [is_wrap is_total iset_total].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)); cbn;
    repeat split; reflexivity.
Qed.

Lemma leave_w0h : forall ans fl h kc B N s c r, W0h h kc B N (mkW s c r) (mkW (iset_wbits s kc) c r) ->
  inf_leave_p ans fl (mkW (iset_wbits s kc) c r)
  = ((iset_wbits (fst (fst (inf_leave_p ans fl (mkW s c r)))) kc, snd (fst (inf_leave_p ans fl (mkW s c r)))),
     snd (inf_leave_p ans fl (mkW s c r)))
  /\ S0h h kc (fst (fst (inf_leave_p ans fl (mkW s c r))))
  /\ (is_mode (fst (fst (inf_leave_p ans fl (mkW s c r)))) = HEAD ->
      is_bits (fst (fst (inf_leave_p ans fl (mkW s c r))))
        = B + 8 * zr_consumed (snd (fst (inf_leave_p ans fl (mkW s c r))))
      /\ 0 <= zr_consumed (snd (fst (inf_leave_p ans fl (mkW s c r)))) <= N).
Proof.
  intros ans fl h kc B N s c r (_ & Hws & Hol & HC). cbn [w_s w_c w_r] in Hws, Hol, HC.
  set (c' := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r))
               (ir_have r)).
  assert (LN : forall s1, is_wsize s1 = 0 -> leave_need fl s1 c' r = false).
  { intros s1 Hs1. unfold leave_need, c'. rewrite Hs1. cbn [Z.eqb negb orb ic_avail_out icset_avail_in icset_next_in
      icset_avail_out icset_next_out]. rewrite Hol, Z.eqb_refl. reflexivity. }
  unfold inf_leave_p, RESTORE. cbn [w_s w_c w_r]. fold c'.
  rewrite (LN (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) Hws).
  rewrite (LN (iset_bits (iset_hold (iset_wbits s kc) (ir_hold r)) (ir_bits r)) Hws).
  change (iset_bits (iset_hold (iset_wbits s kc) (ir_hold r)) (ir_bits r))
    with (iset_wbits (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) kc).
  rewrite leave_tail_wk. cbn [fst snd]. split; [reflexivity|].
  destruct (leave_tail_fields fl (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) c' r)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  cbn [is_mode is_wbits is_wsize is_wrap is_bits is_hold iset_bits iset_hold] in F1, F2, F3, F4, F5, F6.
  assert (Ec' : ic_next_in c' = ir_next r) by reflexivity. rewrite Ec' in F7.
  rewrite F1, F5, F7. split.
  - split; [rewrite F3; exact Hws|]. rewrite F1, F2, F4, F5, F6.
    destruct HC as [(Hm & Hwb & Hw0 & Hkc & Hh & HD & _) | [Hm | Hm]]; [left | right; left; exact Hm | right; right; exact Hm].
    split; [exact Hm|]. split; [exact Hwb|]. split; [exact Hw0|]. split; [exact Hkc|]. split; [exact Hh|].
    destruct HD as [(B0 & H0 & _) | (B8 & H8 & _)]; [left | right]; split; assumption.
  - intros Hm. destruct HC as [(_ & _ & _ & _ & _ & _ & Hvr & HB & Hn0 & HN & _) | [Hm' | Hm']].
    + split; [exact HB | lia].
    + rewrite Hm in Hm'. exfalso; exact (BAD_HEAD (eq_sym Hm')).
    + rewrite Hm in Hm'. exfalso; exact (MEM_HEAD (eq_sym Hm')).
Qed.

(** ** One inflate call *)

(** A trip's return (SRet): the left state, as is. *)
Lemma sret_w0h : forall h kc B N s c r, W0h h kc B N (mkW s c r) (mkW (iset_wbits s kc) c r) ->
  S0h h kc s /\ (is_mode s = HEAD -> is_bits s = B + 8 * ic_next_in c /\ 0 <= ic_next_in c <= N).
Proof.
  intros h kc B N s c r (_ & Hws & _ & HC). cbn [w_s w_c w_r] in Hws, HC. split.
  - split; [exact Hws|].
    destruct HC as [(Hm & Hwb & Hw0 & Hkc & Hh & _ & _ & _ & _ & _ & HSB & _) | [Hm | Hm]];
      [left | right; left; exact Hm | right; right; exact Hm].
    split; [exact Hm|]. split; [exact Hwb|]. split; [exact Hw0|]. split; [exact Hkc|]. split; [exact Hh|].
    destruct HSB as [(_ & B0 & H0) | (_ & B8 & H8)]; [left | right]; split; assumption.
  - intros Hm. destruct HC as [(_ & _ & _ & _ & _ & _ & Hvr & _ & Hn0 & HN & HSB & HNI) | [Hm' | Hm']].
    + rewrite HNI. destruct HSB as [(-> & B0 & _) | (-> & B8 & _)]; split; lia.
    + rewrite Hm in Hm'. exfalso; exact (BAD_HEAD (eq_sym Hm')).
    + rewrite Hm in Hm'. exfalso; exact (MEM_HEAD (eq_sym Hm')).
Qed.

Lemma postp_w0h : forall ans fl h kc B N p p', fst p' = fst p -> WRh h kc B N (snd p) (snd p') ->
  snd (fst (postp ans fl p')) = snd (fst (postp ans fl p)) /\ snd (postp ans fl p') = snd (postp ans fl p)
  /\ SRh h kc B N (zr_consumed (snd (fst (postp ans fl p)))) (fst (fst (postp ans fl p))) (fst (fst (postp ans fl p'))).
Proof.
  intros ans fl h kc B N [st a] [st' a'] E H. cbn [fst snd] in E, H. subst st'.
  destruct H as [-> | H]; [split; [reflexivity | split; [reflexivity | left; reflexivity]]|].
  pose proof H as (-> & Hws & _ & HC). destruct a as [s c r].
  change (setwb (mkW s c r) kc) with (mkW (iset_wbits s kc) c r) in *. cbn [w_s w_c w_r] in Hws, HC.
  destruct st as [| rc]; cbn [postp].
  - destruct (leave_w0h ans fl h kc B N s c r H) as (L1 & L2 & L3). rewrite L1. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity|]. split; [exact L2 | exact L3].
  - cbn [fst snd w_s w_c]. split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity|].
    exact (sret_w0h h kc B N s c r H).
Qed.

Lemma S0h_mt : forall h kc s, S0h h kc s -> (is_mode s =? TYPE) = false.
Proof. intros h kc s (_ & [(M & _) | [M | M]]); rewrite M; reflexivity. Qed.

Theorem inflate_p_w0h : forall iv ans h kc B s zc fl, S0h h kc s -> HDRc h s (zc_input zc) ->
  zlength (zc_input zc) < rt_bud -> (is_mode s = HEAD -> B = is_bits s) ->
  snd (fst (inflate_p iv ans (iset_wbits s kc) zc fl)) = snd (fst (inflate_p iv ans s zc fl))
  /\ snd (inflate_p iv ans (iset_wbits s kc) zc fl) = snd (inflate_p iv ans s zc fl)
  /\ SRh h kc B (zlength (zc_input zc)) (zr_consumed (snd (fst (inflate_p iv ans s zc fl))))
       (fst (fst (inflate_p iv ans s zc fl))) (fst (fst (inflate_p iv ans (iset_wbits s kc) zc fl))).
Proof.
  intros iv ans h kc B s zc fl HS HD HN HB. pose proof (zlength_nonneg (zc_input zc)) as N0.
  destruct (inflateStateCheck s) eqn:Ec.
  - assert (Ec' : inflateStateCheck (iset_wbits s kc) = true) by exact Ec.
    unfold inflate_p. rewrite Ec, Ec'. cbn [fst snd zret_of_icall zr_consumed icall_of_zcall ic_next_in].
    split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity|]. split; [exact HS|].
    intros Hm. rewrite (HB Hm). split; lia.
  - assert (Ec' : inflateStateCheck (iset_wbits s kc) = false) by exact Ec.
    pose proof (S0h_mt h kc s HS) as Mt.
    assert (Mt' : (is_mode (iset_wbits s kc) =? TYPE) = false) by exact Mt.
    rewrite (inflate_p_post iv ans s zc fl Ec Mt), (inflate_p_post iv ans (iset_wbits s kc) zc fl Ec' Mt').
    pose proof (inf_loop_w0h iv fl h kc B (zlength (zc_input zc)) _ _
                  (or_intror (start_w0h h kc B s zc HS HD HN HB))) as (L1 & L2).
    exact (postp_w0h ans fl h kc _ _ _ _ L1 L2).
Qed.

(** The denied window's call (IRealSU.inflate_den). *)
Lemma lv_preI_wk : forall w k, lv_preI (setwb w k) = (iset_wbits (fst (lv_preI w)) k, snd (lv_preI w))
  /\ is_wsize (fst (lv_preI w)) = is_wsize (w_s w).
Proof.
  intros [s c r] k. unfold lv_preI, RESTORE, setwb, UPDATE_CHECK_bytes. cbn.
  destruct (Z.land (is_wrap s) 4 =? 0), ((ir_out r - ir_left r) =? 0), (is_flags s =? 0), (is_last s =? 0),
    (is_mode s =? TYPE), (is_mode s =? LEN_), (is_mode s =? COPY_); cbn; repeat split; reflexivity.
Qed.

Lemma postd_w0h : forall h kc B N p p', fst p' = fst p -> WRh h kc B N (snd p) (snd p') ->
  snd (postd p') = snd (postd p) /\ SRh h kc B N (zr_consumed (snd (postd p))) (fst (postd p)) (fst (postd p')).
Proof.
  intros h kc B N [st a] [st' a'] E H. cbn [fst snd] in E, H. subst st'.
  destruct H as [-> | H]; [split; [reflexivity | left; reflexivity]|].
  pose proof H as (-> & Hws & _ & HC). destruct a as [s c r]. cbn [w_s w_c w_r] in Hws, HC.
  destruct st as [| rc]; cbn [postd].
  - destruct (lv_preI_wk (mkW s c r) kc) as (L1 & K1). rewrite L1.
    destruct (lv_preI (mkW s c r)) as [s' c'] eqn:El. cbn [fst snd w_s] in K1 |- *.
    split; [reflexivity|]. right. split; [reflexivity|]. split.
    + split; [exact (eq_trans K1 Hws)|]. right; right; reflexivity.
    + intros X. exfalso. exact (MEM_HEAD X).
  - change (setwb (mkW s c r) kc) with (mkW (iset_wbits s kc) c r) in *. cbn [fst snd w_s w_c].
    split; [reflexivity|]. right. split; [reflexivity|]. exact (sret_w0h h kc B N s c r H).
Qed.

Theorem inflate_den_w0h : forall iv h kc B s zc fl, S0h h kc s -> HDRc h s (zc_input zc) ->
  zlength (zc_input zc) < rt_bud -> (is_mode s = HEAD -> B = is_bits s) ->
  snd (inflate_den iv (iset_wbits s kc) zc fl) = snd (inflate_den iv s zc fl)
  /\ SRh h kc B (zlength (zc_input zc)) (zr_consumed (snd (inflate_den iv s zc fl)))
       (fst (inflate_den iv s zc fl)) (fst (inflate_den iv (iset_wbits s kc) zc fl)).
Proof.
  intros iv h kc B s zc fl HS HD HN HB. pose proof (zlength_nonneg (zc_input zc)) as N0.
  destruct (inflateStateCheck s) eqn:Ec.
  - assert (Ec' : inflateStateCheck (iset_wbits s kc) = true) by exact Ec.
    unfold inflate_den. rewrite Ec, Ec'. cbn [fst snd zret_of_icall zr_consumed icall_of_zcall ic_next_in].
    split; [reflexivity|]. right. split; [reflexivity|]. split; [exact HS|].
    intros Hm. rewrite (HB Hm). split; lia.
  - assert (Ec' : inflateStateCheck (iset_wbits s kc) = false) by exact Ec.
    pose proof (S0h_mt h kc s HS) as Mt.
    assert (Mt' : (is_mode (iset_wbits s kc) =? TYPE) = false) by exact Mt.
    rewrite (inflate_den_post iv s zc fl Ec Mt), (inflate_den_post iv (iset_wbits s kc) zc fl Ec' Mt').
    pose proof (inf_loop_w0h iv fl h kc B (zlength (zc_input zc)) _ _
                  (or_intror (start_w0h h kc B s zc HS HD HN HB))) as (L1 & L2).
    exact (postd_w0h h kc _ _ _ _ L1 L2).
Qed.

End RtBudS.
