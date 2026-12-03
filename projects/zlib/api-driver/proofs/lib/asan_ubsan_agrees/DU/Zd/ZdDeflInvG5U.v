(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 5: the HCRC state, the
   header's end. It writes BUSY_STATE and flushes: a short flush returns (bytes still pending, the held bits still
   cleared under hn), a full one goes on to the blocks with the real bits (ZdDeflInvG2U.G_unzb). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG4U.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp_set_status : forall s v, flush_pending (set_status s v) = set_status (flush_pending s) v.
Proof.
  intros s v. replace (set_status s v) with (sg v (ds_gzhead s) s) by (destruct s; reflexivity).
  rewrite sg_flush_pending. pose proof (fp_keep s) as _. unfold sg.
  replace (ds_gzhead s) with (ds_gzhead (flush_pending s)).
  - destruct (flush_pending s); reflexivity.
  - destruct s. unfold flush_pending, tr_flush_bits, bi_flush, put_short, put_byte. cbn.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Section G5.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).
  Local Notation HI := (HI ws hs PBL ILEN OCAP tot0).

  (** one header byte, with room *)
  Lemma put_HI : forall s c, HI s -> ds_pending_out s = 0 -> ds_pending s < ds_pending_buf_size s ->
    HI (put_byte s c) /\ ds_pending_out (put_byte s c) = 0 /\ ds_status (put_byte s c) = ds_status s
    /\ ds_pending (put_byte s c) = ds_pending s + 1 /\ ds_pending_buf_size (put_byte s c) = ds_pending_buf_size s.
  Proof.
    intros s c Hs P0 R. pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & _).
    pose proof Hs as (H & D & SN & B & W & HB).
    split; [| destruct s; cbn in *; repeat split; assumption || lia].
    split; [destruct s; exact H|].
    split; [apply G_put_byte; [exact HPBL | exact H | exact D | exact SN | lia]|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** the adler reset after the header CRC bytes *)
  Lemma adl_HI : forall s, HI s -> HI (set_strm s (cset_adler (ds_strm s) crc32_init))
    /\ ds_pending_out (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_pending_out s
    /\ ds_status (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_status s
    /\ ds_pending (set_strm s (cset_adler (ds_strm s) crc32_init)) = ds_pending s.
  Proof.
    intros s (H & D & SN & B & W & HB). split; [| destruct s; repeat split].
    split; [destruct s; exact H|]. split; [apply G_adler; [exact D | exact W | unfold crc32_init; lia]|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** what the HCRC state returns *)
  Definition HRH (r : deflate_state * option Z) : Prop :=
    let '(t, o) := r in
    dc (hn t) /\ ds_sym_next t = 0 /\ ds_bi_valid t < 8 /\ 0 <= ds_bi_valid t /\ 0 <= ds_bi_buf t < 2 ^ 16 /\ ds_wrap t = 2
    /\ match o with
       | Some rc => rc = Z_OK /\ cs_avail_out (ds_strm t) = 0 /\ (hdr4 (ds_status t) = true \/ ds_status t = BUSY_STATE)
       | None => ds_status t = BUSY_STATE /\ ds_pending t = 0 /\ ds_pending_out t = 0
       end.

  (** HI facts as HRH's head *)
  Lemma HI_HRH : forall t, HI t -> dc (hn t) /\ ds_sym_next t = 0 /\ ds_bi_valid t < 8 /\ 0 <= ds_bi_valid t
    /\ 0 <= ds_bi_buf t < 2 ^ 16 /\ ds_wrap t = 2.
  Proof.
    intros t (H & D & SN & B & W & HB). split; [exact D|]. split; [exact SN|]. split; [exact B|].
    split; [exact (proj1 HB)|]. split; [exact (proj2 HB) | exact W].
  Qed.

  (** the header's end: BUSY_STATE and the flush *)
  Lemma busy_end : forall s2, HI s2 ->
    HRH (let x := flush_pending (set_status s2 BUSY_STATE) in if negb (ds_pending x =? 0) then need_room x else (x, None)).
  Proof.
    intros s2 H2. cbv zeta. rewrite fp_set_status.
    destruct (flush_HI ws hs PBL ILEN OCAP tot0 HPBL s2 H2) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
    set (x2 := flush_pending s2) in *.
    pose proof Hf as (Hh & D & SN & B & W & (B0 & BB)).
    clearbody x2.
    change (ds_pending (set_status x2 BUSY_STATE)) with (ds_pending x2).
    destruct (Z.eqb_spec (ds_pending x2) 0) as [P0 | P0]; cbn [negb]; unfold need_room; cbv iota beta.
    - (* drained: the real bits are back *)
      cbn [HRH]. pose proof (Pf P0) as Po.
      assert (Ez : hn (set_status x2 BUSY_STATE) = sg BUSY_STATE 0 x2).
      { unfold hn, hz, ZdDeflInvGU.hs, zb, sg. destruct x2; cbn in *. rewrite P0. reflexivity. }
      rewrite Ez. rewrite (hn_hdr x2 Hh) in D.
      assert (U : dc (sg BUSY_STATE 0 x2)).
      { apply (G_unzb ws hs PBL ILEN OCAP tot0 HPBL); [exact D | ..]; unfold sg; destruct x2; cbn in *;
          first [assumption | lia | (unfold BUSY_STATE, INIT_STATE, GZIP_STATE; lia)]. }
      split; [exact U|]. destruct x2; cbn in *.
      split; [assumption|]. split; [assumption|]. split; [lia|]. split; [assumption|]. split; [assumption|].
      split; [reflexivity|]. split; assumption.
    - (* bytes still pending: need_room in BUSY_STATE; the bits stay cleared under hn *)
      cbn [HRH].
      assert (A0 : cs_avail_out (ds_strm x2) = 0)
        by (destruct (Z.eq_dec (cs_avail_out (ds_strm x2)) 0) as [E|E]; [exact E | exfalso; exact (P0 (proj1 (Af E)))]).
      assert (Ez : hn (set_last_flush (set_status x2 BUSY_STATE) (-1)) = hn (set_last_flush x2 (-1))).
      { assert (Hl : hdr4 (ds_status (set_last_flush x2 (-1))) = true) by (destruct x2; exact Hh).
        rewrite (hn_hdr _ Hl). unfold hn, hz, ZdDeflInvGU.hs.
        replace (ds_pending (set_last_flush (set_status x2 BUSY_STATE) (-1))) with (ds_pending x2) by (destruct x2; reflexivity).
        replace (ds_bi_valid (set_last_flush (set_status x2 BUSY_STATE) (-1))) with (ds_bi_valid x2) by (destruct x2; reflexivity).
        replace (ds_status (set_last_flush (set_status x2 BUSY_STATE) (-1))) with BUSY_STATE by (destruct x2; reflexivity).
        replace (hdr4 BUSY_STATE || negb (ds_pending x2 =? 0) && (ds_bi_valid x2 <? 8)
                 && negb ((BUSY_STATE =? INIT_STATE) || (BUSY_STATE =? GZIP_STATE))) with true.
        - unfold zb, sg. destruct x2; reflexivity.
        - destruct (Z.eqb_spec (ds_pending x2) 0) as [E|_]; [contradiction|]. destruct (Z.ltb_spec (ds_bi_valid x2) 8); [reflexivity | lia]. }
      rewrite Ez. destruct (HI_HRH _ (lf_HI ws hs PBL ILEN OCAP tot0 x2 Hf)) as (D' & _).
      split; [exact D'|]. destruct x2; cbn in *.
      split; [assumption|]. split; [assumption|]. split; [lia|]. split; [assumption|]. split; [assumption|].
      split; [reflexivity|]. split; [exact A0 | right; reflexivity].
  Qed.

  (** the two header-CRC bytes and the adler reset, from pending_out 0 with room for two *)
  Lemma crc2_HI : forall s, HI s -> ds_pending_out s = 0 -> ds_pending s + 2 <= ds_pending_buf_size s ->
    let a := cs_adler (ds_strm s) in
    let s3 := put_byte (put_byte s (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
    let t := set_strm s3 (cset_adler (ds_strm s3) crc32_init) in
    HI t /\ ds_pending_out t = 0 /\ ds_status t = ds_status s.
  Proof.
    intros s Hs P0 R. cbv zeta.
    destruct (put_HI s (Z.land (cs_adler (ds_strm s)) 255) Hs P0 ltac:(lia)) as (H1 & P1 & S1 & Q1 & Z1).
    destruct (put_HI _ (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255) H1 P1 ltac:(rewrite Q1, Z1; lia))
      as (H2 & P2 & S2 & Q2 & Z2).
    destruct (adl_HI _ H2) as (H3 & P3 & S3 & _).
    split; [exact H3|]. split; [congruence | congruence].
  Qed.

  Lemma hcrc_state_HRH : forall gzh s, HI s -> ds_status s = HCRC_STATE -> ds_pending_out s = 0 ->
    HRH (deflate_hcrc_state gzh s).
  Proof.
    intros gzh s Hs St P0. unfold deflate_hcrc_state. rewrite St, Z.eqb_refl. cbn [negb].
    pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & Pp & Po & Pop).
    destruct (negb (gzh_hcrc gzh =? 0)).
    - destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT | GE].
      + destruct (flush_HI ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
        destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [F0 | F0]; cbn [negb]; unfold need_room; cbv iota beta zeta.
        * destruct (crc2_HI (flush_pending s) Hf (Pf F0) ltac:(rewrite F0, Zf; lia)) as (H3 & _ & _).
          cbv zeta in H3. apply busy_end. exact H3.
        * cbn [HRH]. destruct (HI_HRH _ (lf_HI ws hs PBL ILEN OCAP tot0 _ Hf)) as (D1 & SN1 & B1 & B01 & BB1 & W1).
          assert (A0 : cs_avail_out (ds_strm (flush_pending s)) = 0)
            by (destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending s))) 0) as [E|E];
                [exact E | exfalso; exact (F0 (proj1 (Af E)))]).
          split; [exact D1|]. split; [exact SN1|]. split; [exact B1|]. split; [exact B01|]. split; [exact BB1|].
          split; [exact W1|]. split; [reflexivity|].
          split; [destruct (flush_pending s); exact A0 | left; destruct Hf as (Hh & _); destruct (flush_pending s); exact Hh].
      + cbv iota beta zeta.
        destruct (crc2_HI s Hs P0 GE) as (H3 & _ & _). cbv zeta in H3. apply busy_end. exact H3.
    - cbv iota beta zeta. apply busy_end. exact Hs.
  Qed.
End G5.
