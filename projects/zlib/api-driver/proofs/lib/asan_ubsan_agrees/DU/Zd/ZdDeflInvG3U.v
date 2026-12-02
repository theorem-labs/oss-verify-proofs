(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 3: the EXTRA / NAME /
   COMMENT loops keep HI, the header-path form of DeflInvCore's dcore on the normalized state (ZdDeflInvGU.hn):
   a header status, dcore (hn s), no symbol, fewer than 8 held bits, wrap 2. The loop shapes and the fuel bound are
   ZdDeqEarlyU's (ex_fill, extra_loop_S, str_loop_S, the extra_loop_acc measure). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz FillWinModel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

(** a record buffer of bytes *)
Definition bytes (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Lemma buf_get_byte : forall l i, bytes l -> 0 <= buf_get l i < 256.
Proof.
  intros l i B. unfold buf_get. destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [L|L].
  - apply (proj1 (Forall_forall _ _) B). apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.

Lemma buf_take_bytes : forall l i n, bytes l -> bytes (buf_take l i n).
Proof.
  intros l i n B. unfold buf_take. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as (k & <- & _). apply buf_get_byte; exact B.
Qed.

(** what the EXTRA fill keeps *)
Lemma ex_fill_keep : forall gzh s beg c, let x := ZdDeqEarlyU.ex_fill gzh s beg c in
  ds_status x = ds_status s /\ ds_sym_next x = ds_sym_next s /\ ds_bi_valid x = ds_bi_valid s /\ ds_wrap x = ds_wrap s
  /\ ds_pending x = ds_pending_buf_size s /\ ds_pending_out x = ds_pending_out s
  /\ ds_pending_buf_size x = ds_pending_buf_size s /\ ds_gzindex x = ds_gzindex s + c /\ ds_bi_buf x = ds_bi_buf s.
Proof.
  intros gzh s beg c. cbv zeta. unfold ZdDeqEarlyU.ex_fill, hcrc_update, crc_pending, copy_extra. cbv zeta.
  destruct s; cbn. destruct (_ && _); cbn; repeat split.
Qed.

Local Ltac split_ifs := repeat match goal with |- context [if ?b then _ else _] => destruct b end.

Section G3.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** the header-path state *)
  Definition HI (s : deflate_state) : Prop :=
    hdr4 (ds_status s) = true /\ dc (hn s) /\ ds_sym_next s = 0 /\ ds_bi_valid s < 8 /\ ds_wrap s = 2
    /\ (0 <= ds_bi_valid s /\ 0 <= ds_bi_buf s < 2 ^ 16).

  (** the buffer size is PBL *)
  Lemma HI_pbs : forall s, HI s -> ds_pending_buf_size s = PBL /\ 0 <= ds_pending s /\ 0 <= ds_pending_out s
    /\ ds_pending_out s + ds_pending s <= PBL.
  Proof.
    intros s (H & D & _ & B & _). rewrite (hn_hdr s H) in D.
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & Pb & _ & Pp & Po & Pop & _).
    pose proof (zs_proj s) as (_ & Bv & Pd & Pt & _ & _ & _ & _ & Ps & _).
    rewrite Ps in Pb. rewrite Pd in Pp, Pop. rewrite Pt in Po, Pop. rewrite Bv in Pop. lia.
  Qed.

  (** one EXTRA fill, from pending_out 0 *)
  Lemma ex_fill_HI : forall gzh s beg, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    HI s -> ds_pending_out s = 0 -> 0 <= beg ->
    let x := ZdDeqEarlyU.ex_fill gzh s beg (ds_pending_buf_size s - ds_pending s) in
    HI x /\ ds_pending_out x = 0 /\ ds_pending x = ds_pending_buf_size s.
  Proof.
    intros gzh s beg BY Hs P0 B0. cbv zeta.
    pose proof (ex_fill_keep gzh s beg (ds_pending_buf_size s - ds_pending s)) as (Ks & Ksn & Kb & Kw & Kp & Ko & Kz & _ & Kbb).
    cbv zeta in *. pose proof (HI_pbs s Hs) as (Pb & Pp & Po & Pop).
    pose proof Hs as (H & D & SN & B & W & HB).
    split; [| split; [rewrite Ko; exact P0 | exact Kp]].
    split; [rewrite Ks; exact H|].
    split; [| split; [rewrite Ksn; exact SN | split; [rewrite Kb; exact B | split; [rewrite Kw; exact W | rewrite Kb, Kbb; exact HB]]]].
    unfold ZdDeqEarlyU.ex_fill. cbv zeta. rewrite hn_gzindex. apply dcore_gzi.
    apply G_hcrc; [exact HPBL | | | exact B0].
    - replace (ds_pending_buf_size (copy_extra gzh s (ds_pending_buf_size s - ds_pending s)))
        with (ds_pending s + (ds_pending_buf_size s - ds_pending s)) by (destruct s; cbn in *; lia).
      apply G_copy; [exact HPBL | exact H | exact D | exact SN | exact P0 | lia | lia | apply buf_take_bytes; exact BY].
    - destruct s; cbn in *; exact W.
  Qed.

  (** flush_pending keeps HI *)
  Lemma flush_HI : forall s, HI s -> let x := flush_pending s in
    HI x /\ (cs_avail_out (ds_strm x) <> 0 -> ds_pending x = 0 /\ ds_pending_out x = 0)
    /\ (ds_pending x = 0 -> ds_pending_out x = 0) /\ ds_status x = ds_status s
    /\ ds_pending_buf_size x = ds_pending_buf_size s.
  Proof.
    intros s Hs. cbv zeta. pose proof Hs as (H & D & SN & B & W & HB).
    pose proof (fp_keep s) as (Fs & Fw & _ & Fsn & Fz & _).
    assert (Fbb : ds_bi_buf (flush_pending s) = ds_bi_buf s).
    { unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s B). cbv zeta. destruct s; cbn; split_ifs; reflexivity. }
    pose proof (G_flush ws hs PBL ILEN OCAP tot0 HPBL s H B D SN) as (D' & A & P & _ & _ & _ & Fb). cbv zeta in *.
    split; [| split; [exact A | split; [exact P | split; [exact Fs | exact Fz]]]].
    split; [rewrite Fs; exact H|]. split; [exact D'|]. split; [rewrite Fsn; exact SN|].
    split; [rewrite Fb; exact B|]. split; [rewrite Fw; exact W|]. rewrite Fb, Fbb. exact HB.
  Qed.

  (** set_last_flush (-1) keeps HI *)
  Lemma lf_HI : forall s, HI s -> HI (set_last_flush s (-1)).
  Proof.
    intros s (H & D & SN & B & W & HB). split; [destruct s; exact H|].
    split; [apply G_last_flush; [exact D | lia]|]. destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** HCRC_UPDATE keeps HI *)
  Lemma hcrc_HI : forall gzh s beg, HI s -> 0 <= beg -> HI (hcrc_update gzh s beg)
    /\ ds_pending (hcrc_update gzh s beg) = ds_pending s /\ ds_pending_out (hcrc_update gzh s beg) = ds_pending_out s
    /\ ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s
    /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s.
  Proof.
    intros gzh s beg (H & D & SN & B & W & HB) B0.
    assert (K : ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_sym_next (hcrc_update gzh s beg) = ds_sym_next s
                /\ ds_bi_valid (hcrc_update gzh s beg) = ds_bi_valid s /\ ds_wrap (hcrc_update gzh s beg) = ds_wrap s
                /\ ds_pending (hcrc_update gzh s beg) = ds_pending s /\ ds_pending_out (hcrc_update gzh s beg) = ds_pending_out s
                /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s
                /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s
                /\ ds_bi_buf (hcrc_update gzh s beg) = ds_bi_buf s)
      by (unfold hcrc_update, crc_pending; destruct (_ && _); destruct s; cbn; repeat split).
    destruct K as (Ks & Ksn & Kb & Kw & Kp & Ko & Kz & Kg & Kbb).
    split; [| repeat split; assumption].
    split; [rewrite Ks; exact H|]. split; [apply G_hcrc; assumption|].
    rewrite Ksn, Kb, Kw, Kbb. split; [exact SN|]. split; [exact B|]. split; [exact W | exact HB].
  Qed.

  (** one NAME / COMMENT byte, with room *)
  Lemma pb_HI : forall s v c, HI s -> ds_pending_out s = 0 -> ds_pending s < ds_pending_buf_size s ->
    let s2 := put_byte (set_gzindex s v) c in
    HI s2 /\ ds_pending_out s2 = 0 /\ ds_status s2 = ds_status s /\ ds_pending_buf_size s2 = ds_pending_buf_size s.
  Proof.
    intros s v c Hs P0 R. cbv zeta. pose proof (HI_pbs s Hs) as (Pb & _). pose proof Hs as (H & D & SN & B & W & HB).
    assert (K : ds_status (put_byte (set_gzindex s v) c) = ds_status s /\ ds_sym_next (put_byte (set_gzindex s v) c) = ds_sym_next s
                /\ ds_bi_valid (put_byte (set_gzindex s v) c) = ds_bi_valid s /\ ds_wrap (put_byte (set_gzindex s v) c) = ds_wrap s
                /\ ds_pending_out (put_byte (set_gzindex s v) c) = ds_pending_out s
                /\ ds_pending_buf_size (put_byte (set_gzindex s v) c) = ds_pending_buf_size s
                /\ ds_bi_buf (put_byte (set_gzindex s v) c) = ds_bi_buf s)
      by (destruct s; cbn; repeat split).
    destruct K as (Ks & Ksn & Kb & Kw & Ko & Kz & Kbb).
    split; [| split; [rewrite Ko; exact P0 | split; [exact Ks | exact Kz]]].
    split; [rewrite Ks; exact H|].
    split; [| rewrite Ksn, Kb, Kw, Kbb; split; [exact SN | split; [exact B | split; [exact W | exact HB]]]].
    apply G_put_byte; [exact HPBL | destruct s; exact H | rewrite hn_gzindex; apply dcore_gzi; exact D | destruct s; exact SN |].
    destruct s; cbn in *. lia.
  Qed.

  (** the NAME / COMMENT loop *)
  Lemma str_loop_HI : forall f gzh str s beg, HI s -> ds_pending_out s = 0 -> 0 <= beg ->
    match str_loop f gzh str s beg with
    | inl (s2, b2) => HI s2 /\ ds_pending_out s2 = 0 /\ 0 <= b2 /\ ds_status s2 = ds_status s
    | inr s2 => HI s2 /\ cs_avail_out (ds_strm s2) = 0 /\ ds_status s2 = ds_status s
    end.
  Proof.
    induction f as [|f IH]; intros gzh str s beg Hs P0 B0.
    - cbn [str_loop]. split; [exact Hs|]. repeat split; assumption.
    - rewrite ZdDeqEarlyU.str_loop_S. unfold ZdDeqEarlyU.str_room.
      pose proof (HI_pbs s Hs) as (Pb & Pp & Po & Pop).
      destruct (Z.eqb_spec (ds_pending s) (ds_pending_buf_size s)) as [Q | Q]; cbv zeta.
      + destruct (hcrc_HI gzh s beg Hs B0) as (Hh & Hp & Ho & Hst & Hz & _).
        destruct (flush_HI _ Hh) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
        set (x := flush_pending (hcrc_update gzh s beg)) in *.
        destruct (Z.eqb_spec (ds_pending x) 0) as [F0 | F0]; cbn [negb]; cbv iota beta.
        * destruct (pb_HI x (ds_gzindex x + 1) (buf_get str (ds_gzindex x)) Hf (Pf F0) ltac:(rewrite F0, Zf, Hz; lia))
            as (H2 & P2 & S2 & Z2). cbv zeta in H2, P2, S2, Z2.
          destruct (buf_get str (ds_gzindex x) =? 0).
          -- split; [exact H2|]. split; [exact P2|]. split; [lia | congruence].
          -- pose proof (IH gzh str _ 0 H2 P2 ltac:(lia)) as R.
             destruct (str_loop f gzh str _ 0) as [[s3 b3] | s3].
             ++ destruct R as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact R2|]. split; [exact R3 | congruence].
             ++ destruct R as (R1 & R2 & R3). split; [exact R1|]. split; [exact R2 | congruence].
        * assert (SL : ds_strm (set_last_flush x (-1)) = ds_strm x /\ ds_status (set_last_flush x (-1)) = ds_status x)
            by (destruct x; split; reflexivity).
          destruct SL as (SL1 & SL2).
          split; [apply lf_HI; exact Hf|]. rewrite SL1, SL2. split; [| congruence].
          destruct (Z.eq_dec (cs_avail_out (ds_strm x)) 0) as [E|E]; [exact E|].
          exfalso. exact (F0 (proj1 (Af E))).
      + destruct (pb_HI s (ds_gzindex s + 1) (buf_get str (ds_gzindex s)) Hs P0 ltac:(lia)) as (H2 & P2 & S2 & Z2).
        cbv zeta in H2, P2, S2, Z2.
        destruct (buf_get str (ds_gzindex s) =? 0).
        * split; [exact H2|]. split; [exact P2|]. split; [lia | congruence].
        * pose proof (IH gzh str _ beg H2 P2 B0) as R.
          destruct (str_loop f gzh str _ beg) as [[s3 b3] | s3].
          -- destruct R as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact R2|]. split; [exact R3 | congruence].
          -- destruct R as (R1 & R2 & R3). split; [exact R1|]. split; [exact R2 | congruence].
  Qed.

  (** the EXTRA copy loop *)
  Lemma extra_loop_HI : forall f gzh s beg lft, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    HI s -> ds_pending_out s = 0 -> 0 <= beg -> 0 <= lft < 2 ^ 32 ->
    ds_pending s + lft < ds_pending_buf_size s + Z.of_nat f * ds_pending_buf_size s ->
    match extra_loop f gzh s beg lft with
    | inl (s1, beg1, lft1) => HI s1 /\ ds_pending_out s1 = 0 /\ 0 <= beg1 /\ 0 <= lft1
                              /\ ds_pending s1 + lft1 <= ds_pending_buf_size s1 /\ ds_status s1 = ds_status s
    | inr s1 => HI s1 /\ cs_avail_out (ds_strm s1) = 0 /\ ds_status s1 = ds_status s
    end.
  Proof.
    induction f as [|f IH]; intros gzh s beg lft BY Hs P0 B0 L Q.
    - cbn [extra_loop]. pose proof (HI_pbs s Hs) as (Pb & Pp & _). cbn [Z.of_nat] in Q.
      split; [exact Hs|]. repeat split; try assumption; lia.
    - rewrite ZdDeqEarlyU.extra_loop_S.
      pose proof (HI_pbs s Hs) as (Pb & Pp & Po & Pop).
      destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [LT | GE]; cbv zeta.
      + rewrite (wrap32_id (ds_pending_buf_size s - ds_pending s)) by lia.
        rewrite (wrap32_id (lft - (ds_pending_buf_size s - ds_pending s))) by lia.
        destruct (ex_fill_HI gzh s beg BY Hs P0 B0) as (Hx & Px & Ppx). cbv zeta in Hx, Px, Ppx.
        pose proof (ex_fill_keep gzh s beg (ds_pending_buf_size s - ds_pending s)) as (Kst & _ & _ & _ & _ & _ & Kz & _).
        cbv zeta in Kst, Kz.
        set (x0 := ZdDeqEarlyU.ex_fill gzh s beg (ds_pending_buf_size s - ds_pending s)) in *.
        destruct (flush_HI x0 Hx) as (Hf & Af & Pf & Sf & Zf). cbv zeta in Hf, Af, Pf, Sf, Zf.
        destruct (Z.eqb_spec (ds_pending (flush_pending x0)) 0) as [F0 | F0]; cbn [negb].
        * rewrite Nat2Z.inj_succ in Q.
          pose proof (IH gzh (flush_pending x0) 0 (lft - (ds_pending_buf_size s - ds_pending s)) BY Hf (Pf F0)
                        ltac:(lia) ltac:(lia) ltac:(rewrite F0, Zf, Kz; nia)) as R.
          destruct (extra_loop f gzh (flush_pending x0) 0 _) as [[[s1 b1] l1] | s1].
          -- destruct R as (R1 & R2 & R3 & R4 & R5 & R6). split; [exact R1|].
             repeat split; try assumption; congruence.
          -- destruct R as (R1 & R2 & R3). split; [exact R1|]. split; [exact R2 | congruence].
        * assert (SL : forall t, ds_strm (set_last_flush t (-1)) = ds_strm t /\ ds_status (set_last_flush t (-1)) = ds_status t)
            by (intros []; split; reflexivity).
          destruct (SL (flush_pending x0)) as (SL1 & SL2).
          split; [apply lf_HI; exact Hf|]. rewrite SL1, SL2.
          split; [| congruence].
          destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending x0))) 0) as [E|E]; [exact E|].
          exfalso. exact (F0 (proj1 (Af E))).
      + split; [exact Hs|]. repeat split; try assumption; lia.
  Qed.
End G3.
