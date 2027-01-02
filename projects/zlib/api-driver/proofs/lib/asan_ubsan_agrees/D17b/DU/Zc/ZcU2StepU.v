(** * DU/Zc/ZcU2StepU: uncompress2's loop, the model side of one pass (unit-d, ZC_U). Machine-free.

    The loop-point invariants of uncompress2's model state, and [u2_step]: from one pass's inflate run (ZcU2LiftU.u2_iter's
    run equation) and the facts the call's contract gives about its result, the next state keeps them.
    - [u2_bk]: the bookkeeping (input |inb|, output room [cap]); after the first pass, len = left = 0.
    - [u2_prime]: the next call is in PRIME_UNDERFLOW's zeros case (the first call: in_pos = 0) or its size case (a used-up
      side the refills cannot give).
    - [u2_mdl]: JST (ZLogUncompress: the state block, wbits 15, head 0, a legal mode) and the carrier CAR.
    - [u2_tk]: the counter: the state block's tick, then the window's at most once.
    - The trips are bounded by [u2M] (INF_STUCK's progress conjunct).
    INF_STUCK (              ) and CAR_INFLATE (pc-inflate's car_inflate) are Section hypotheses.
    INFL_CONSUMED (mmap-port           ,                    ): inflate's statement now posts -4 <= zr_consumed (an
    inflatePrime'd stream steps back), so the pass takes 0 <= zr_consumed from the model instead: [u2_mdl] carries
    InflateInvCall.UI (uncompress2 never primes), and UI_INFLATE (UI kept, 0 <= zr_consumed; InflateCall.inflate_p_post
    on the model) and UI_INIT2 (inflateInit2's state is UI) are named facts in CAR_INFLATE's pattern. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* CAR: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvCall.   (* UI: qualified *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsFacts12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiRepU.   (* srep_inf_h, for srep_zrng: qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** car_inflate (InflateCarInflate, pc-inflate       ) at ivar_16 over ZcU2StuckU's lia-neutral zcall_ok: a named
    hypothesis until the carrier window lays car_inflate *)
Definition CAR_INFLATE : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s -> InflateCarDef.CAR (fst (fst x)).

(** INFL_CONSUMED: an inflate call from a never-primed state (InflateInvCall.UI) keeps UI and does not step back
    (InflateCall.inflate_p_post: UI kept, IPOST's zret_ok 0 <= zr_consumed); CAR_INFLATE's shape, a named hypothesis
    until the carrier kit discharges it *)
Definition UI_INFLATE : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s -> InflateInvCall.UI s ->
    InflateInvCall.UI (fst (fst x)) /\ 0 <= zr_consumed (snd (fst x)).

(** INFL_CONSUMED: inflateInit2_'s fresh state at ivar_16 is UI (no bits held); CAR_INIT2's shape *)
Definition UI_INIT2 : Prop :=
  forall (St : Type) (hooks : zhooks St) (zc : ZCall) (wb : Z) (st : St) (s : inflate_state) (r : ZRet) (st' : St),
    Inflate.inflateInit2_m ivar_16 hooks zc wb st = Prog.MRet ((Some s, r), st') -> InflateInvCall.UI s.

(** the output so far, oldest first *)
Definition u2_out (x : u2st) : list Z := List.rev_append (u2_out_rev x) [].

Lemma u2_out_mk : forall s z l lf ip ai ao (o : list Z) e x,
  u2_out (mkU2 s z l lf ip ai ao (List.rev_append o (u2_out_rev x)) e) = u2_out x ++ o.
Proof.
  intros. unfold u2_out. cbn [u2_out_rev]. rewrite !rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma u2_out_next : forall x r, u2_out (ZcU2LiftU.u2_next x r) = u2_out x ++ zr_output (snd r).
Proof. intros x r. unfold ZcU2LiftU.u2_next. apply u2_out_mk. Qed.

(** the measure: input not yet consumed plus output room not yet used *)
Definition u2M (x : u2st) : Z := u2_avail_in x + u2_len x + u2_avail_out x + u2_left x.

(** the z_stream's counters in range (zsrep's range conjunct; a call's zcall_ok needs them) *)
Definition zrng (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Lemma ticks1 : forall t, 0 <= t -> t + 1 < 2^32 -> ZLiftFacts.ticks 1 t = t + 1.
Proof.
  intros t H1 H2. cbn [ZLiftFacts.ticks]. unfold m32, ones32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section Step.
  Hypothesis STUCK : ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : CAR_INFLATE.
  Hypothesis UIINF : UI_INFLATE.
  Variables (inb : list Z) (cap t0 : Z) (b0 : N).
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : zlength inb + 4 < 2^31.
  (* zlib 1.4 (      ,           ): [cap] may be 0. 1.4's uncompress2_z has no       byte: with *destLen = 0 it runs
     inflate with no room, so the output capacity is destLen itself (the 1.3.1 text had 0 < cap: its capacity was 1
     on that path). A weaker premise; no lemma of this Section used the strict bound. *)
  Hypothesis H_CAP : 0 <= cap < 2^31.
  Hypothesis H_T0 : 0 <= t0 /\ t0 + 5 < 2^31.

  (** ** The invariants at a loop point *)
  Definition u2_bk (x : u2st) : Prop :=
    0 <= u2_in_pos x /\ 0 <= u2_avail_in x /\ 0 <= u2_len x /\ u2_in_pos x + u2_avail_in x + u2_len x = zlength inb
    /\ 0 <= u2_avail_out x /\ 0 <= u2_left x /\ zlength (u2_out x) + u2_avail_out x + u2_left x = cap
    /\ (u2_avail_out x = 0 \/ u2_left x = 0) /\ (u2_avail_in x = 0 \/ u2_len x = 0)
    /\ Forall (fun b => 0 <= b < 256) (u2_out x).
  Definition u2_prime (x : u2st) : Prop :=
    u2_in_pos x = 0 \/ (u2_avail_in x = 0 /\ u2_len x = 0) \/ (u2_avail_out x = 0 /\ u2_left x = 0).
  Definition u2_mdl (x : u2st) : Prop :=
    ZLogUncompress.JST b0 (u2_s x) /\ InflateCarDef.CAR (u2_s x) /\ InflateInvCall.UI (u2_s x).
  (** [n] is the D-state's counter *)
  Definition u2_tk (x : u2st) (n : Z) : Prop :=
    t0 + 1 <= n <= t0 + 2 /\ (is_window_blk (u2_s x) = None -> n = t0 + 1).

  (** ** The refills *)
  (** both refills take the side's whole rest, so nothing is left for later ones *)
  Lemma u2_refill : forall x, u2_bk x ->
    ZcU2LiftU.u2_ai x = zlength inb - u2_in_pos x /\ ZcU2LiftU.u2_ao x = cap - zlength (u2_out x)
    /\ ZcU2LiftU.u2_ln x = 0 /\ ZcU2LiftU.u2_lf x = 0 /\ 0 <= ZcU2LiftU.u2_ai x < 2^31 /\ 0 <= ZcU2LiftU.u2_ao x < 2^31.
  Proof.
    intros x (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    assert (ZO : 0 <= zlength (u2_out x)) by (unfold zlength; lia).
    assert (AI : ZcU2LiftU.u2_ai x = zlength inb - u2_in_pos x /\ ZcU2LiftU.u2_ln x = 0).
    { unfold ZcU2LiftU.u2_ln, ZcU2LiftU.u2_ai. destruct (u2_avail_in x =? 0) eqn:EI; cbv iota.
      - apply Z.eqb_eq in EI. destruct (U2_MAX <? u2_len x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold U2_MAX in LT. lia.
        + rewrite wrap32_id by lia. replace (u2_len x - u2_len x) with 0 by ring. split; [lia| reflexivity].
      - apply Z.eqb_neq in EI. destruct B9 as [B9|B9]; [contradiction| split; lia]. }
    assert (AO : ZcU2LiftU.u2_ao x = cap - zlength (u2_out x) /\ ZcU2LiftU.u2_lf x = 0).
    { unfold ZcU2LiftU.u2_lf, ZcU2LiftU.u2_ao. destruct (u2_avail_out x =? 0) eqn:EO; cbv iota.
      - apply Z.eqb_eq in EO. destruct (U2_MAX <? u2_left x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold U2_MAX in LT. lia.
        + rewrite wrap32_id by lia. replace (u2_left x - u2_left x) with 0 by ring. split; [lia| reflexivity].
      - apply Z.eqb_neq in EO. destruct B8 as [B8|B8]; [contradiction| split; lia]. }
    destruct AI as [AI LN]. destruct AO as [AO LF]. rewrite AI, AO, LN, LF. repeat split; lia.
  Qed.

  (** the refill values when a cursor is non-zero, and when it is empty *)
  Lemma u2_ao_nz : forall x, u2_avail_out x <> 0 -> ZcU2LiftU.u2_ao x = u2_avail_out x /\ ZcU2LiftU.u2_lf x = u2_left x.
  Proof. intros x H. unfold ZcU2LiftU.u2_ao, ZcU2LiftU.u2_lf. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma u2_ai_nz : forall x, u2_avail_in x <> 0 -> ZcU2LiftU.u2_ai x = u2_avail_in x /\ ZcU2LiftU.u2_ln x = u2_len x.
  Proof. intros x H. unfold ZcU2LiftU.u2_ai, ZcU2LiftU.u2_ln. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma u2_ao_z : forall x, u2_bk x -> u2_avail_out x = 0 -> ZcU2LiftU.u2_ao x = u2_left x.
  Proof. intros x BK H. destruct (u2_refill x BK) as (_ & AO & _). pose proof BK as (_ & _ & _ & _ & _ & _ & B7 & _). lia. Qed.

  Lemma u2_ai_z : forall x, u2_bk x -> u2_avail_in x = 0 -> ZcU2LiftU.u2_ai x = u2_len x.
  Proof. intros x BK H. destruct (u2_refill x BK) as (AI & _). pose proof BK as (_ & _ & _ & B4 & _). lia. Qed.

  (** the call's input is the source from in_pos on *)
  Lemma u2_input : forall x, u2_bk x ->
    zc_input (ZcU2LiftU.u2_zc inb x) = zskipn (u2_in_pos x) inb
    /\ zlength (zc_input (ZcU2LiftU.u2_zc inb x)) = ZcU2LiftU.u2_ai x.
  Proof.
    intros x BK. destruct (u2_refill x BK) as (AI & _). pose proof BK as (B1 & B2 & B3 & B4 & _).
    unfold ZcU2LiftU.u2_zc. cbn [zc_input]. rewrite AI. unfold zfirstn, zskipn.
    rewrite firstn_all2 by (rewrite length_skipn; unfold zlength in *; lia).
    split; [reflexivity|]. unfold zlength. rewrite length_skipn. unfold zlength in B4. lia.
  Qed.

  (** the call's zcall_ok and padded bound *)
  Lemma u2_zcall : forall x, u2_bk x -> zrng (u2_z x) ->
    ZcU2StuckU.u2_zcall_ok (ZcU2LiftU.u2_zc inb x) /\ zlength (zc_input (ZcU2LiftU.u2_zc inb x)) + 4 < 2 ^ 32.
  Proof.
    intros x BK ZR. destruct (u2_refill x BK) as (AI & AO & _ & _ & AIR & AOR). destruct (u2_input x BK) as (EI & LI).
    pose proof BK as (B1 & _).
    split; [| rewrite LI; lia].
    unfold ZcU2StuckU.u2_zcall_ok. rewrite LI. unfold ZcU2LiftU.u2_zc. cbn [zc_input zc_avail_out zc_strm].
    destruct ZR as (Z1 & Z2 & Z3 & Z4).
    split; [apply ZLogCompress.bytes_zfirstn_zskipn; exact H_INB|]. split; [lia|]. split; [lia|]. auto.
  Qed.

  (** ** One pass *)
  (** The counter part is under Z_OK: after a denied window grant (rc Z_MEM_ERROR) the window is still none while the
      counter has moved; the loop then exits. *)
  Theorem u2_step : forall x (t sc : Z) (cf : list Z) (a1 : (inflate_state * ZRet) * gz_header) (g1 : zghost),
    u2_bk x -> u2_mdl x -> u2_tk x t -> zrng (u2_z x) ->
    ZcU2LiftU.u2_m1 inb x (hooksD req_zc G0) (mkG t sc cf []) = Prog.MRet (a1, g1) ->
    zr_consumed (snd (fst a1)) <= ZcU2LiftU.u2_ai x -> zlength (zr_output (snd (fst a1))) <= ZcU2LiftU.u2_ao x ->
    Forall (fun b => 0 <= b < 256) (zr_output (snd (fst a1))) ->
    u2_bk (ZcU2LiftU.u2_next x (fst a1)) /\ u2_mdl (ZcU2LiftU.u2_next x (fst a1)) /\ t <= zg_tick g1 <= t0 + 2
    /\ (u2_err (ZcU2LiftU.u2_next x (fst a1)) = Z_OK ->
        u2_tk (ZcU2LiftU.u2_next x (fst a1)) (zg_tick g1) /\ u2_prime (ZcU2LiftU.u2_next x (fst a1))
        /\ u2M (ZcU2LiftU.u2_next x (fst a1)) < u2M x).
  Proof.
    intros x t sc cf a1 g1 BK (J & CR & UI0) (TK1 & TK2) ZR E1 CONSH OLEN OBY.
    remember (zg_tick g1) as n1 eqn:EN.
    destruct (u2_refill x BK) as (AI & AO & LN & LF & AIR & AOR). destruct (u2_input x BK) as (_ & LI).
    destruct (u2_zcall x BK ZR) as (ZOK & ZB).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    assert (ZO : 0 <= zlength (u2_out x)) by (unfold zlength; lia).
    (* the run of inflate_h0: JST and the window / counter step *)
    destruct (ZLogUncompress.inflate_h0_post t sc cf (u2_s x) (ZcU2LiftU.u2_zc inb x) Z_NO_FLUSH 0 [] b0 J)
      as (s' & zr & i' & L' & EH & J' & WP).
    assert (EH1 : inflate_h0 ivar_16 (hooksD req_zc G0) (u2_s x) (ZcU2LiftU.u2_zc inb x) Z_NO_FLUSH (ZLogCompress.gh t sc cf 0 [])
                  = Prog.MRet (fst a1, g1)).
    { unfold inflate_h0. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
    rewrite EH1 in EH. injection EH as EA EG.
    (* the carrier *)
    pose proof (CARI _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftU.u2_zc inb x) Z_NO_FLUSH gz_header_zero (mkG t sc cf []) a1 g1
                  ZOK ZB E1 CR) as CR'.
    destruct (UIINF _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftU.u2_zc inb x) Z_NO_FLUSH gz_header_zero (mkG t sc cf []) a1 g1
                ZOK ZB E1 CR UI0) as (UI' & C0).
    assert (CONS : 0 <= zr_consumed (snd (fst a1)) <= ZcU2LiftU.u2_ai x) by (split; [exact C0 | exact CONSH]).
    clear C0 CONSH.
    destruct a1 as [[s1 zr1] hd1]. cbn [fst snd] in *. injection EA as -> ->.
    set (c := zr_consumed zr) in *. set (o := zlength (zr_output zr)) in *.
    assert (OZ : 0 <= o) by (subst o; unfold zlength; lia).
    unfold ZcU2LiftU.u2_next. cbn [fst snd u2_s u2_in_pos u2_avail_in u2_len u2_avail_out u2_left u2_err].
    rewrite LN, LF. rewrite (wrap32_id (ZcU2LiftU.u2_ai x - c)) by lia. rewrite (wrap32_id (ZcU2LiftU.u2_ao x - o)) by lia.
    (* the counter *)
    assert (TKS : t <= n1 <= t0 + 2 /\
                  (zr_rc zr = Z_OK -> t0 + 1 <= n1 <= t0 + 2 /\ (is_window_blk s' = None -> n1 = t0 + 1))).
    { subst n1. rewrite EG. unfold ZLogCompress.gh. cbn [zg_tick]. unfold ZLogCompress.tk.
      destruct WP as [(-> & -> & W)|(W0 & -> & -> & W & WR)].
      - cbn [ZLiftFacts.ticks]. split; [lia|]. intros _. split; [lia|]. intros N. apply TK2. rewrite <- W. exact N.
      - rewrite ticks1 by lia. pose proof (TK2 W0) as T1. split; [lia|]. intros EOK. split; [lia|]. intros N.
        exfalso. rewrite N in W. destruct (ZLogCompress.gr t sc cf 0) as [[b g]|] eqn:G; cbn [option_map] in W;
          [discriminate W|]. rewrite (WR eq_refl) in EOK. discriminate EOK. }
    destruct TKS as (TKA & TKB).
    split.
    { (* the bookkeeping *)
      unfold u2_bk. cbn [u2_in_pos u2_avail_in u2_len u2_avail_out u2_left]. rewrite u2_out_mk.
      assert (ZA : zlength (u2_out x ++ zr_output zr) = zlength (u2_out x) + o) by (subst o; unfold zlength; rewrite length_app; lia).
      rewrite ZA. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))); try lia.
      apply Forall_app. split; [exact B10| exact OBY]. }
    split; [split; [exact J'| split; [exact CR'| exact UI']]|].
    split; [exact TKA|].
    intros EOK. cbn [u2_err] in EOK.
    destruct (STUCK _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftU.u2_zc inb x) gz_header_zero (mkG t sc cf []) ((s', zr), hd1) g1
                ZOK ZB CR UI0 E1 EOK) as [ST PG].
    cbn [fst snd] in ST, PG. rewrite LI in ST. unfold ZcU2LiftU.u2_zc in ST. cbn [zc_avail_out] in ST. fold o in ST.
    split; [exact (TKB EOK)|].
    split.
    - unfold u2_prime. cbn [u2_in_pos u2_avail_in u2_len u2_avail_out u2_left]. destruct ST as [ST|ST]; [right; left| right; right]; lia.
    - unfold u2M. cbn [u2_avail_in u2_len u2_avail_out u2_left].
      assert (PG' : 0 < c \/ 0 < o).
      { destruct PG as [PG|PG]; [left; exact PG| right]. subst o. destruct (zr_output zr); [contradiction| unfold zlength; cbn; lia]. }
      lia.
  Qed.

  (** ** The state the loop starts from (uncompress2_hm's x0) *)
  Lemma u2_init : forall s z, ZLogUncompress.JST b0 s -> InflateCarDef.CAR s -> InflateInvCall.UI s ->
    is_window_blk s = None ->
    let x0 := mkU2 s z (zlength inb) cap 0 0 0 [] Z_OK in
    u2_bk x0 /\ u2_prime x0 /\ u2_mdl x0 /\ u2_tk x0 (t0 + 1) /\ u2M x0 = zlength inb + cap.
  Proof.
    intros s z J CR UI0 W x0. subst x0. unfold u2_bk, u2_prime, u2_mdl, u2_tk, u2M, u2_out.
    cbn [u2_s u2_in_pos u2_avail_in u2_len u2_avail_out u2_left u2_out_rev List.rev_append].
    assert (LI : 0 <= zlength inb) by (unfold zlength; lia).
    split; [| split; [left; reflexivity| split; [split; [exact J| split; [exact CR| exact UI0]]|
                                                 split; [split; [lia| intros _; reflexivity]| ring]]]].
    change (zlength (@nil Z)) with 0. repeat split; try lia; auto.
  Qed.
End Step.

(** the z_stream's counters, from its representation (zsrep's range conjunct): u2_step's [zrng] premise *)
Lemma srep_zrng : forall hk m L HA pv z s, ZiRepU.srep_inf_h hk m L HA pv z s -> zrng z.
Proof.
  intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R1 & R2 & R3 & R4 & _). unfold zrng. auto.
Qed.
