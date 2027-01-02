(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel
  ubsan_halts.ZlibSpec.zmodel.InflateInvW ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqLoop
  Core.ZlibSpec.zmodel.InflateIeqApi ubsan_halts.ZlibSpec.zmodel.Deflate ubsan_halts.ZlibSpec.zmodel.DeflateInvKeep
  Core.ZlibSpec.zmodel.BoundArith ubsan_halts.ZlibSpec.zmodel.HarnessKit Core.ZlibSpec.zmodel.HarnessSmall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.HarnessSmallStages
  Core.ZlibSpec.zmodel.HarnessSmallFacts Core.ZlibSpec.zmodel.HarnessSmallInfl.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition hq (o1 o2 : horacle) : Prop := forall k, ho_fail o1 k = ho_fail o2 k.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma hq_hgrant : forall o1 o2 k, hq o1 o2 -> hgrant o2 k = hgrant o1 k.
Proof. intros o1 o2 k H. unfold hgrant. rewrite (H k). reflexivity. Qed.
(* [comment removed for export] *)

Definition hrel {A B} (R : A -> B -> Prop) (m1 : SM hst A) (m2 : SM hst B) : Prop :=
  forall o1 o2 n log bad, hq o1 o2 ->
  exists a b n' log' bad',
    m1 (mkHS o1 n log bad) = MRet (a, mkHS o1 n' log' bad')
    /\ m2 (mkHS o2 n log bad) = MRet (b, mkHS o2 n' log' bad') /\ R a b.

Lemma hrel_ret : forall {A B} (R : A -> B -> Prop) (a : A) (b : B), R a b -> hrel R (sret a) (sret b).
Proof. intros A B R a b H o1 o2 n log bad _. exists a, b, n, log, bad. split; [reflexivity|]. split; [reflexivity | exact H]. Qed.

Lemma hrel_bind : forall {A B C D} (Q : A -> B -> Prop) (R : C -> D -> Prop)
    (m1 : SM hst A) (m2 : SM hst B) (f1 : A -> SM hst C) (f2 : B -> SM hst D),
  hrel Q m1 m2 -> (forall a b, Q a b -> hrel R (f1 a) (f2 b)) -> hrel R (sbind m1 f1) (sbind m2 f2).
Proof.
  intros A B C D Q R m1 m2 f1 f2 Hm Hf o1 o2 n log bad HQ.
  destruct (Hm o1 o2 n log bad HQ) as (a & b & n' & log' & bad' & E1 & E2 & Hab).
  destruct (Hf a b Hab o1 o2 n' log' bad' HQ) as (c & d & n'' & log'' & bad'' & F1 & F2 & Hcd).
  exists c, d, n'', log'', bad''. unfold sbind. rewrite E1, E2. cbn [mbind fst snd]. rewrite F1, F2.
  split; [reflexivity|]. split; [reflexivity | exact Hcd].
Qed.

Lemma hrel_mono : forall {A B} (R R' : A -> B -> Prop) (m1 : SM hst A) (m2 : SM hst B),
  (forall a b, R a b -> R' a b) -> hrel R m1 m2 -> hrel R' m1 m2.
Proof.
  intros A B R R' m1 m2 HR H o1 o2 n log bad HQ.
  destruct (H o1 o2 n log bad HQ) as (a & b & n' & log' & bad' & E1 & E2 & Hab).
  exists a, b, n', log', bad'. split; [exact E1|]. split; [exact E2 | apply HR; exact Hab].
Qed.

(* [comment removed for export] *)
Definition AQ (r1 r2 : option (blk * (Z -> Z))) : Prop :=
  match r1, r2 with
  | Some (b1, _), Some (b2, _) => b2 = b1
  | None, None => True
  | _, _ => False
  end.

Lemma hrel_zalloc : forall items size, hrel AQ (zalloc hz_hooks items size) (zalloc hz_hooks items size).
Proof.
  intros items size o1 o2 n log bad HQ. rewrite !zalloc_hz. rewrite (hq_hgrant o1 o2 n HQ).
  destruct (hgrant o1 n) as [k|]; eexists _, _, _, _, _; (split; [reflexivity|]); (split; [reflexivity|]); cbn; reflexivity || exact I.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Ltac uw_len ALn := rewrite !arr_len_blit; exact ALn.
Ltac uw_wdw := unfold WDW; cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window]; rewrite !arr_len_blit;
               repeat match goal with |- _ /\ _ => split end; first [assumption | lia | (right; assumption) | idtac].

(* [comment removed for export] *)
Lemma UWK_pure : forall src e copy so (h : hst), exists v, forall h' : hst, UWK src e copy so h' = MRet (v, h').
Proof.
  intros src e copy so h. unfold UWK, UWbody.
  destruct so as [s|]; [| eexists; intros h'; reflexivity].
  set (s0 := if is_wsize s =? 0 then UWnorm s else s). clearbody s0.
  destruct (is_wsize s0 <=? copy); [eexists; intros h'; reflexivity|].
  cbv zeta. destruct (negb _); [eexists; intros h'; reflexivity|].
  eexists; intros h'; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma UWK_hrel : forall (R : option inflate_state -> option inflate_state -> Prop) src e copy a b,
  srel R (UWK (St := hst) src e copy a) (UWK src e copy b) -> hrel R (UWK src e copy a) (UWK src e copy b).
Proof.
  intros R src e copy a b H o1 o2 n log bad _.
  destruct (UWK_pure src e copy a (mkHS o1 n log bad)) as [va Ea].
  destruct (UWK_pure src e copy b (mkHS o1 n log bad)) as [vb Eb].
  specialize (H (mkHS o1 n log bad)). unfold st_rel in H. rewrite (Ea (mkHS o1 n log bad)), (Eb (mkHS o1 n log bad)) in H. cbn in H.
  exists va, vb, n, log, bad. split; [apply Ea|]. split; [apply Eb | exact (proj1 H)].
Qed.

Lemma updatewindow_cong2 : forall g s1 s2 src e copy,
  SEQX g s1 s2 -> 0 <= copy ->
  hrel (fun o1 o2 => match o1, o2 with
                     | Some a, Some b => SEQX g a b /\ is_mode a = is_mode s1 /\ is_wrap a = is_wrap s1 /\ is_flags a = is_flags s1
                     | None, None => True
                     | _, _ => False
                     end)
       (updatewindow hz_hooks s1 src e copy) (updatewindow hz_hooks s2 src e copy).
Proof.
  intros g s1 s2 src e copy SQ Hc. rewrite !(updatewindow_eq hz_hooks).
  eapply hrel_bind with (Q := fun o1 o2 => match o1, o2 with
                     | Some a, Some b => SEQX g a b /\ (exists wb, is_window_blk a = Some wb) /\ is_mode a = is_mode s1 /\ is_wrap a = is_wrap s1
                                         /\ is_flags a = is_flags s1
                     | None, None => True
                     | _, _ => False
                     end).
  - unfold UWalloc.
    replace (is_window_blk s2) with (is_window_blk s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    replace (is_wbits s2) with (is_wbits s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    destruct (is_window_blk s1) as [wb|] eqn:Ewb.
    + apply hrel_ret. split; [exact SQ|]. split; [exists wb; exact Ewb|]. repeat split; reflexivity.
    + eapply hrel_bind; [apply hrel_zalloc|]. intros r r' Hr. apply hrel_ret.
      destruct r as [[bk gi]|], r' as [[bk' gi']|]; cbn [AQ] in Hr; [subst bk' | contradiction | contradiction | exact I].
      pose proof SQ as SQ0. dstate1 s1. dstate2 s2. seq_open_keep SQ. cbn [is_window_blk is_wbits is_mode is_wrap] in *. subst f_window_blk.
      pose proof WW as WW0. unfold WDW in WW. proj_cbn_in WW. destruct WW as (Hwb & Hsane & Hwh & Hwn & Hdisc & HWS & HL1).
      wred0. split; [| split; [eexists; reflexivity | repeat split; reflexivity]]. weq_auto.
      all: first [ solve [intros i Hi; reflexivity]
                 | solve [intros i Hi; exfalso; lia]
                 | solve [unfold iarr_u8_of; rewrite !arr_len_init; reflexivity]
                 | (unfold WDW; cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window];
                    unfold iarr_u8_of; rewrite arr_len_init, (shl32_wbits23 f_wbits Hwb);
                    repeat match goal with |- _ /\ _ => split end; first [assumption | lia | (left; assumption) | idtac]) ].
  - intros [a|] [b|] Ho; try contradiction.
    + destruct Ho as (SQ' & [wb Hwb] & Em & Ew & Ef). rewrite <- Em, <- Ew, <- Ef.
      eapply hrel_mono; [| apply UWK_hrel; apply (uw_K g a b src e copy wb SQ' Hc Hwb)].
      intros [a'|] [b'|] H; cbn [UWR] in H; try contradiction. destruct H as (A & _ & B & C & D).
      split; [exact A | split; [exact B | split; [exact C | exact D]]].
    + apply hrel_ret. exact I.
Qed.

Section Leave2.
  Variable flush : Z.

  Ltac lvred := cbn [RESTORE w_s w_c w_r cdt
       icset_next_out icset_avail_out icset_next_in icset_avail_in icset_total_in icset_total_out icset_adler icset_data_type
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       iset_hold iset_bits iset_total iset_check iset_mode
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  Ltac zret_tac := unfold zret_dteq, zret_of_icall, zstrm_of_icall;
                   cbn [zr_rc zr_consumed zr_output zr_strm zs_total_in zs_total_out zs_adler zs_msg
                        ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
                   repeat split; reflexivity.

  Lemma inf_leave_cong2 : forall s1 s2 c d r,
    SEQX (chk_guard s1 r) s1 s2 ->
    hrel RZS (inf_leave hz_hooks flush (mkW s1 c r)) (inf_leave hz_hooks flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r SQ. dstate1 s1. dstate2 s2. dcall c. dregs r. pose proof SQ as SQ0. seq_open_keep SQ.
    unfold inf_leave. lvred.
    set (G := chk_guard _ _) in SQ0.
    eapply hrel_bind with (Q := fun o1 o2 => match o1, o2 with
                       | Some a, Some b => SEQX G a b /\ is_mode a = f_mode /\ is_wrap a = f_wrap /\ is_flags a = f_flags
                       | None, None => True
                       | _, _ => False
                       end).
    - lazymatch goal with |- hrel _ (if ?cnd then _ else _) _ => destruct cnd end.
      + eapply hrel_mono; [| apply (updatewindow_cong2 G); [| apply wrap32_range]].
        * intros [a|] [b|] H; [| exact H | exact H | exact H]. cbn [is_mode is_wrap is_flags] in H. exact H.
        * subst G. weq_auto.
      + apply hrel_ret. split; [| repeat split; reflexivity]. subst G. weq_auto.
    - intros [a|] [b|] Ho; try contradiction.
      + clear CK LEN OFS WAS EXT LB DB DYN ALl ALw ALc ALn LL CL CO WIq WW.
        destruct Ho as (SQ & Em & Ew & Ef). dstate1x a. dstate2x b. seq_open_keep SQ. cbn [is_mode is_wrap is_flags] in Em, Ew, Ef.
        subst x_mode x_wrap x_flags.
        lvred.
        destruct (negb (Z.land f_wrap 4 =? 0) && negb (wrap32 (r_out - r_left) =? 0)) eqn:UPD; cbn iota beta.
        * assert (HG : G = true).
          { subst G. apply andb_prop in UPD. destruct UPD as [U1 U2]. unfold chk_guard. cbn [is_wrap ir_out ir_left].
            apply Bool.orb_true_intro. right. apply andb_true_intro. split.
            - destruct (Z.eqb_spec f_wrap 0) as [E|E]; [| reflexivity]. exfalso. rewrite E in U1. discriminate U1.
            - destruct (Z.eqb_spec r_out r_left) as [E|E]; [| reflexivity]. exfalso. rewrite E, Z.sub_diag in U2. discriminate U2. }
          rewrite (CK HG).
          match goal with |- context [UPDATE_CHECK_bytes ?B x_check] =>
            lazymatch B with context [y_window] =>
              match goal with |- context [UPDATE_CHECK_bytes ?A x_check] =>
                lazymatch A with context [x_window] => rewrite (UPDATE_CHECK_flags A B eq_refl) end end end end.
          wred0. apply hrel_ret. split; [zret_tac|]. cbn [fst]. unfold SEQ. subst G. weq_auto.
        * wred0. apply hrel_ret. split; [zret_tac|]. cbn [fst]. unfold SEQ. subst G. weq_auto.
          intros X. apply CK. unfold chk_guard. cbn [is_wrap ir_out ir_left].
          lazymatch goal with |- ?lc || _ = true => replace lc with true by (symmetry; exact X) end. reflexivity.
      + wred0. apply hrel_ret. split; [zret_tac|]. cbn [fst]. unfold SEQ. subst G. weq_auto.
        (* SEQ respec: check live at MEM means a header was read and wrap <> 0, so it was live at the entry *)
        intros X. apply CK. unfold chk_guard. apply Bool.orb_true_intro. left.
        apply live_check_quiet_fw in X; [destruct X as [F W]| right; right; left; reflexivity].
        apply live_check_fw; assumption.
  Qed.
End Leave2.

Theorem inflate_cong2 : forall s1 s2 zc d flush,
  UI s1 -> zcall_ok zc -> WCL s1 -> SEQ s1 s2 ->
  hrel RZS (inflate_m ivar_ref hz_hooks s1 zc flush) (inflate_m ivar_ref hz_hooks s2 (zc_dt zc d) flush).
Proof.
  intros s1 s2 zc d flush U ZC WC SQ.
  assert (EC : inflateStateCheck s2 = inflateStateCheck s1) by (unfold inflateStateCheck; rewrite (SEQ_mode s1 s2 SQ); reflexivity).
  destruct (inflateStateCheck s1) eqn:Hc.
  - unfold inflate_m. rewrite Hc, EC. apply hrel_ret. split; [| exact SQ].
    unfold zret_dteq, zret_of_icall, zstrm_of_icall, icall_of_zcall, zc_dt, zs_with_dt. destruct zc as [inp ao z]. cbn. repeat split; reflexivity.
  - rewrite (inflate_m_W1M ivar_ref hz_hooks s1 zc flush Hc), (inflate_m_W1M ivar_ref hz_hooks s2 (zc_dt zc d) flush EC).
    set (w1 := W1M s1 (icall_of_zcall zc)).
    assert (EW : W1M s2 (icall_of_zcall (zc_dt zc d)) = mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1)).
    { subst w1. unfold W1M, cdt. destruct zc as [inp ao z]. cbn.
      pose proof (s_entryM_fields s1) as (E1 & E2 & _). pose proof (s_entryM_fields s2) as (F1 & F2 & _).
      rewrite E1, E2, F1, F2. destruct SQ as [C _]. unfold icoreq in C.
      replace (is_hold s2) with (is_hold s1) by congruence. replace (is_bits s2) with (is_bits s1) by congruence. reflexivity. }
    rewrite EW.
    pose proof (ui_entry s1 zc U ZC WC) as PI. fold w1 in PI.
    assert (WQ : WEQ w1 (mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1))).
    { subst w1. unfold W1M. cbn [w_c w_r]. apply WEQ_SEQ; [apply SEQ_entryM; exact SQ | reflexivity]. }
    pose proof (I_loop ivar_ref flush _ _ _ _ (zcall_NI zc ZC) (zcall_NO zc ZC) eq_refl _ _ PI WQ) as [EF WQ'].
    destruct (inf_loop ivar_ref flush w1) as [stop wa]. destruct (inf_loop ivar_ref flush (mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1))) as [stop' wb].
    cbn [fst snd] in EF, WQ'. subst stop'.
    destruct wa as [sa ca ra], wb as [sb cb rb]. destruct WQ' as (Ec & Er & SQ'). cbn [w_c w_r w_s] in Ec, Er, SQ'. subst rb. rewrite Ec.
    destruct stop as [|rc].
    + apply (inf_leave_cong2 flush). exact SQ'.
    + apply hrel_ret. split.
      * unfold zret_dteq, zret_of_icall, zstrm_of_icall, cdt. destruct ca. cbn. repeat split; reflexivity.
      * cbn [fst w_s]. unfold SEQ. eapply SEQX_mono; [| exact SQ']. unfold chk_guard. intros ->. reflexivity.
Qed.

(* [comment removed for export] *)
Theorem inflate_p_cong : forall o1 o2 n s1 s2 zc d flush,
  hq o1 o2 -> UI s1 -> zcall_ok zc -> WCL s1 -> SEQ s1 s2 ->
  snd (inflate_p ivar_ref (hans o2 n) s2 (zc_dt zc d) flush) = snd (inflate_p ivar_ref (hans o1 n) s1 zc flush)
  /\ RZS (fst (inflate_p ivar_ref (hans o1 n) s1 zc flush)) (fst (inflate_p ivar_ref (hans o2 n) s2 (zc_dt zc d) flush)).
Proof.
  intros o1 o2 n s1 s2 zc d flush HQ U ZC WC SQ.
  destruct (inflate_cong2 s1 s2 zc d flush U ZC WC SQ o1 o2 n [] false HQ) as (a & b & n' & log' & bad' & E1 & E2 & R).
  rewrite inflate_hz in E1, E2.
  destruct (inflate_p ivar_ref (hans o1 n) s1 zc flush) as [p1 a1]. destruct (inflate_p ivar_ref (hans o2 n) s2 (zc_dt zc d) flush) as [p2 a2].
  cbn [fst snd]. unfold hstep in E1, E2. rewrite (hq_hgrant o1 o2 n HQ) in E2.
  destruct a1 as [z1|], a2 as [z2|]; injection E1; injection E2; intros; subst; split; try exact R; try reflexivity.
  - congruence.
  - exfalso. lia.
  - exfalso. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma SEQ_ist0 : forall g1 g2 b, SEQ (ist0 g1 b) (ist0 g2 b).
Proof.
  intros g1 g2 b. unfold SEQ, SEQX, icoreq, WDW, ist0.
  cbn -[init_u32 init_u64 init_u16 iarr_u16_of iarr_u32_of swrap32 Z.pow Z.le Z.lt arr_len arr_get arr_make order_a].
  repeat match goal with |- _ /\ _ => split end.
  all: try reflexivity.
  all: try (intros X; discriminate X).
  all: try (unfold iarr_u16_of, iarr_u32_of; rewrite !arr_len_init; reflexivity).
  all: try (intros; exfalso; lia).
  all: try lia.
  all: try (rewrite arr_len_make; lia).
  all: try (left; reflexivity).
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Section LOOP.
  Variable compr : arr.          (* [comment removed for export] *)
  Variable n : Z.                (* [comment removed for export] *)
  Hypothesis Hn : 1 <= n <= 2 ^ 20.
  Hypothesis Hlen : arr_len compr = cb n.
  Hypothesis Hcb : u8a compr.

  Let IIc := II n.

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
  Ltac ilr_close q cq := split; [exact q|]; split; [exact cq|]; split; [reflexivity|]; split; reflexivity.

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
End LOOP.

(* [comment removed for export] *)
(* [comment removed for export] *)
