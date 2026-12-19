(** * R2.ZD2 — one call of the harness session: bounds and progress (pc-inflate, 2026-11-03; R2's D)

    - [call_bounds] / [den_bounds]: for any machine, from pinv at the call's start, inflate_p's and inflate_den's
      result consumes 0 .. |input| bytes and writes at most the room.
    - [zi_bounds]: so does one [zi_step] (gz_look's session call) from a UI handle with wbits 15.
    - [zs_prog]: one slow [zs_step] with a granted window: Z_OK means progress, Z_BUF_ERROR means no input
      (ZD1.slow_call).
    - [zi_prog]: the same for the ref [zi_step], at Z5Sess's INV handles, through step5 (equal results unless the
      slow code is NEED_DICT / MEM / STREAM_ERROR). A denied window answer gives Z_MEM_ERROR. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate HarnessFacts InflateInv InflateInvKit InflateInvLoop InflateInvCall InflateInvApi InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZSem ZTrack ZS2a ZS2Defs ZS2f ZS2m ZS2iH ZS2e ZRun ZRet
  ZB3Null Z5Dead Z5Leave Z5Call Z5Sess ZD1.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac pj :=
  cbn [w_s w_c w_r fst snd
       ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_avail_in icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret wset_r irset_in irset_out irset_ret
       zr_consumed zr_output zr_rc zret_of_icall zc_input zc_avail_out zc_strm] in *.

(** lv_preI keeps RESTORE's call fields the bounds read *)
Lemma lv_preI_c : forall w,
  ic_next_in (snd (lv_preI w)) = ic_next_in (w_c (RESTORE w))
  /\ ic_next_out (snd (lv_preI w)) = ic_next_out (w_c (RESTORE w))
  /\ ic_outbuf (snd (lv_preI w)) = ic_outbuf (w_c (RESTORE w)).
Proof.
  intros w. unfold lv_preI. cbv zeta.
  match goal with |- context [if ?b then (_, _) else (_, _)] => destruct b end; cbv beta iota; pj;
    (split; [reflexivity|]); (split; reflexivity).
Qed.

Section Bounds.
  Variable iv : ivariant.

  (** the result of the loop, by its end *)
  Lemma end_bounds : forall NI NO WN TOT0 (w0 yf : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> LRNGq NI NO WN TOT0 yf ->
    (0 <= ir_next (w_r yf) <= NI /\ 0 <= ir_put (w_r yf) <= NO)
    /\ (0 <= ic_next_in (w_c yf) <= NI /\ 0 <= ic_next_out (w_c yf) <= NO).
  Proof.
    intros NI NO WN TOT0 w0 [s1 c1 r1] HNI HNO LR. apply LRNGq_iff in LR.
    destruct LR as (_ & CI & RI1 & _ & _). unfold CINV, RINV in *. cbn [w_c w_r].
    destruct RI1 as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
    destruct CI as (_ & _ & Cn & Ca & Cna & Co & Coa & Cona & _). lia.
  Qed.

  Theorem call_bounds : forall ans s zc, inflateStateCheck s = false ->
    pinv (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
      (call_start s zc) ->
    let z := snd (fst (inflate_p iv ans s zc NF)) in
    0 <= zr_consumed z <= zlength (zc_input zc) /\ zlength (zr_output z) <= zc_avail_out zc.
  Proof.
    intros ans s zc Cs PI. cbv zeta. pose proof PI as ((HNI & HNO) & _).
    rewrite (ZS2f.inflate_p_unf iv ans s zc NF Cs).
    destruct (loop_answers iv NF _ _ _ _ HNI HNO _ PI) as (m & ym & SN & Hall & Hend).
    pose proof (Hall ym (StepsN_Steps _ _ _ _ _ SN)) as Pym.
    destruct (dispatch_ok iv NF _ _ _ _ HNI HNO ym Pym) as (_ & AP).
    destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite El; cbv beta iota; rewrite Ed in AP.
    - destruct AP as (LRf & _). destruct (end_bounds _ _ _ _ ym yf HNI HNO LRf) as ((B1 & B2) & _).
      destruct (leave_p_res ans NF yf) as [Em | (s' & Es)]; [rewrite Em | rewrite Es].
      + destruct yf as [s1 c1 r1]. unfold RESTORE. cbv zeta. pj. rewrite arr_slice_length. lia.
      + destruct (leave_tail_res NF s' (w_c (RESTORE yf)) (w_r (RESTORE yf))) as (A1 & A2 & _).
        rewrite A1, A2. destruct yf as [s1 c1 r1]. unfold RESTORE. cbv zeta. pj. rewrite arr_slice_length. lia.
    - destruct AP as (LRf & _). destruct (end_bounds _ _ _ _ ym yf HNI HNO LRf) as (_ & (B1 & B2)).
      pj. rewrite arr_slice_length. lia.
  Qed.

  Theorem den_bounds : forall s zc, inflateStateCheck s = false ->
    pinv (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
      (call_start s zc) ->
    let z := snd (inflate_den iv s zc NF) in
    0 <= zr_consumed z <= zlength (zc_input zc) /\ zlength (zr_output z) <= zc_avail_out zc.
  Proof.
    intros s zc Cs PI. cbv zeta. pose proof PI as ((HNI & HNO) & _).
    rewrite (inflate_den_unf5 iv s zc NF Cs).
    destruct (loop_answers iv NF _ _ _ _ HNI HNO _ PI) as (m & ym & SN & Hall & Hend).
    pose proof (Hall ym (StepsN_Steps _ _ _ _ _ SN)) as Pym.
    destruct (dispatch_ok iv NF _ _ _ _ HNI HNO ym Pym) as (_ & AP).
    destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite El; cbv beta iota; rewrite Ed in AP.
    - destruct AP as (LRf & _). destruct (end_bounds _ _ _ _ ym yf HNI HNO LRf) as ((B1 & B2) & _).
      destruct (lv_preI_c yf) as (L1 & L2 & L3).
      destruct (lv_preI yf) as [s' c'] eqn:Ep. cbn [snd] in L1, L2, L3. pj.
      rewrite L1, L2, arr_slice_length. destruct yf as [s1 c1 r1]. unfold RESTORE. cbv zeta. pj. lia.
    - destruct AP as (LRf & _). destruct (end_bounds _ _ _ _ ym yf HNI HNO LRf) as (_ & (B1 & B2)).
      pj. rewrite arr_slice_length. lia.
  Qed.
End Bounds.

Check 6001%nat.

Lemma UI_chk_false : forall s, UI s -> inflateStateCheck s = false.
Proof.
  intros s ((SR & _) & _). unfold SRNGq in SR. destruct SR as ((M1 & M2) & _). unfold inflateStateCheck.
  destruct (Z.ltb_spec (is_mode s) HEAD) as [X | X]; [exfalso; lia|].
  destruct (Z.ltb_spec SYNC (is_mode s)) as [Y | Y]; [exfalso; lia | reflexivity].
Qed.

Section Call.
Context {ptr : Type}.

Lemma zcall_izc : forall (i : istate ptr) inb ao, izc_ok inb ao = true -> zsok (ii_z i) -> zcall_ok (izc i inb ao).
Proof.
  intros i inb ao Hok ZS. unfold izc_ok in Hok. apply andb_prop in Hok as [Hok H3].
  apply andb_prop in Hok as [H1 H2]. apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; unfold zlength; lia | lia | exact ZS].
Qed.

(** one ref call from a UI handle with wbits 15 *)
Theorem zi_bounds : forall (i : istate ptr) inb ao a i1 used outb rc m,
  UI (ii_x i) -> is_wbits (ii_x i) = 15 -> zsok (ii_z i) -> 0 <= ao ->
  zi_step i inb ao a = (i1, used, outb, rc, m) -> 0 <= used <= zlength inb /\ zlength outb <= ao.
Proof.
  intros i inb ao a i1 used outb rc m U Wb ZS Hao E.
  unfold zi_step in E. destruct (izc_ok inb ao) eqn:Hok; cbn [negb] in E.
  2: { injection E as _ <- <- _ _. unfold zlength. cbn [length Z.of_nat]. split; [split; lia | lia]. }
  pose proof (zcall_izc i inb ao Hok ZS) as ZC.
  assert (WC : WCL (ii_x i)) by (intros X; rewrite Wb in X; discriminate X).
  pose proof (ui_entry (ii_x i) (izc i inb ao) U ZC WC) as PI. rewrite <- cs_W1M in PI.
  pose proof (UI_chk_false (ii_x i) U) as Cs.
  assert (Hlen : zlength (zc_input (izc i inb ao)) = zlength inb) by (unfold izc; cbn [zc_input]; apply zlen_map).
  assert (Hav : zc_avail_out (izc i inb ao) = ao) by reflexivity.
  cbv zeta in E.
  destruct (ii_w i) as [w|]; [| destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH)) as [n|];
                                [destruct a as [[pw jw]|] |]];
    unfold ifin in E;
    first [ (destruct (fst (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH)) as [s' zr] eqn:Ef;
             injection E as _ <- <- _ _;
             pose proof (call_bounds ivar_ref None (ii_x i) (izc i inb ao) Cs PI) as B)
          | (destruct (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) Z_NO_FLUSH))
               as [s' zr] eqn:Ef;
             injection E as _ <- <- _ _;
             pose proof (call_bounds ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) Cs PI) as B)
          | (destruct (inflate_den ivar_ref (ii_x i) (izc i inb ao) Z_NO_FLUSH) as [s' zr] eqn:Ef;
             injection E as _ <- <- _ _;
             pose proof (den_bounds ivar_ref (ii_x i) (izc i inb ao) Cs PI) as B) ];
    cbv zeta in B; rewrite Ef in B; cbn [snd] in B; rewrite Hlen, Hav in B; exact B.
Qed.

Check 6002%nat.

(** one slow call with a granted window *)
Theorem zs_prog : forall (is : istate ptr) inb ao pw jw is1 used outb rc m,
  SIz (ii_x is) -> zsok (ii_z is) -> 0 < ao ->
  zs_step is inb ao (Some (pw, jw)) = (is1, used, outb, rc, m) ->
  (rc = Z_OK -> 0 < used \/ 0 < zlength outb) /\ (rc = Z_BUF_ERROR -> inb = []).
Proof.
  intros is inb ao pw jw is1 used outb rc m SIs ZS Hao E.
  unfold zs_step in E. destruct (izc_ok inb ao) eqn:Hok; cbn [negb] in E.
  2: { injection E as _ <- <- <- _. split; intros X; exfalso; cbv in X; discriminate X. }
  pose proof (zcall_izc is inb ao Hok ZS) as ZC.
  assert (Hav : 0 < zc_avail_out (izc is inb ao)) by exact Hao.
  assert (Hin : zc_input (izc is inb ao) = [] -> inb = []) by (unfold izc; cbn [zc_input]; apply map_eq_nil).
  cbv zeta in E.
  destruct (ii_w is) as [w|];
    [| destruct (snd (inflate_p ivar_slow None (ii_x is) (izc is inb ao) Z_NO_FLUSH)) as [n|]];
    unfold ifin in E;
    first [ (destruct (fst (inflate_p ivar_slow None (ii_x is) (izc is inb ao) Z_NO_FLUSH)) as [s' zr] eqn:Ef;
             injection E as _ <- <- <- _;
             pose proof (slow_call None (ii_x is) (izc is inb ao) SIs ZC Hav) as SC)
          | (destruct (fst (inflate_p ivar_slow (Some (IB_WINDOW, jorc jw)) (ii_x is) (izc is inb ao) Z_NO_FLUSH))
               as [s' zr] eqn:Ef;
             injection E as _ <- <- <- _;
             pose proof (slow_call (Some (IB_WINDOW, jorc jw)) (ii_x is) (izc is inb ao) SIs ZC Hav) as SC) ];
    cbv zeta in SC; rewrite Ef in SC; cbn [snd] in SC; destruct SC as (_ & P1 & P2);
    (split; [exact P1 | intros X; exact (Hin (P2 X))]).
Qed.

Check 6003%nat.

End Call.

(** inflate_den's code: Z_MEM_ERROR, or a return code (NEED_DICT / MEM / STREAM_ERROR) *)
Lemma den_rc : forall iv s zc fl, inflateStateCheck s = false ->
  zr_rc (snd (inflate_den iv s zc fl)) = Z_MEM_ERROR \/ RCODE (zr_rc (snd (inflate_den iv s zc fl))).
Proof.
  intros iv s zc fl Cs. rewrite (inflate_den_unf5 iv s zc fl Cs).
  destruct (inf_loop iv fl (call_start s zc)) as [stop w] eqn:El. destruct stop as [|rc].
  - left. destruct (lv_preI w) as [s' c']. reflexivity.
  - right. cbn [snd zr_rc zret_of_icall].
    destruct (inf_loop_cases iv fl _ _ _ El) as [(D & _) | [(rc' & D & u & _ & Ed) | (D & _)]]; try discriminate D.
    injection D as Erc. subst. exact (RETRET_dispatch iv fl u _ w Ed).
Qed.

Check 6004%nat.
