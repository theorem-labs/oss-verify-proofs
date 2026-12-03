(*         (Part D, the inflate DU lift:       's piece 2,                        ,           ): the facts about
   inflate_p's result that       's ZiInflProofU.infl_R_core takes as its MR premise, minus the msg part (FP1):
   the z_stream's ranges, data_type and rc as ints, the output as bytes within avail_out, and the consumed count.
   The count is bounded below by -4 (IPAD), not 0: after inflatePrime a call can hand back bytes it never read
   (                        a CAR state on which one call ends with zr_consumed = -1). Over UIc (the carrier) at any
   variant, from the padded loop's exit facts (InfcLoop) as InfcCall.postc; the CAR corollary at ivar_16. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvRun InflateInvCall InflateInvApi HarnessFacts InflateLeave InflateRc
  InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvC InflateInvW InflatePad InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCarrier InflateTin.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** the facts, for a call with n input bytes and NO output bytes *)
Definition res_facts (n NO : Z) (z : ZRet) : Prop :=
  0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
  /\ - 4 <= zr_consumed z <= n /\ 0 <= zlength (zr_output z) <= NO /\ Forall (fun b => 0 <= b < 256) (zr_output z).

Lemma slice_bytes : forall (a : arr) ofs n, (forall i, ofs <= i < ofs + n -> 0 <= arr_get a i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice a ofs n).
Proof.
  intros a ofs n H. apply Forall_forall. intros x Hx. unfold arr_slice in Hx.
  apply (In_nth _ _ 0) in Hx. destruct Hx as (k & Hk & E).
  rewrite arr_slice_nat_length in Hk. rewrite arr_slice_nat_nth in E by exact Hk. subst x. apply H. lia.
Qed.

Lemma zret_icall_facts : forall (c : icall) rc n NO,
  0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= ic_adler c < 2 ^ 64 ->
  - 2 ^ 31 <= ic_data_type c < 2 ^ 31 -> - 2 ^ 31 <= rc < 2 ^ 31 -> - 4 <= ic_next_in c <= n -> 0 <= ic_next_out c <= NO ->
  (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256) ->
  res_facts n NO (zret_of_icall c rc).
Proof.
  intros c rc n NO Ti To Ad Dt Rc Ni No OB. unfold res_facts, zret_of_icall, zstrm_of_icall.
  cbn [zr_strm zr_rc zr_consumed zr_output zs_total_in zs_total_out zs_adler zs_data_type].
  rewrite arr_slice_length.
  split; [exact Ti|]. split; [exact To|]. split; [exact Ad|]. split; [exact Dt|]. split; [exact Rc|]. split; [exact Ni|].
  split; [lia|]. apply slice_bytes. intros i Hi. apply OB. lia.
Qed.

(** the leave's tail on the restored record, for any state with bits below 64 *)
Lemma leave_tail_facts : forall flush s0 (c : icall) (r : iregs) n NO,
  0 <= is_bits s0 < 64 ->
  0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= ic_adler c < 2 ^ 64 ->
  - 4 <= ir_next r <= n -> 0 <= ir_put r <= NO -> NO < 2 ^ 32 ->
  ir_left r <= ir_out r <= NO -> ir_out r - ir_left r <= ir_put r -> RL (ir_ret r) ->
  (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256) ->
  res_facts n NO (snd (leave_tail flush s0 (cRest c r) r)).
Proof.
  intros flush s0 c r n NO B Ti To Ad Nx Pt NO32 Out Ol RLr OB.
  pose proof (cRest_facts c r) as (Kni & Kai & Kno & Kao & Kti & Kto & Kad & Kdt & Kob).
  assert (Eout : wrap32 (ir_out r - ic_avail_out (cRest c r)) = ir_out r - ir_left r) by (rewrite Kao; apply wrap32_id; lia).
  unfold leave_tail. cbv zeta. rewrite Eout.
  set (c1 := icset_total_out (icset_total_in (cRest c r) (wrap64 (ic_total_in (cRest c r) + wrap32 (ir_in r - ic_avail_in (cRest c r)))))
               (wrap64 (ic_total_out (cRest c r) + (ir_out r - ir_left r)))).
  set (s1 := iset_total s0 (wrap64 (is_total s0 + (ir_out r - ir_left r)))).
  assert (BY : Forall (fun b => 0 <= b < 256) (arr_slice (ic_outbuf c1) (ic_next_out c1 - (ir_out r - ir_left r)) (ir_out r - ir_left r))).
  { apply slice_bytes. subst c1. cbn [ic_outbuf ic_next_out icset_total_out icset_total_in]. rewrite Kob, Kno.
    intros i Hi. apply OB. lia. }
  assert (RCr : - 2 ^ 31 <= (if (((wrap32 (ir_in r - ic_avail_in (cRest c r)) =? 0) && (ir_out r - ir_left r =? 0))
                                  || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r) < 2 ^ 31).
  { destruct (_ && _); [unfold Z_BUF_ERROR; lia|]. destruct RLr as [E|[E|E]]; rewrite E; unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR; lia. }
  destruct (negb (Z.land (is_wrap s1) 4 =? 0) && negb (ir_out r - ir_left r =? 0)).
  - cbn [snd]. apply zret_icall_facts; subst c1;
      cbn [ic_total_in ic_total_out ic_adler ic_data_type ic_next_in ic_next_out ic_outbuf icset_data_type icset_adler
           icset_total_out icset_total_in is_bits is_last is_mode iset_check iset_total];
      rewrite ?Kni, ?Kno, ?Kob; try exact RCr; try exact OB; try lia.
    + apply wrap64_range.
    + apply wrap64_range.
    + exact (UPDATE_CHECK_range _ _ _ BY).
    + subst s1. destruct s0; cbn in B |- *.
      destruct (negb (_ =? 0)); destruct (_ =? TYPE); destruct ((_ =? LEN_) || (_ =? COPY_)); lia.
  - cbn [snd]. apply zret_icall_facts; subst c1;
      cbn [ic_total_in ic_total_out ic_adler ic_data_type ic_next_in ic_next_out ic_outbuf icset_data_type icset_adler
           icset_total_out icset_total_in is_bits is_last is_mode iset_check iset_total];
      rewrite ?Kni, ?Kno, ?Kob, ?Kad; try exact RCr; try exact OB; try exact Ad; try lia.
    + apply wrap64_range.
    + apply wrap64_range.
    + subst s1. destruct s0; cbn in B |- *.
      destruct (negb (_ =? 0)); destruct (_ =? TYPE); destruct ((_ =? LEN_) || (_ =? COPY_)); lia.
Qed.

Lemma uw_core_bits : forall s src e c, is_bits (uw_core s src e c) = is_bits s.
Proof.
  intros s src e c. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & EQ). rewrite EQ.
  pose proof (wset_facts s ws wh wn w) as X. cbv zeta in X. destruct X as (_ & _ & _ & _ & _ & _ & Xb & _). exact Xb.
Qed.

Theorem infl_res_facts : forall (iv : ivariant) ans s zc flush,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> WCL s ->
  res_facts (zlength (zc_input zc)) (zc_avail_out zc) (snd (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush U ZC N4 WC.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  pose proof ZC as (ZB & ZL & ZO & Zti & Zto & Zad & Zdt).
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst snd]. unfold icall_of_zcall.
    apply zret_icall_facts; cbn [ic_total_in ic_total_out ic_adler ic_data_type ic_next_in ic_next_out ic_outbuf];
      try lia; [unfold Z_STREAM_ERROR; lia |].
    intros i Hi. rewrite arr_get_make. lia.
  - rewrite (inflate_p_W1M iv ans s zc flush Hc).
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (entryc s zc U ZC N4 WC) as PI.
    pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
    pose proof (InfcLoop.inf_loop_rcc iv flush _ _ _ _ HNI4 HNO _ PI ltac:(left; reflexivity)) as RC.
    (* zlib 1.4 (            ,           ): the DICT arm writes total_in before Z_NEED_DICT, so the padded run ends
       at the plain world with SOME total_in t (rt14's inf_loop_pad_ex); the plain total_in's range comes from
       InflateTin.inf_loop_tin_range instead of the padded facts *)
    assert (TR : 0 <= ic_total_in (w_c (snd (inf_loop iv flush (W1M s (icall_of_zcall zc))))) < 2 ^ 64).
    { apply (InflateTin.inf_loop_tin_range iv flush). unfold InflateTin.tinw, W1M, icall_of_zcall.
      cbn [w_c ic_total_in]. lia. }
    destruct (InflatePad.inf_loop_pad_ex iv flush (W1M s (icall_of_zcall zc))) as (t & EP & _).
    rewrite EP in X, RC. cbv zeta in X, RC. cbn [fst snd] in X, RC.
    destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, RC |- *.
    cbn [snd w_c] in TR.
    rewrite InflatePad.tin_set_eq in X, RC.
    rewrite wpad_eq in X, RC. cbn [w_s w_c w_r] in X, RC.
    destruct X as (LR & SI & BI & CK & EQ).
    apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
    unfold CINV in CI. unfold RINV in RI. unfold padc in CI. unfold padr in RI.
    cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
         icset_next_in icset_input icset_total_in] in CI.
    cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next] in RI.
    destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
    destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold).
    destruct stop as [|rc].
    + (* the leave *)
      unfold retw in RC. cbn [w_r ir_ret padr irset_in irset_next] in RC.
      unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
      pose proof (hb_facts s' (ir_hold r') (ir_bits r')) as (Qhold & Qbits & _).
      set (sR := iset_bits (iset_hold s' (ir_hold r')) (ir_bits r')) in *.
      assert (BR : 0 <= is_bits sR < 64) by (rewrite Qbits; exact Rbits).
      assert (KONT : forall so : option inflate_state,
                match so with None => True | Some s0 => 0 <= is_bits s0 < 64 end ->
                res_facts (zlength (zc_input zc)) (zc_avail_out zc)
                  (snd (match so with
                        | None => (iset_mode sR MEM, zret_of_icall (cRest c' r') Z_MEM_ERROR)
                        | Some s0 => leave_tail flush s0 (cRest c' r') r'
                        end))).
      { intros [s0|] B0.
        - apply leave_tail_facts; try exact B0; try exact TR; try exact Cto; try exact Cad; try exact RC; try lia.
          intros i Hi. apply Coutb. lia.
        - cbn [snd]. pose proof (cRest_facts c' r') as (Kni & Kai & Kno & Kao & Kti & Kto & Kad & Kdt & Kob).
          apply zret_icall_facts; rewrite ?Kni, ?Kno, ?Kti, ?Kto, ?Kad, ?Kdt, ?Kob; try lia; [unfold Z_MEM_ERROR; lia|].
          intros i Hi. apply Coutb. lia. }
      destruct (leave_need flush sR (cRest c' r') r').
      * destruct (is_window_blk sR) as [b0|].
        -- apply (KONT (Some _)). rewrite uw_core_bits. exact BR.
        -- destruct ans as [[b g]|].
           ++ apply (KONT (Some _)). rewrite uw_core_bits.
              pose proof (fresh_facts sR b g) as Y. cbv zeta in Y. destruct Y as (_ & _ & _ & _ & _ & _ & _ & Yb & _).
              rewrite Yb. exact BR.
           ++ exact (KONT None Logic.I).
      * exact (KONT (Some sR) BR).
    + (* a direct return: Z_NEED_DICT, Z_MEM_ERROR or Z_STREAM_ERROR *)
      cbn [fst snd w_s w_c w_r].
      apply zret_icall_facts; try exact TR; try exact Cto; try exact Cad; try exact Cdt;
        first [ lia
              | (destruct RC as [E|[E|E]]; rewrite E; unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR; lia)
              | (intros i Hi; apply Coutb; lia)
              | match goal with |- ?G => idtac "RET LEFT" G end ].
Qed.

(** at the instance's variant, from the carrier, for a stream with no header record (hp = 0) *)
Corollary infl_res_facts_car : forall ans s zc flush,
  InflateCarDef.CAR s -> is_head s = 0 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  res_facts (zlength (zc_input zc)) (zc_avail_out zc) (snd (fst (inflate_p ivar_16 ans s zc flush))).
Proof.
  intros ans s zc flush C H0 ZC N4.
  pose proof (proj1 (InflateCarrier.CAR_UIc s) C) as (U & WC & _).
  rewrite <- H0, InflateCarrier.iset_head_eta in U.
  exact (infl_res_facts ivar_16 ans s zc flush U ZC N4 WC).
Qed.
