(*              (HNE-2 A7, pc-inflate's (A) of 19:18Z, 2026-11-02): NU (InflateNoUnder) at the records inside one
   dispatch where C falls through towards LEN's fast path without passing the loop: TABLE -> LENLENS -> CODELENS ->
   LEN_ -> LEN. LEN's fast path calls inflate_fast's contract at the plain record, which needs pinv there (binv, for
   DEBT); the walks have pinvc of the padded record at those points (the J6U / J6A pinvc lemmas), and the arm's entry
   NU. What they add here:
   - NU_c: a record with the same icall as a NU record, pinvc, next >= 4 and binv is NU (binv is the only part of the
     plain record's pinv that the padded record's pinvc does not give; the icall's own ranges come from the entry);
   - binv_bits8: bits < 8 is binv at any mode; binv_codelens_done: at CODELENS with have >= nlen + ndist, binv is
     bits < 8 (PEND CODELENS needs have < nlen + ndist);
   - table_bits: TABLE's NEEDBITS 14 from binv (PEND TABLE is bits < 14) leaves bits < 22, so after its three drops
     (14 bits) bits < 8;
   - nu_lenlens1 / nu_codelens: NU along lenlens_while1 / codelens_while (InflateInvArms5.LL1 / InflateInvArms6.LLc
     on the plain record, InflatePad.sim_lenlens_while1 / sim_codelens_while across the padding). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvC InflatePad
  InflateNoUnder.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvArms5 InflateInvArms6.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the plain work record of a padded one *)
Definition unpadr (r : iregs) : iregs := irset_in (irset_next r (ir_next r - 4)) (ir_in r - 4).

Lemma padr_unpadr : forall r,
  irset_in (irset_next (unpadr r) (ir_next (unpadr r) + 4)) (ir_in (unpadr r) + 4) = r.
Proof.
  intros [q0 q1 q2 q3 q4 q5 q6 q7 q8]. unfold unpadr, irset_in, irset_next.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]. f_equal; lia.
Qed.

(** PEND at the modes these steps meet *)
Lemma pend_table : forall s h b, PEND TABLE s h b = (b < 14).
Proof. reflexivity. Qed.
Lemma pend_codelens : forall s h b, PEND CODELENS s h b = (b < ccons s h /\ is_have s < is_nlen s + is_ndist s).
Proof. reflexivity. Qed.

Lemma binv_bits8 : forall w, ir_bits (w_r w) < 8 -> binv w.
Proof. intros w H. unfold binv. left. exact H. Qed.

Lemma binv_codelens_done : forall s c r, binv (mkW s c r) -> is_mode s = CODELENS ->
  is_nlen s + is_ndist s <= is_have s -> ir_bits r < 8.
Proof.
  intros s c r B Hm Hge. unfold binv in B. cbn [w_s w_r] in B. rewrite Hm, pend_codelens in B. lia.
Qed.

(** at LENLENS and LEN_ nothing is pending (PEND is False): binv is bits < 8 *)
Lemma pend_lenlens : forall s h b, PEND LENLENS s h b = False.
Proof. reflexivity. Qed.
Lemma pend_len_ : forall s h b, PEND LEN_ s h b = False.
Proof. reflexivity. Qed.

Lemma binv_lenlens : forall s c r, binv (mkW s c r) -> is_mode s = LENLENS -> ir_bits r < 8.
Proof. intros s c r B Hm. unfold binv in B. cbn [w_s w_r] in B. rewrite Hm, pend_lenlens in B. tauto. Qed.

Lemma binv_len_ : forall s c r, binv (mkW s c r) -> is_mode s = LEN_ -> ir_bits r < 8.
Proof. intros s c r B Hm. unfold binv in B. cbn [w_s w_r] in B. rewrite Hm, pend_len_ in B. tauto. Qed.

(** TABLE's NEEDBITS 14 from binv *)
Lemma table_bits : forall NI NO WN TOT0 s c r r1,
  pinvc NI NO WN TOT0 (mkW s c r) -> binv (mkW s c r) -> is_mode s = TABLE ->
  NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r1) -> 14 <= ir_bits r1 < 22.
Proof.
  intros NI NO WN TOT0 s c r r1 PI B Hm HN.
  destruct PI as ((NI32 & NO32) & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & CI & RI & _ & _).
  destruct CI as (ClNI & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
  pose proof (NEEDBITS_run NI NO NI32 NO32 14 s c r RI ltac:(lia) ClNI Cinb) as NB. rewrite HN in NB.
  destruct NB as (r' & E & _ & _ & _ & H14 & Hor & _ & _ & Hle).
  injection E as <-.
  unfold binv in B. cbn [w_s w_r] in B. rewrite Hm, pend_table in B. lia.
Qed.

(** a record of the same icall as a NU record, with pinvc, next >= 4 and binv, is NU *)
Lemma NU_c : forall NI NO WN TOT0 s c r s' r',
  NU (NI - 4) NO WN TOT0 (mkW s c r) ->
  pinvc NI NO WN TOT0 (mkW s' c r') -> 4 <= ir_next r' -> binv (mkW s' c r') ->
  NU (NI - 4) NO WN TOT0 (mkW s' c r').
Proof.
  intros NI NO WN TOT0 s c r s' r' (w0 & E & PI0) PIc N4 BI.
  destruct w0 as [s0 c0 r0]. unfold wpad in E. cbn [w_s w_c w_r] in E. injection E as Es Ec Er.
  subst c. clear Es Er.
  exists (mkW s' c0 (unpadr r')). split.
  - unfold wpad. cbn [w_s w_c w_r]. f_equal. symmetry. exact (padr_unpadr r').
  - unfold pinv. destruct PI0 as (B0 & LR0 & _). apply LRNGq_iff in LR0. destruct LR0 as (_ & CI0 & _).
    destruct PIc as (_ & LR & SI & XI & _ & CIv & WC). apply LRNGq_iff in LR.
    destruct LR as (SR & _ & RIn & WIn & CRn).
    destruct c0 as [i0 ni0 ai0 ob0 no0 ao0 ti0 to0 ad0 dt0 ms0].
    destruct r' as [q0 q1 q2 q3 q4 q5 q6 q7 q8].
    cbv beta iota zeta delta [icset_next_in icset_input unpadr irset_in irset_next] in *.
    cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret ic_input ic_next_in
         ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in *.
    split; [exact B0|]. split.
    + apply LRNGq_iff. split; [exact SR|]. split; [exact CI0|]. split.
      * unfold RINV in RIn |- *. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in *.
        destruct RIn as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
        repeat split; lia.
      * split; [exact WIn|]. unfold CROSS in CRn |- *. cbn [ic_total_out ir_out ir_left ir_put] in *. exact CRn.
    + split; [exact SI|]. split.
      * unfold xinv in XI |- *. cbn [w_s w_c w_r ic_next_out ir_ret ir_put ir_out ir_left] in *. exact XI.
      * split.
        -- unfold binv in BI |- *. cbn [w_s w_r ir_bits ir_hold] in *. exact BI.
        -- split; [| exact WC]. unfold cinv in CIv |- *.
           cbn [w_s w_c w_r ic_next_out ic_avail_in ic_avail_out ir_out ir_left ir_put ir_hold ir_bits ir_have] in *.
           exact CIv.
Qed.

(** NU along LENLENS's first loop and CODELENS's loop *)
Lemma nu_lenlens1 : forall NI NO WN TOT0, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  forall k w u w1, NU NI NO WN TOT0 w -> is_mode (w_s w) = LENLENS -> lenlens_while1 k w = ARun u w1 ->
  NU NI NO WN TOT0 w1.
Proof.
  intros NI NO WN TOT0 NI32 NO32 k w u w1 (w0 & -> & PI) Hm E.
  pose proof (sim_lenlens_while1 k w0) as D. rewrite E in D.
  pose proof (InflateInvArms5.LL1 NI NO WN TOT0 NI32 NO32 k w0 PI Hm) as L.
  destruct (lenlens_while1 k w0) as [u2 w2|w2|rc2 w2]; cbn [ares_R] in D; try contradiction.
  destruct D as [_ ->]. exists w2. split; [reflexivity | exact (proj1 L)].
Qed.

Lemma nu_codelens : forall NI NO WN TOT0, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  forall k w u w1, NU NI NO WN TOT0 w -> is_mode (w_s w) = CODELENS -> codelens_while k w = ARun u w1 ->
  NU NI NO WN TOT0 w1.
Proof.
  intros NI NO WN TOT0 NI32 NO32 k w u w1 (w0 & -> & PI) Hm E.
  pose proof (sim_codelens_while k w0) as D. rewrite E in D.
  pose proof (InflateInvArms6.LLc NI NO WN TOT0 NI32 NO32 k w0 PI Hm) as L.
  destruct (codelens_while k w0) as [u2 w2|w2|rc2 w2]; cbn [ares_R] in D; try contradiction.
  destruct D as [_ ->]. exists w2. split; [reflexivity | exact (proj1 L)].
Qed.
