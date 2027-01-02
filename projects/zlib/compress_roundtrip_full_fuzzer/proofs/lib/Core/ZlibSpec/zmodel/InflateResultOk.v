(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (Part D, the inflate DU lift,           ;              ,          ): the model RESULT facts the lift's post
   needs, infl_result_ok, with       's exact text at ivar_16 (proved at any variant). From a CAR state, inflate_p's
   z_stream result has its totals and adler in u64, data_type and rc in i32, byte output, and as msg the call's own code
   or one of inflate's literals 10 .. 27 (             ):
   - a stream error: the call's own z_stream (zcall_ok), zero output;
   - the loop's returns (NEED_DICT / MEM / SYNC): the loop's call record. Its totals, adler, data_type and outbuf bytes
     come from InfcLoop.inf_loop_exit on the padded entry record (InfcCall.entryc; CINV of the padded record holds the
     plain fields), the rc from InfcLoop.inf_loop_rcc (RR), the msg from the msg frame below;
   - the leave: wrap64 totals, UPDATE_CHECK or the call's adler, dtv from bits < 64, rc = ir_ret (RL) or BUF / MEM error.
   (`0 <= zr_consumed` is not claimed: after an inflatePrime the fast path can hand back bytes below next_in.)
   The msg frame: every arm sets msg only to an MSG_ literal in 10 .. 27 (inflate_fast's breaks included), so the msg
   stays the call's code or such a literal; a one-sided invariant over the AM monad in InflateIeqFrame's style. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvC
  Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvRun
  Core.ZlibSpec.zmodel.InflateRc ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCarDef
  Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflatePad
  Core.ZlibSpec.zmodel.InflateTin Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InflateIeqFrame Core.ZlibSpec.zmodel.InflateIeq16.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac unfold_msgs := unfold MSG_NULL, MSG_incorrect_header_check, MSG_unknown_compression_method, MSG_invalid_window_size,
  MSG_unknown_header_flags_set, MSG_header_crc_mismatch, MSG_invalid_block_type, MSG_invalid_stored_block_lengths,
  MSG_too_many_length_or_distance_symbols, MSG_invalid_code_lengths_set, MSG_invalid_bit_length_repeat,
  MSG_invalid_code_missing_end_of_block, MSG_invalid_literal_lengths_set, MSG_invalid_distances_set,
  MSG_invalid_literal_length_code, MSG_invalid_distance_code, MSG_invalid_distance_too_far_back, MSG_incorrect_data_check,
  MSG_incorrect_length_check.

(** ** the msg frame: the call's msg stays the input's code m0 or becomes one of inflate's literals 10 .. 27 (              
    a range would allow code 9, which has no table entry) *)
Section Msg.
Variable m0 : Z.
Definition mok (c : icall) : Prop := ic_msg c = m0 \/ 10 <= ic_msg c <= 27.
Definition mkeep {A} (m : AM A) : Prop := forall w, mok (w_c w) -> mok (w_c (InflateIeqFrame.aw (m w))).

Lemma mk_bind : forall {A B} (m : AM A) (f : A -> AM B), mkeep m -> (forall a, mkeep (f a)) -> mkeep (abind m f).
Proof.
  intros A B m f Hm Hf w H. unfold abind. specialize (Hm w H).
  destruct (m w) as [a w'|w'|rc w']; cbn [InflateIeqFrame.aw] in Hm |- *; [exact (Hf a w' Hm) | exact Hm | exact Hm].
Qed.
Lemma mk_ret : forall {A} (a : A), mkeep (aret a).          Proof. intros A a w H. exact H. Qed.
Lemma mk_leave : forall {A}, mkeep (@aleave A).             Proof. intros A w H. exact H. Qed.
Lemma mk_return : forall {A} rc, mkeep (@areturn A rc).     Proof. intros A rc w H. exact H. Qed.
Lemma mk_aget : mkeep aget.                                 Proof. intros w H. exact H. Qed.
Lemma mk_agets : forall {A} (f : iw -> A), mkeep (agets f). Proof. intros A f w H. exact H. Qed.
Lemma mk_gs : forall {A} (f : inflate_state -> A), mkeep (gs f). Proof. intros A f w H. exact H. Qed.
Lemma mk_gc : forall {A} (f : icall -> A), mkeep (gc f).    Proof. intros A f w H. exact H. Qed.
Lemma mk_gr : forall {A} (f : iregs -> A), mkeep (gr f).    Proof. intros A f w H. exact H. Qed.
Lemma mk_us : forall f, mkeep (us f).                       Proof. intros f w H. exact H. Qed.
Lemma mk_ur : forall f, mkeep (ur f).                       Proof. intros f w H. exact H. Qed.
Lemma mk_uc : forall f, (forall c, mok c -> mok (f c)) -> mkeep (uc f).
Proof. intros f Hf w H. exact (Hf (w_c w) H). Qed.
Lemma mk_amodify : forall f, (forall w, mok (w_c w) -> mok (w_c (f w))) -> mkeep (amodify f).
Proof. intros f Hf w H. exact (Hf w H). Qed.
Lemma mk_PULLBYTE : mkeep PULLBYTE.
Proof. intros [s c r] H. unfold PULLBYTE. cbv zeta. cbn [w_r]. destruct (ir_have r =? 0); exact H. Qed.
Lemma mk_crc_input : forall copy, mkeep (crc_input copy).
Proof. intros copy w H. exact H. Qed.
Lemma mk_NEEDBITS_k : forall k n, mkeep (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply mk_ret|].
  apply mk_bind; [apply mk_gr|]. intros b. destruct (b <? n); [| apply mk_ret].
  apply mk_bind; [exact mk_PULLBYTE | intros _; apply IH].
Qed.
Lemma mk_DECODE_k : forall k p index need, mkeep (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD.
  - apply mk_bind; [apply mk_gr | intros h; apply mk_gs].
  - apply mk_bind; [apply mk_gr | intros h]. apply mk_bind; [apply mk_gr | intros b]. apply mk_bind; [apply mk_gs | intros e].
    destruct (need e <=? b); [apply mk_ret|]. apply mk_bind; [exact mk_PULLBYTE | intros _; apply IH].
Qed.

(** inflate_fast: a break sets msg to an MSG_ literal *)
Definition fmsg_ok (st : fstep) : Prop := match st with FBreak _ _ (Some m) => 10 <= m <= 27 | _ => True end.
Lemma dodist_msg : forall k x s here f, fmsg_ok (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn [dodist]; [exact I|]. cbv zeta.
  repeat match goal with
         | |- fmsg_ok (if ?b then _ else _) => destruct b
         | |- fmsg_ok (FCont _) => exact I
         | |- fmsg_ok (FBreak _ _ (Some _)) => cbn [fmsg_ok]; unfold_msgs; lia
         | |- fmsg_ok (dodist _ _ _ _ _) => apply IH
         end.
Qed.
Lemma dolen_msg : forall k x s here f, fmsg_ok (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn [dolen]; [exact I|]. cbv zeta.
  repeat match goal with
         | |- fmsg_ok (if ?b then _ else _) => destruct b
         | |- fmsg_ok (FCont _) => exact I
         | |- fmsg_ok (FBreak _ _ None) => exact I
         | |- fmsg_ok (FBreak _ _ (Some _)) => cbn [fmsg_ok]; unfold_msgs; lia
         | |- fmsg_ok (dodist _ _ _ _ _) => apply dodist_msg
         | |- fmsg_ok (dolen _ _ _ _ _) => apply IH
         end.
Qed.
Lemma fast_trip_msg : forall x s f, fmsg_ok (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. cbv zeta. apply dolen_msg. Qed.

Lemma mk_inflate_fast : forall w, mok (w_c w) -> mok (w_c (inflate_fast w)).
Proof.
  intros w H. rewrite InflatePad.inflate_fast_eq.
  set (x := InflatePad.fx_of w). set (n := 8 * ic_avail_in (w_c w) + ic_avail_out (w_c w) + 80).
  assert (Q : match snd (iterZ n (InflatePad.fstepF x (w_s w)) (fun f => (f, None)) (InflatePad.f0_of w)) with
              | Some (_, Some m) => 10 <= m <= 27 | _ => True end).
  { rewrite iterZ_nat.
    pose proof (InflateIeqFrame.iterK_nat_inv (fun _ => True)
                  (fun b : ffs * option (Z * option Z) => match snd b with Some (_, Some m) => 10 <= m <= 27 | _ => True end)
                  (Z.to_nat n) (InflatePad.fstepF x (w_s w)) (InflatePad.f0_of w)) as G.
    destruct (iterK_nat _ _ _) as [a|b]; [exact I|]. apply G; [| exact I].
    intros a _. unfold InflatePad.fstepF. pose proof (fast_trip_msg x (w_s w) a) as M.
    destruct (fast_trip x (w_s w) a) as [f'|f' mode [msg|]]; cbn [fmsg_ok] in M.
    - destruct (_ && _); exact I.
    - exact M.
    - exact I. }
  destruct (iterZ _ _ _ _) as [f mm]. cbn [snd] in Q. unfold InflatePad.fast_fin. cbv zeta.
  destruct mm as [[mode [msg|]]|]; unfold mok in *; cbn; [right; exact Q | exact H | exact H].
Qed.
Lemma mk_fastmod : mkeep (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply mk_amodify. intros [s c r] H. cbn [LOAD w_c wset_r]. apply mk_inflate_fast. exact H.
Qed.

Ltac mk_hyp := match goal with H : mkeep ?a |- mkeep ?b => constr_eq a b; exact H end.
Ltac mk_leaf :=
  lazymatch goal with
  | |- mkeep (aret _) => apply mk_ret
  | |- mkeep aleave => apply mk_leave
  | |- mkeep (areturn _) => apply mk_return
  | |- mkeep aget => apply mk_aget
  | |- mkeep (agets _) => apply mk_agets
  | |- mkeep (gs _) => apply mk_gs
  | |- mkeep (gc _) => apply mk_gc
  | |- mkeep (gr _) => apply mk_gr
  | |- mkeep (us _) => apply mk_us
  | |- mkeep (ur _) => apply mk_ur
  | |- mkeep (uc _) =>
      let Hm := fresh "Hm" in
      apply mk_uc; intros [? ? ? ? ? ? ? ? ? ? ?] Hm; unfold mok in Hm |- *;
      cbn [ic_msg icset_msg icset_total_out icset_total_in icset_adler icset_outbuf icset_data_type icset_next_in icset_avail_in
           icset_next_out icset_avail_out icset_input] in Hm |- *;
      first [exact Hm | right; unfold_msgs; lia]
  | |- mkeep PULLBYTE => exact mk_PULLBYTE
  | |- mkeep (crc_input _) => apply mk_crc_input
  | |- mkeep (NEEDBITS_k _ _) => apply mk_NEEDBITS_k
  | |- mkeep (DECODE_k _ _ _ _) => apply mk_DECODE_k
  | |- mkeep (amodify _) =>
      first [ let Hm := fresh "Hm" in apply mk_amodify; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] Hm; exact Hm | mk_hyp ]
  | |- mkeep (fun _ => _) =>
      let Hm := fresh "Hm" in
      intros [?s ?c ?r] Hm; cbv beta;
      repeat match goal with |- context [match ?t with _ => _ end] => destruct t end; exact Hm
  | |- _ => mk_hyp
  end.
Ltac mk_t :=
  repeat first
    [ solve [mk_hyp]
    | match goal with |- mkeep (if ?b then _ else _) => destruct b end
    | match goal with |- mkeep (match ?t with _ => _ end) => destruct t end
    | lazymatch goal with |- mkeep (abind _ _) => apply mk_bind; [| intros ?] end
    | solve [mk_leaf]
    | progress unfold NEEDBITS, BITS, HOLD, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad, set_adler_check,
                      CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat, name_like ].

Section ArmsMk.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma mk_arm_DONE : mkeep arm_DONE.                    Proof. unfold arm_DONE. mk_t. Qed.
  Lemma mk_arm_HCRC : mkeep arm_HCRC.                    Proof. unfold arm_HCRC. mk_t. Qed.
  Lemma mk_arm_COMMENT : mkeep arm_COMMENT.              Proof. pose proof mk_arm_HCRC. unfold arm_COMMENT. mk_t. Qed.
  Lemma mk_arm_NAME : mkeep arm_NAME.                    Proof. pose proof mk_arm_COMMENT. unfold arm_NAME. mk_t. Qed.
  Lemma mk_arm_EXTRA : mkeep arm_EXTRA.                  Proof. pose proof mk_arm_NAME. unfold arm_EXTRA. mk_t. Qed.
  Lemma mk_arm_EXLEN : mkeep arm_EXLEN.                  Proof. pose proof mk_arm_EXTRA. unfold arm_EXLEN. mk_t. Qed.
  Lemma mk_arm_OS : mkeep arm_OS.                        Proof. pose proof mk_arm_EXLEN. unfold arm_OS. mk_t. Qed.
  Lemma mk_arm_TIME : mkeep arm_TIME.                    Proof. pose proof mk_arm_OS. unfold arm_TIME. mk_t. Qed.
  Lemma mk_arm_FLAGS : mkeep arm_FLAGS.                  Proof. pose proof mk_arm_TIME. unfold arm_FLAGS. mk_t. Qed.
  Lemma mk_arm_BAD : mkeep arm_BAD.                      Proof. unfold arm_BAD. mk_t. Qed.
  Lemma mk_arm_MEM : mkeep arm_MEM.                      Proof. unfold arm_MEM. mk_t. Qed.
  Lemma mk_arm_SYNC : mkeep arm_SYNC.                    Proof. unfold arm_SYNC. mk_t. Qed.
  Lemma mk_arm_LENGTH : mkeep arm_LENGTH.                Proof. pose proof mk_arm_DONE. unfold arm_LENGTH. mk_t. Qed.
  Lemma mk_arm_CHECK : mkeep arm_CHECK.                  Proof. pose proof mk_arm_LENGTH. unfold arm_CHECK. mk_t. Qed.
  Lemma mk_arm_COPY : mkeep arm_COPY.                    Proof. unfold arm_COPY. mk_t. Qed.
  Lemma mk_arm_COPY_ : mkeep arm_COPY_.                  Proof. pose proof mk_arm_COPY. unfold arm_COPY_. mk_t. Qed.
  Lemma mk_arm_STORED : mkeep (arm_STORED iv flush).     Proof. pose proof mk_arm_COPY_. unfold arm_STORED. mk_t. Qed.
  Lemma mk_arm_TYPEDO : mkeep (arm_TYPEDO iv flush).     Proof. unfold arm_TYPEDO. mk_t. Qed.
  Lemma mk_arm_TYPE : mkeep (arm_TYPE iv flush).         Proof. pose proof mk_arm_TYPEDO. unfold arm_TYPE. mk_t. Qed.
  Lemma mk_arm_DICT : mkeep (arm_DICT iv flush).         Proof. pose proof mk_arm_TYPE. unfold arm_DICT. mk_t. Qed.
  Lemma mk_arm_DICTID : mkeep (arm_DICTID iv flush).     Proof. pose proof mk_arm_DICT. unfold arm_DICTID. mk_t. Qed.
  Lemma mk_arm_HEAD : mkeep (arm_HEAD iv).               Proof. unfold arm_HEAD. mk_t. Qed.
  Lemma mk_arm_LIT : mkeep arm_LIT.                      Proof. unfold arm_LIT. mk_t. Qed.
  Lemma mk_arm_MATCH : mkeep (arm_MATCH iv).             Proof. unfold arm_MATCH. mk_t. Qed.
  Lemma mk_arm_DISTEXT : mkeep (arm_DISTEXT iv).         Proof. pose proof mk_arm_MATCH. unfold arm_DISTEXT. mk_t. Qed.
  Lemma mk_arm_DIST : mkeep (arm_DIST iv).               Proof. pose proof mk_arm_DISTEXT. unfold arm_DIST. mk_t. Qed.
  Lemma mk_arm_LENEXT : mkeep (arm_LENEXT iv).           Proof. pose proof mk_arm_DIST. unfold arm_LENEXT. mk_t. Qed.
  Lemma mk_lenlens_while1 : forall k, mkeep (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; mk_t. Qed.
  Lemma mk_lenlens_while2 : forall k, mkeep (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; mk_t. Qed.
  Lemma mk_codelens_body : mkeep codelens_body.          Proof. unfold codelens_body. mk_t. Qed.
  Lemma mk_codelens_while : forall k, mkeep (codelens_while k).
  Proof. pose proof mk_codelens_body. induction k as [|k IH]; cbn [codelens_while]; mk_t. Qed.
  Lemma mk_arm_LEN : mkeep (arm_LEN iv).
  Proof. pose proof mk_arm_LENEXT. pose proof mk_fastmod. unfold arm_LEN. mk_t. Qed.
  Lemma mk_arm_LEN_ : mkeep (arm_LEN_ iv).               Proof. pose proof mk_arm_LEN. unfold arm_LEN_. mk_t. Qed.
  Lemma mk_arm_CODELENS : mkeep (arm_CODELENS iv flush).
  Proof. pose proof mk_arm_LEN_. pose proof (mk_codelens_while 321). unfold arm_CODELENS. mk_t. Qed.
  Lemma mk_arm_LENLENS : mkeep (arm_LENLENS iv flush).
  Proof. pose proof mk_arm_CODELENS. pose proof (mk_lenlens_while1 19). pose proof (mk_lenlens_while2 19). unfold arm_LENLENS. mk_t. Qed.
  Lemma mk_arm_TABLE : mkeep (arm_TABLE iv flush).       Proof. pose proof mk_arm_LENLENS. unfold arm_TABLE. mk_t. Qed.

  Lemma mk_dispatch : mkeep (dispatch iv flush).
  Proof.
    pose proof mk_arm_HEAD. pose proof mk_arm_FLAGS. pose proof mk_arm_TIME. pose proof mk_arm_OS. pose proof mk_arm_EXLEN.
    pose proof mk_arm_EXTRA. pose proof mk_arm_NAME. pose proof mk_arm_COMMENT. pose proof mk_arm_HCRC.
    pose proof mk_arm_DICTID. pose proof mk_arm_DICT. pose proof mk_arm_TYPE. pose proof mk_arm_TYPEDO.
    pose proof mk_arm_STORED. pose proof mk_arm_COPY_. pose proof mk_arm_COPY. pose proof mk_arm_TABLE.
    pose proof mk_arm_LENLENS. pose proof mk_arm_CODELENS. pose proof mk_arm_LEN_. pose proof mk_arm_LEN.
    pose proof mk_arm_LENEXT. pose proof mk_arm_DIST. pose proof mk_arm_DISTEXT. pose proof mk_arm_MATCH.
    pose proof mk_arm_LIT. pose proof mk_arm_CHECK. pose proof mk_arm_LENGTH. pose proof mk_arm_DONE.
    pose proof mk_arm_BAD. pose proof mk_arm_MEM. pose proof mk_arm_SYNC.
    unfold dispatch. mk_t.
  Qed.
End ArmsMk.

(** inflate's loop keeps the msg the input's code or an inflate literal *)
Theorem inf_loop_msg : forall (iv : ivariant) (flush : Z) (w : iw), mok (w_c w) -> mok (w_c (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H. unfold inf_loop. rewrite iterZ_nat.
  match goal with |- context [iterK_nat ?n ?f w] =>
    pose proof (InflateIeqFrame.iterK_nat_inv (fun a => mok (w_c a)) (fun b : istop * iw => mok (w_c (snd b))) n f w) as G end.
  destruct (iterK_nat _ _ w) as [x|b]; apply G; try exact H; clear G.
  all: intros a Ha; pose proof (mk_dispatch iv flush a Ha) as K;
       destruct (dispatch iv flush a) as [u w'|w'|rc w']; cbn [InflateIeqFrame.aw snd] in K |- *; exact K.
Qed.
End Msg.

(** ** the leave's z_stream result *)
Lemma leave_tail_facts : forall flush s0 c r,
  let z := snd (leave_tail flush s0 (cRest c r) r) in
  0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64
  /\ (zs_adler (zr_strm z) = ic_adler c
      \/ zs_adler (zr_strm z) = UPDATE_CHECK_bytes (iset_total s0 (wrap64 (is_total s0 + wrap32 (ir_out r - ir_left r))))
                                  (is_check s0) (arr_slice (ic_outbuf c) (ir_put r - wrap32 (ir_out r - ir_left r))
                                                   (wrap32 (ir_out r - ir_left r))))
  /\ zs_data_type (zr_strm z) = dtv s0
  /\ (zr_rc z = ir_ret r \/ zr_rc z = Z_BUF_ERROR)
  /\ zr_output z = arr_slice (ic_outbuf c) 0 (ir_put r)
  /\ zs_msg (zr_strm z) = ic_msg c.
Proof.
  intros flush s0 c r. unfold leave_tail, cRest, zret_of_icall, zstrm_of_icall, dtv. cbv zeta.
  destruct (_ && negb (_ =? 0)); cbn [fst snd]; destruct (_ && (ir_ret r =? Z_OK));
    cbn [zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
         icset_data_type icset_adler icset_total_out icset_total_in icset_avail_in icset_next_in icset_avail_out icset_next_out
         is_bits is_last is_mode iset_check iset_total];
    (split; [apply wrap64_range|]); (split; [apply wrap64_range|]);
    first [ (split; [right; reflexivity|]) | (split; [left; reflexivity|]) ];
    (split; [reflexivity|]); first [ (split; [right; reflexivity|]) | (split; [left; reflexivity|]) ];
    split; reflexivity.
Qed.

Lemma uw_fresh_bits : forall s b g, is_bits (uw_fresh s b g) = is_bits s.     Proof. intros [] b g. reflexivity. Qed.

Lemma leave_p_facts : forall ans flush s c r NO, 0 <= NO < 2 ^ 32 ->
  arr_len (ic_outbuf c) = NO -> (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256) ->
  0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= ic_adler c < 2 ^ 64 ->
  - 2 ^ 31 <= ic_data_type c < 2 ^ 31 ->
  0 <= ir_put r -> 0 <= ir_left r -> ir_put r + ir_left r = NO -> ir_left r <= ir_out r <= NO ->
  ir_out r - ir_left r <= ir_put r -> 0 <= ir_bits r < 64 -> RL (ir_ret r) ->
  let z := snd (fst (inf_leave_p ans flush (mkW s c r))) in
  0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
  /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c.
Proof.
  intros ans flush s c r NO HNO ClNO Coutb Cti Cto Cad Cdt Rpt Rlf Rpl Rout Rol Rbits RLr.
  assert (BY1 : Forall (fun b => 0 <= b < 256) (arr_slice (ic_outbuf c) 0 (ir_put r)))
    by (apply (slice_bytes _ NO); [exact Coutb | lia | lia | lia]).
  assert (EO : wrap32 (ir_out r - ir_left r) = ir_out r - ir_left r) by (apply wrap32_id; lia).
  assert (BY2 : Forall (fun b => 0 <= b < 256)
                  (arr_slice (ic_outbuf c) (ir_put r - wrap32 (ir_out r - ir_left r)) (wrap32 (ir_out r - ir_left r))))
    by (rewrite EO; apply (slice_bytes _ NO); [exact Coutb | lia | lia | lia]).
  assert (RLb : - 2 ^ 31 <= ir_ret r < 2 ^ 31)
    by (destruct RLr as [E|[E|E]]; rewrite E; unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR; lia).
  (* the tail on any state with the registers' bits *)
  assert (TAIL : forall s0, is_bits s0 = ir_bits r ->
            let z := snd (leave_tail flush s0 (cRest c r) r) in
            0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
            /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
            /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c).
  { intros s0 Hb. cbv zeta. destruct (leave_tail_facts flush s0 c r) as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
    rewrite T4, T6, T7. split; [exact T1|]. split; [exact T2|].
    split; [destruct T3 as [-> | ->]; [exact Cad | apply UPDATE_CHECK_range; exact BY2]|].
    split; [apply dtv_range; rewrite Hb; exact Rbits|].
    split; [destruct T5 as [-> | ->]; [exact RLb | unfold Z_BUF_ERROR; lia]|].
    split; [exact BY1 | reflexivity]. }
  (* the MEM path: the call record as restored *)
  assert (MEMP : let z := zret_of_icall (cRest c r) Z_MEM_ERROR in
            0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
            /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
            /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c).
  { cbv zeta. unfold zret_of_icall, zstrm_of_icall, cRest.
    cbn [zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
         icset_avail_in icset_next_in icset_avail_out icset_next_out].
    split; [exact Cti|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [unfold Z_MEM_ERROR; lia|]. split; [exact BY1 | reflexivity]. }
  unfold inf_leave_p. rewrite RESTORE_eq. cbv zeta. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  assert (HbR : is_bits sR = ir_bits r) by reflexivity.
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |];
    cbn [fst snd].
  - apply TAIL. rewrite (proj1 (InflateIeq16.uw_core_dtv _ _ _ _)). exact HbR.
  - apply TAIL. rewrite (proj1 (InflateIeq16.uw_core_dtv _ _ _ _)), uw_fresh_bits. exact HbR.
  - exact MEMP.
  - apply TAIL. exact HbR.
Qed.

(** ** INFL_RESULT_OK, at any variant *)
Theorem infl_result_ok_gen : forall iv ans s zc fl,
  InflateCarDef.CAR s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (fst (inflate_p iv ans s zc fl)) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof.
  intros iv ans s zc fl (U & WC & _ & _) ZC N4. cbv zeta.
  (* the head-erased state: the result's z_stream is the same *)
  pose proof (InflatePHead.inflate_p_head iv ans s zc fl 0) as H.
  replace (snd (fst (inflate_p iv ans s zc fl))) with (snd (fst (inflate_p iv ans (iset_head s 0) zc fl)))
    by (rewrite H; destruct (inflate_p iv ans s zc fl) as [[? ?] ?]; reflexivity).
  set (t := iset_head s 0) in *. assert (UT : UIc t) by exact U. assert (WT : WCL t) by exact WC.
  clearbody t. clear H U WC s.
  pose proof ZC as (Bin & Lin & Bao & Bti & Bto & Bad & Bdt).
  destruct (inflateStateCheck t) eqn:Hc.
  { (* a stream error: the call's own z_stream *)
    unfold inflate_p. rewrite Hc. unfold zret_of_icall, zstrm_of_icall, icall_of_zcall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    split; [exact Bti|]. split; [exact Bto|]. split; [exact Bad|]. split; [exact Bdt|].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [| left; reflexivity].
    apply (slice_bytes _ 0); [intros i Hi; lia | lia | lia | lia]. }
  rewrite (InflateCall.inflate_p_W1M iv ans t zc fl Hc).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t zc UT ZC N4 WT) as PI. fold c0 in PI.
  assert (HB : RB (wpad (W1M t c0))) by (left; reflexivity).
  pose proof (InfcLoop.inf_loop_exit iv fl _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (InfcLoop.inf_loop_rcc iv fl _ _ _ _ HNI4 HNO _ PI HB) as RC.
  assert (M0 : mok (zs_msg (zc_strm zc)) (w_c (W1M t c0))) by (left; reflexivity).
  pose proof (inf_loop_msg (zs_msg (zc_strm zc)) iv fl (W1M t c0) M0) as MS. unfold mok in MS.
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit record is
     the plain one but for total_in; the leave reads it exactly (Etq), a return's range is
     InflateTin.inf_loop_tin_range's (Ttin) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t c0)) as (tq & EQ0 & Etq).
  pose proof (InflateTin.inf_loop_tin_range iv fl (W1M t c0) Bti) as Ttin.
  rewrite EQ0 in X, RC. cbv zeta in X, RC. cbn [fst snd] in X, RC.
  destruct (inf_loop iv fl (W1M t c0)) as [stop [s' c' r']]. cbn [snd w_c] in X, RC, MS. cbn [fst snd w_c] in Etq.
  cbn [snd] in Ttin.
  rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X, RC. cbn [w_s w_c w_r] in X, RC.
  destruct X as (LR & _ & _ & _ & _). apply LRNGq_iff in LR. destruct LR as (_ & CI & RI & _ & _).
  unfold CINV, InflatePad.padc in CI.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_input icset_total_in] in CI.
  destruct CI as (_ & ClNO & _ & _ & _ & Cno & Cao & Cnao & _ & Coutb & Cti & Cto & Cad & Cdt).
  unfold RINV, InflatePad.padr in RI.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next] in RI.
  destruct RI as (_ & _ & _ & Rpt & Rlf & Rpl & _ & Rout & Rol & Rbits & _).
  destruct stop as [|rc].
  - (* the leave *)
    rewrite (Etq ltac:(discriminate)) in Cti.
    unfold retw, InflatePad.padr in RC. cbn [w_r ir_ret irset_in irset_next] in RC.
    destruct (leave_p_facts ans fl s' c' r' (zc_avail_out zc) ltac:(lia) ClNO Coutb Cti Cto Cad Cdt Rpt Rlf Rpl Rout Rol Rbits RC)
      as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|]. split; [exact L5|]. split; [exact L6|].
    rewrite L7. exact MS.
  - (* a return: the loop's call record *)
    unfold zret_of_icall, zstrm_of_icall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg w_c].
    split; [exact Ttin|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [destruct RC as [E|[E|E]]; rewrite E; unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR; lia|].
    split; [apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]|].
    exact MS.
Qed.

(** **       's text (      ): the driver's model (ivar_16) *)
Theorem infl_result_ok : forall ans s zc fl,
  InflateCarDef.CAR s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof. exact (infl_result_ok_gen ivar_16). Qed.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
