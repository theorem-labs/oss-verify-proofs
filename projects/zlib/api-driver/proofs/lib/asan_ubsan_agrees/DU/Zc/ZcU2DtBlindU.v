(** * DU/Zc/ZcU2DtBlindU: inflate's model does not read the data_type of the stream it is called with (unit-d, the
    proof of ZcU2DtRunU.U2_DT). Machine-free.

    The loop's arms never read or write the call's data_type: every run of an arm from a work record whose data_type
    was changed is the run from the original record, with the same change on the record it ends in ([dcom], the
    commuting form of InflateIeqFrame's [dkeep], decomposed by the same tactic). The leave overwrites data_type from
    bits / last / mode, so a call that leaves returns exactly what the original call returns; a call that returns from
    inside the loop (or fails inflateStateCheck) returns the original result with the changed data_type in its stream
    ([inflate_hm_dt]). uncompress2's loop therefore runs the same from a stream whose data_type differs, up to that
    data_type in its final stream ([hloop_dt]). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePad InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcU2DtBlindU () := KReplay.lz_vm "##/PC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2DU2Zc<ZcU2DtBlindU:dc_amodifyI!s}[8ZlibSpec6zmodel<InflateState2iw00C!t%x4LOAD!t%l;!t%&Fast<i!s2%_fast!u3y7RESTOREI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_r!xwo3dtwI!t<72eq00K!s@;1!tRo?!w=/_dt".
Local Open Scope Z_scope.

(** ** The data_type change on a work record, and arms that commute with it *)
Definition dtw (w : iw) (d : Z) : iw := mkW (w_s w) (icset_data_type (w_c w) d) (w_r w).
Definition dtmap {A} (d : Z) (r : ares A) : ares A :=
  match r with ARun a w => ARun a (dtw w d) | ALeave w => ALeave (dtw w d) | ARet rc w => ARet rc (dtw w d) end.
Definition dcom {A} (m : AM A) : Prop := forall w d, m (dtw w d) = dtmap d (m w).

Lemma dc_bind : forall {A B} (m : AM A) (f : A -> AM B), dcom m -> (forall a, dcom (f a)) -> dcom (abind m f).
Proof.
  intros A B m f Hm Hf w d. unfold abind. rewrite Hm.
  destruct (m w) as [a w'|w'|rc w']; cbn [dtmap]; [apply Hf| reflexivity| reflexivity].
Qed.
Lemma dc_ret : forall {A} (a : A), dcom (aret a).           Proof. intros A a w d. reflexivity. Qed.
Lemma dc_leave : forall {A}, dcom (@aleave A).              Proof. intros A w d. reflexivity. Qed.
Lemma dc_return : forall {A} rc, dcom (@areturn A rc).      Proof. intros A rc w d. reflexivity. Qed.
Lemma dc_gs : forall {A} (f : inflate_state -> A), dcom (gs f). Proof. intros A f w d. reflexivity. Qed.
Lemma dc_gr : forall {A} (f : iregs -> A), dcom (gr f).    Proof. intros A f w d. reflexivity. Qed.
Lemma dc_us : forall f, dcom (us f).                       Proof. intros f w d. reflexivity. Qed.
Lemma dc_ur : forall f, dcom (ur f).                       Proof. intros f w d. reflexivity. Qed.
Lemma dc_gc : forall {A} (f : icall -> A), (forall c d, f (icset_data_type c d) = f c) -> dcom (gc f).
Proof. intros A f H w d. unfold gc. cbn [dtmap]. rewrite <- (H (w_c w) d). reflexivity. Qed.
Lemma dc_agets : forall {A} (f : iw -> A), (forall w d, f (dtw w d) = f w) -> dcom (agets f).
Proof. intros A f H w d. unfold agets. cbn [dtmap]. rewrite H. reflexivity. Qed.
Lemma dc_uc : forall f, (forall c d, f (icset_data_type c d) = icset_data_type (f c) d) -> dcom (uc f).
Proof. intros f H w d. unfold uc. cbn [dtmap]. change (w_c (dtw w d)) with (icset_data_type (w_c w) d). rewrite H. reflexivity. Qed.
Lemma dc_amodify : forall f, (forall w d, f (dtw w d) = dtw (f w) d) -> dcom (amodify f).
Proof. intros f H w d. unfold amodify. cbn [dtmap]. rewrite H. reflexivity. Qed.
(** a bind on the whole record: the continuation reads it only where data_type is not *)
Lemma dc_aget_bind : forall {B} (k : iw -> AM B), (forall w d, k (dtw w d) = k w) -> (forall w, dcom (k w)) ->
  dcom (abind aget k).
Proof.
  intros B k H1 H2 w d. change (abind aget k (dtw w d)) with (k (dtw w d) (dtw w d)). change (abind aget k w) with (k w w).
  rewrite H1. apply H2.
Qed.

Lemma dc_PULLBYTE : dcom PULLBYTE.
Proof. intros w d. unfold PULLBYTE. change (w_r (dtw w d)) with (w_r w). destruct (ir_have (w_r w) =? 0); reflexivity. Qed.
Lemma dc_crc_input : forall n, dcom (crc_input n).          Proof. intros n w d. reflexivity. Qed.
Lemma dc_NEEDBITS_k : forall k n, dcom (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply dc_ret|].
  apply dc_bind; [apply dc_gr| intros b]. destruct (b <? n); [apply dc_bind; [exact dc_PULLBYTE| intros _; apply IH]| apply dc_ret].
Qed.
Lemma dc_DECODE_k : forall k p index need, dcom (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD.
  - apply dc_bind; [apply dc_gr | intros h; apply dc_gs].
  - apply dc_bind; [apply dc_gr | intros h]. apply dc_bind; [apply dc_gr | intros b]. apply dc_bind; [apply dc_gs | intros e].
    destruct (need e <=? b); [apply dc_ret|]. apply dc_bind; [exact dc_PULLBYTE | intros _; apply IH].
Qed.

(** the decomposition, InflateIeqFrame.dk_t's with the commuting leaves *)
Ltac dc_hyp := match goal with H : dcom ?a |- dcom ?b => constr_eq a b; exact H end.
Ltac dc_raw :=
  intros [?s [? ? ? ? ? ? ? ? ? ? ?] ?r] ?d; cbv beta; unfold dtw, icset_data_type;
  cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
       ic_data_type ic_msg];
  repeat match goal with |- context [match ?t with _ => _ end] => destruct t end; reflexivity.
Ltac dc_leaf :=
  lazymatch goal with
  | |- dcom (aret _) => apply dc_ret
  | |- dcom aleave => apply dc_leave
  | |- dcom (areturn _) => apply dc_return
  | |- dcom (agets _) => apply dc_agets; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] ?; reflexivity
  | |- dcom (gs _) => apply dc_gs
  | |- dcom (gc _) => apply dc_gc; intros [? ? ? ? ? ? ? ? ? ? ?] ?; reflexivity
  | |- dcom (gr _) => apply dc_gr
  | |- dcom (us _) => apply dc_us
  | |- dcom (ur _) => apply dc_ur
  | |- dcom (uc _) => apply dc_uc; intros [? ? ? ? ? ? ? ? ? ? ?] ?; reflexivity
  | |- dcom PULLBYTE => exact dc_PULLBYTE
  | |- dcom (crc_input _) => apply dc_crc_input
  | |- dcom (NEEDBITS_k _ _) => apply dc_NEEDBITS_k
  | |- dcom (DECODE_k _ _ _ _) => apply dc_DECODE_k
  | |- dcom (amodify _) => apply dc_amodify; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] ?; reflexivity
  | |- dcom (fun _ => _) => dc_raw
  | |- _ => dc_hyp
  end.
Ltac dc_t :=
  repeat first
    [ solve [dc_hyp]
    | match goal with |- dcom (if ?b then _ else _) => destruct b end
    | match goal with |- dcom (match ?t with _ => _ end) => destruct t end
    | lazymatch goal with
      | |- dcom (abind aget _) => apply dc_aget_bind; [intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] ?; reflexivity| intros ?]
      | |- dcom (abind _ _) => apply dc_bind; [| intros ?]
      end
    | solve [dc_leaf]
    | progress unfold NEEDBITS, BITS, HOLD, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad, set_adler_check,
                      CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat, name_like ].

(** inflate_fast never touches data_type *)
Lemma fx_of_dt : forall w d, InflatePad.fx_of (dtw w d) = InflatePad.fx_of w. Proof. reflexivity. Qed.
Lemma f0_of_dt : forall w d, InflatePad.f0_of (dtw w d) = InflatePad.f0_of w. Proof. reflexivity. Qed.
Lemma inflate_fast_dt : forall w d, inflate_fast (dtw w d) = dtw (inflate_fast w) d.
Proof.
  intros w d. rewrite !InflatePad.inflate_fast_eq, fx_of_dt, f0_of_dt.
  change (w_s (dtw w d)) with (w_s w). change (w_r (dtw w d)) with (w_r w).
  change (ic_avail_in (w_c (dtw w d))) with (ic_avail_in (w_c w)).
  change (ic_avail_out (w_c (dtw w d))) with (ic_avail_out (w_c w)).
  change (w_c (dtw w d)) with (icset_data_type (w_c w) d).
  destruct (iterZ _ _ _ _) as [f mm]. unfold InflatePad.fast_fin. destruct mm as [[mode [msg|]]|]; reflexivity.
Qed.
Lemma dc_fastmod : dcom (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcU2DtBlindU ()) [] "##%ip%1p'2g0000g001GS10g002bS11g004=S12g005_S13f0O1O1O1i201wpB0120Q!sT$7=g007[!s3%89S14Q12Q13f!sU$S15f0O2!sD%9IQ10Q11f0O1Q14Q11!sQ&2!t&%f1O2O3i211i!t0$1g009c!sZ$!sS%5O1f0O2O2!s^$4!t4&!s9$1g00:=!s8/6i221d!so$2!u#%O2o").
Qed.

Section ArmsDc.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma dc_arm_DONE : dcom arm_DONE.                    Proof. unfold arm_DONE. dc_t. Qed.
  Lemma dc_arm_HCRC : dcom arm_HCRC.                    Proof. unfold arm_HCRC. dc_t. Qed.
  Lemma dc_arm_COMMENT : dcom arm_COMMENT.              Proof. pose proof dc_arm_HCRC. unfold arm_COMMENT. dc_t. Qed.
  Lemma dc_arm_NAME : dcom arm_NAME.                    Proof. pose proof dc_arm_COMMENT. unfold arm_NAME. dc_t. Qed.
  Lemma dc_arm_EXTRA : dcom arm_EXTRA.                  Proof. pose proof dc_arm_NAME. unfold arm_EXTRA. dc_t. Qed.
  Lemma dc_arm_EXLEN : dcom arm_EXLEN.                  Proof. pose proof dc_arm_EXTRA. unfold arm_EXLEN. dc_t. Qed.
  Lemma dc_arm_OS : dcom arm_OS.                        Proof. pose proof dc_arm_EXLEN. unfold arm_OS. dc_t. Qed.
  Lemma dc_arm_TIME : dcom arm_TIME.                    Proof. pose proof dc_arm_OS. unfold arm_TIME. dc_t. Qed.
  Lemma dc_arm_FLAGS : dcom arm_FLAGS.                  Proof. pose proof dc_arm_TIME. unfold arm_FLAGS. dc_t. Qed.
  Lemma dc_arm_BAD : dcom arm_BAD.                      Proof. unfold arm_BAD. dc_t. Qed.
  Lemma dc_arm_MEM : dcom arm_MEM.                      Proof. unfold arm_MEM. dc_t. Qed.
  Lemma dc_arm_SYNC : dcom arm_SYNC.                    Proof. unfold arm_SYNC. dc_t. Qed.
  Lemma dc_arm_LENGTH : dcom arm_LENGTH.                Proof. pose proof dc_arm_DONE. unfold arm_LENGTH. dc_t. Qed.
  Lemma dc_arm_CHECK : dcom arm_CHECK.                  Proof. pose proof dc_arm_LENGTH. unfold arm_CHECK. dc_t. Qed.
  Lemma dc_arm_COPY : dcom arm_COPY.                    Proof. unfold arm_COPY. dc_t. Qed.
  Lemma dc_arm_COPY_ : dcom arm_COPY_.                  Proof. pose proof dc_arm_COPY. unfold arm_COPY_. dc_t. Qed.
  Lemma dc_arm_STORED : dcom (arm_STORED iv flush).     Proof. pose proof dc_arm_COPY_. unfold arm_STORED. dc_t. Qed.
  Lemma dc_arm_TYPEDO : dcom (arm_TYPEDO iv flush).     Proof. unfold arm_TYPEDO. dc_t. Qed.
  Lemma dc_arm_TYPE : dcom (arm_TYPE iv flush).         Proof. pose proof dc_arm_TYPEDO. unfold arm_TYPE. dc_t. Qed.
  Lemma dc_arm_DICT : dcom (arm_DICT iv flush).         Proof. pose proof dc_arm_TYPE. unfold arm_DICT. dc_t. Qed.
  Lemma dc_arm_DICTID : dcom (arm_DICTID iv flush).     Proof. pose proof dc_arm_DICT. unfold arm_DICTID. dc_t. Qed.
  Lemma dc_arm_HEAD : dcom (arm_HEAD iv).               Proof. unfold arm_HEAD. dc_t. Qed.
  Lemma dc_arm_LIT : dcom arm_LIT.                      Proof. unfold arm_LIT. dc_t. Qed.
  Lemma dc_arm_MATCH : dcom (arm_MATCH iv).             Proof. unfold arm_MATCH. dc_t. Qed.
  Lemma dc_arm_DISTEXT : dcom (arm_DISTEXT iv).         Proof. pose proof dc_arm_MATCH. unfold arm_DISTEXT. dc_t. Qed.
  Lemma dc_arm_DIST : dcom (arm_DIST iv).               Proof. pose proof dc_arm_DISTEXT. unfold arm_DIST. dc_t. Qed.
  Lemma dc_arm_LENEXT : dcom (arm_LENEXT iv).           Proof. pose proof dc_arm_DIST. unfold arm_LENEXT. dc_t. Qed.
  Lemma dc_lenlens_while1 : forall k, dcom (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; dc_t. Qed.
  Lemma dc_lenlens_while2 : forall k, dcom (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; dc_t. Qed.
  Lemma dc_codelens_body : dcom codelens_body.          Proof. unfold codelens_body. dc_t. Qed.
  Lemma dc_codelens_while : forall k, dcom (codelens_while k).
  Proof. pose proof dc_codelens_body. induction k as [|k IH]; cbn [codelens_while]; dc_t. Qed.
  Lemma dc_arm_LEN : dcom (arm_LEN iv).
  Proof. pose proof dc_arm_LENEXT. pose proof dc_fastmod. unfold arm_LEN. dc_t. Qed.
  Lemma dc_arm_LEN_ : dcom (arm_LEN_ iv).               Proof. pose proof dc_arm_LEN. unfold arm_LEN_. dc_t. Qed.
  Lemma dc_arm_CODELENS : dcom (arm_CODELENS iv flush).
  Proof. pose proof dc_arm_LEN_. pose proof (dc_codelens_while 321). unfold arm_CODELENS. dc_t. Qed.
  Lemma dc_arm_LENLENS : dcom (arm_LENLENS iv flush).
  Proof. pose proof dc_arm_CODELENS. pose proof (dc_lenlens_while1 19). pose proof (dc_lenlens_while2 19). unfold arm_LENLENS. dc_t. Qed.
  Lemma dc_arm_TABLE : dcom (arm_TABLE iv flush).       Proof. pose proof dc_arm_LENLENS. unfold arm_TABLE. dc_t. Qed.

  Lemma dc_dispatch : dcom (dispatch iv flush).
  Proof.
    pose proof dc_arm_HEAD. pose proof dc_arm_FLAGS. pose proof dc_arm_TIME. pose proof dc_arm_OS. pose proof dc_arm_EXLEN.
    pose proof dc_arm_EXTRA. pose proof dc_arm_NAME. pose proof dc_arm_COMMENT. pose proof dc_arm_HCRC.
    pose proof dc_arm_DICTID. pose proof dc_arm_DICT. pose proof dc_arm_TYPE. pose proof dc_arm_TYPEDO.
    pose proof dc_arm_STORED. pose proof dc_arm_COPY_. pose proof dc_arm_COPY. pose proof dc_arm_TABLE.
    pose proof dc_arm_LENLENS. pose proof dc_arm_CODELENS. pose proof dc_arm_LEN_. pose proof dc_arm_LEN.
    pose proof dc_arm_LENEXT. pose proof dc_arm_DIST. pose proof dc_arm_DISTEXT. pose proof dc_arm_MATCH.
    pose proof dc_arm_LIT. pose proof dc_arm_CHECK. pose proof dc_arm_LENGTH. pose proof dc_arm_DONE.
    pose proof dc_arm_BAD. pose proof dc_arm_MEM. pose proof dc_arm_SYNC.
    unfold dispatch. dc_t.
  Qed.
End ArmsDc.
