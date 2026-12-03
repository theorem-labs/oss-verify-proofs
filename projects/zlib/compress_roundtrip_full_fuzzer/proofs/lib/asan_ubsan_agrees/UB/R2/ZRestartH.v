(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestartH — layer 3 for the gzip header: EXTRA, NAME, COMMENT and FLAGS -> TIME -> OS -> EXLEN
      (       ,           ; pc-inflate's S2 split (a) and (b),           item 4)

    Each theorem is R2/ZRestart2's [RXP X P m] (pc-inflate's        spec): if arm [m] (mode [X]) leaves from [Ws]
    at [V'], the next dispatch from [V'] with the big run's extra input and room ([partner dI dO W V']) answers what
    [m] answers on the big run [W]:
    [RX_FLAGS], [RX_TIME], [RX_OS], [RX_EXLEN], [RX_NAME], [RX_COMMENT] at [PC], and [RX_EXTRA] at [PE].
    - [PC w := BitsOK w /\ InB w]: [InB] says the unread input window [ir_next, ir_next + ir_have) holds bytes
      (< 256), the premise of the header CRC's composition [UB.R2.ZHistCK.icrc32_upd_app]; the arms before NAME / COMMENT
      carry it to them.
    - [PE w := PC w /\ (FEXTRA set -> 0 <= is_length < 2^32)]: EXTRA's count (ZHistHD.PE's second conjunct, with
      the 32-bit bound layer 1's [extra_block_at] takes).
    - NAME / COMMENT leave after a partial scan when the input runs out before the zero; the restart scans on
      ([scan_cont]) and the header CRC composes.
    - EXTRA leaves after a partial skip; the restart skips the rest.
    - FLAGS, TIME, OS, EXLEN leave in their own NEEDBITS ([nb_restart]) or in the arm they chain into. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** The preconditions *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition InB (w : iw) : Prop :=
  forall i, ir_next (w_r w) <= i < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) i < 256.

Definition PC (w : iw) : Prop := BitsOK w /\ InB w.

Definition PE (w : iw) : Prop :=
  BitsOK w /\ InB w /\ (Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w) < 2 ^ 32).

(** The working form inside the proofs: [InB] with [have]'s 32-bit range, which [More] gives. *)
(* U twin: no upper bound (U's PULLBYTE and name_like do not wrap have; More no longer bounds the big call's have) *)
Definition IBw (w : iw) : Prop := 0 <= ir_have (w_r w) /\
  forall i, ir_next (w_r w) <= i < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) i < 256.

Lemma ib_of : forall dI dO Ws W, More dI dO Ws W -> InB Ws -> IBw Ws.
Proof.
  intros dI dO Ws W M H. pose proof M as M'. more_open M'. split; [lia | exact H].
Qed.

Lemma inb_of : forall w, IBw w -> InB w. Proof. intros w (_ & H). exact H. Qed.

Lemma pull_ib : forall w w1, PULLBYTE w = ARun tt w1 -> IBw w -> IBw w1 /\ w_s w1 = w_s w.
Proof.
  intros w w1 E (Hh & Hb). destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [H0|H0].
  { rewrite (pull_leave w H0) in E. discriminate E. }
  assert (E1 : (ir_have (w_r w) - 1) = ir_have (w_r w) - 1) by (try apply wrap32_id; lia).
  rewrite (pull_eq w H0) in E. injection E as <-. unfold IBw, pull_regs. cbn [w_r w_c w_s wset_r ir_next ir_have].
  try rewrite E1. split; [| reflexivity]. split; [lia|]. intros i Hi. apply Hb. lia.
Qed.

Lemma nb_ib : forall k n w w1, NEEDBITS_k k n w = ARun tt w1 -> IBw w -> IBw w1 /\ w_s w1 = w_s w.
Proof.
  induction k as [|k IH]; intros n w w1 E H.
  - cbv [NEEDBITS_k aret] in E. injection E as <-. split; [exact H | reflexivity].
  - rewrite nb_unfold in E. destruct (ir_bits (w_r w) <? n).
    + destruct (PULLBYTE w) as [[] w2 | w2 | rc w2] eqn:P; try discriminate E.
      destruct (pull_ib w w2 P H) as (H2 & S2). destruct (IH n w2 w1 E H2) as (H1 & S1).
      split; [exact H1 | rewrite S1; exact S2].
    + injection E as <-. split; [exact H | reflexivity].
Qed.

(** ** Records *)

Lemma iw_ext : forall a b : iw, w_s a = w_s b -> w_c a = w_c b -> w_r a = w_r b -> a = b.
Proof. intros [sa ca ra] [sb cb rb]. cbn. intros -> -> ->. reflexivity. Qed.

Lemma ir_ext : forall a b : iregs, ir_next a = ir_next b -> ir_have a = ir_have b -> ir_put a = ir_put b ->
  ir_left a = ir_left b -> ir_hold a = ir_hold b -> ir_bits a = ir_bits b -> ir_in a = ir_in b -> ir_out a = ir_out b ->
  ir_ret a = ir_ret b -> a = b.
Proof. intros [] []. cbn. intros. subst. reflexivity. Qed.

(** One register field of a restart against the big run's: the [More] equations, then arithmetic. *)
End RtBudS.
Ltac regs_close Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt :=
  rewrite ?Hnx, ?Hhv, ?Hpt, ?Hlf, ?Hhd, ?Hbt, ?Hin, ?Hou, ?Hrt;
  first [ reflexivity | lia
        | (rewrite ?Z.add_0_r, ?Z.sub_diag; reflexivity)
        | (rewrite Z.sub_diag; change (wrap32 0) with 0; f_equal; lia)
        | (f_equal; lia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma partner_s : forall dI dO W V, w_s (partner dI dO W V) = w_s V. Proof. reflexivity. Qed.
Lemma partner_input : forall dI dO W V, ic_input (w_c (partner dI dO W V)) = ic_input (w_c W). Proof. reflexivity. Qed.
Lemma partner_next : forall dI dO W V, ir_next (w_r (partner dI dO W V)) = ir_next (w_r V). Proof. reflexivity. Qed.
Lemma partner_have : forall dI dO W V, ir_have (w_r (partner dI dO W V)) = ir_have (w_r V) + dI.
Proof. reflexivity. Qed.
Lemma partner_wset_s : forall dI dO W V s, partner dI dO W (wset_s V s) = wset_s (partner dI dO W V) s.
Proof. reflexivity. Qed.

Lemma hcrc_check : forall s ck, hcrc_on (iset_check s ck) = hcrc_on s. Proof. reflexivity. Qed.
Lemma check_check : forall s a b, iset_check (iset_check s a) b = iset_check s b. Proof. reflexivity. Qed.

(** The icall of [partner .. W V] is [W]'s when [V]'s counters are [W]'s. *)
Lemma partner_c_more : forall dI dO Ws W V, More dI dO Ws W -> w_c V = w_c Ws -> w_c (partner dI dO W V) = w_c W.
Proof.
  intros dI dO Ws W V M EV. pose proof M as M'. more_open M'. unfold partner. cbn [w_c]. rewrite EV.
  rewrite <- Hti, <- Hto, <- Had, <- Hdt, <- Hms. destruct (w_c W). reflexivity.
Qed.

(** ** The zero scan, continued past the end of a scan that found no zero *)

(* U twin: no upper bound (the U scan_zero does not wrap); the premise count is kept *)
Lemma scan_cont : forall inS inW next h d l, 0 < h -> 0 <= d -> 0 <= h + d ->
  scan_zero inS next h = (h, l) -> l <> 0 ->
  (forall i, next <= i < next + h -> arr_get inW i = arr_get inS i) ->
  scan_zero inW next (h + d) =
    if d =? 0 then (h, l) else (h + fst (scan_zero inW (next + h) d), snd (scan_zero inW (next + h) d)).
Proof.
  intros inS inW next h d l Hh Hd Hhd ES L0 Ag.
  pose proof (scan_facts inS next h ltac:(lia)) as (A1 & A2 & A3 & A4). rewrite ES in A1, A2, A3, A4.
  cbn [fst snd] in A1, A2, A3, A4.
  assert (NZ : forall i, 0 <= i < h -> arr_get inW (next + i) <> 0).
  { intros i Hi. rewrite Ag by lia. destruct (Z.eq_dec i (h - 1)) as [->|Ne].
    - replace (next + (h - 1)) with (next + h - 1) by lia. rewrite <- A2. exact L0.
    - apply A3. lia. }
  pose proof (scan_facts inW next (h + d) ltac:(lia)) as (B1 & B2 & B3 & B4).
  destruct (scan_zero inW next (h + d)) as [cW lW]. cbn [fst snd] in B1, B2, B3, B4.
  destruct (Z.eqb_spec d 0) as [D0|D0].
  - subst d. rewrite Z.add_0_r in *.
    assert (cW = h).
    { destruct B4 as [B4|B4]; [| exact B4]. destruct (Z.eq_dec cW h) as [E|Ne]; [exact E|].
      exfalso. apply (NZ (cW - 1)); [lia|]. replace (next + (cW - 1)) with (next + cW - 1) by lia. rewrite <- B2.
      exact B4. }
    subst cW. f_equal. rewrite B2. rewrite Ag by lia. symmetry. exact A2.
  - pose proof (scan_facts inW (next + h) d ltac:(lia)) as (C1 & C2 & C3 & C4).
    destruct (scan_zero inW (next + h) d) as [c2 l2]. cbn [fst snd] in C1, C2, C3, C4 |- *.
    assert (Ec : cW = h + c2).
    { destruct (Z.lt_total cW (h + c2)) as [Lt | [Eq | Gt]]; [| exact Eq |].
      - exfalso. destruct B4 as [B4 | B4]; [| lia].
        destruct (Z.lt_ge_cases (cW - 1) h) as [Lh|Gh].
        + apply (NZ (cW - 1)); [lia|]. replace (next + (cW - 1)) with (next + cW - 1) by lia. rewrite <- B2. exact B4.
        + apply (C3 (cW - 1 - h)); [lia|]. replace (next + h + (cW - 1 - h)) with (next + cW - 1) by lia.
          rewrite <- B2. exact B4.
      - exfalso. destruct C4 as [C4 | C4]; [| lia].
        apply (B3 (h + c2 - 1)); [lia|]. replace (next + (h + c2 - 1)) with (next + h + c2 - 1) by lia.
        rewrite <- C2. exact C4. }
    subst cW. f_equal. rewrite B2, C2. f_equal. lia.
Qed.

(** ** NAME / COMMENT's scan in closed form *)

Definition nl_post (w : iw) (c : Z) : iw :=
  wset_r (if hcrc_on (w_s w)
          then wset_s w (iset_check (w_s w)
                           (icrc32_upd (is_check (w_s w)) (arr_slice (ic_input (w_c w)) (ir_next (w_r w)) c)))
          else w)
         (irset_next (irset_have (w_r w) ((ir_have (w_r w) - c))) (ir_next (w_r w) + c)).

Lemma name_like_eq : forall flag w, name_like flag w =
  if negb (Z.land (is_flags (w_s w)) flag =? 0) then
    if ir_have (w_r w) =? 0 then ARun false w
    else ARun (snd (scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w))) =? 0)
              (nl_post w (fst (scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w)))))
  else ARun true w.
Proof.
  intros flag w. unfold name_like, nl_post. cbv [abind gs gr aget aret crc_input ur].
  destruct (negb (Z.land (is_flags (w_s w)) flag =? 0)); [| reflexivity].
  destruct (ir_have (w_r w) =? 0); [reflexivity|].
  destruct (scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w))) as [c len]. cbn [fst snd].
  destruct (hcrc_on (w_s w)); destruct (len =? 0); reflexivity.
Qed.

Lemma nl_s : forall w c, w_s (nl_post w c) = if hcrc_on (w_s w)
  then iset_check (w_s w) (icrc32_upd (is_check (w_s w)) (arr_slice (ic_input (w_c w)) (ir_next (w_r w)) c))
  else w_s w.
Proof. intros w c. unfold nl_post. destruct (hcrc_on (w_s w)); reflexivity. Qed.
Lemma nl_c : forall w c, w_c (nl_post w c) = w_c w.
Proof. intros w c. unfold nl_post. destruct (hcrc_on (w_s w)); reflexivity. Qed.
Lemma nl_r : forall w c, w_r (nl_post w c) =
  irset_next (irset_have (w_r w) ((ir_have (w_r w) - c))) (ir_next (w_r w) + c).
Proof. intros w c. unfold nl_post. destruct (hcrc_on (w_s w)); reflexivity. Qed.

Lemma nl_fields : forall w c,
  is_mode (w_s (nl_post w c)) = is_mode (w_s w) /\ is_flags (w_s (nl_post w c)) = is_flags (w_s w)
  /\ is_length (w_s (nl_post w c)) = is_length (w_s w) /\ hcrc_on (w_s (nl_post w c)) = hcrc_on (w_s w)
  /\ ir_bits (w_r (nl_post w c)) = ir_bits (w_r w).
Proof.
  intros w c. rewrite nl_s, nl_r. destruct (hcrc_on (w_s w)) eqn:Hc; cbv beta iota; (repeat split);
    try (rewrite hcrc_check; exact Hc); try exact Hc.
Qed.

Lemma nl_ib : forall w c, 0 <= c <= ir_have (w_r w) -> IBw w -> IBw (nl_post w c).
Proof.
  intros w c Hc (Hh & Hb). unfold IBw. rewrite nl_r, nl_c. cbn [ir_next ir_have irset_next irset_have].
  rewrite ?wrap32_id by lia. split; [lia|]. intros i Hi. apply Hb. lia.
Qed.

(** What a NAME / COMMENT scan keeps. *)
Lemma name_like_run : forall flag w b w1, name_like flag w = ARun b w1 -> IBw w ->
  IBw w1 /\ is_mode (w_s w1) = is_mode (w_s w) /\ is_length (w_s w1) = is_length (w_s w)
  /\ ir_bits (w_r w1) = ir_bits (w_r w).
Proof.
  intros flag w b w1 E H. rewrite name_like_eq in E.
  destruct (negb (Z.land (is_flags (w_s w)) flag =? 0)); [| injection E as _ <-; split; [exact H | repeat split]].
  destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [H0|H0]; [injection E as _ <-; split; [exact H | repeat split]|].
  pose proof H as (Hh & _).
  pose proof (scan_facts (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w)) ltac:(lia)) as (A1 & _).
  injection E as _ <-. destruct (nl_fields w (fst (scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w)))))
    as (F1 & _ & F3 & _ & F5).
  split; [apply nl_ib; [lia | exact H]|]. split; [exact F1|]. split; [exact F3 | exact F5].
Qed.

Lemma WC_name_like : forall flag, WCk (name_like flag).
Proof.
  intros flag w x w1 E. rewrite name_like_eq in E.
  destruct (negb (Z.land (is_flags (w_s w)) flag =? 0)); [| injection E as _ <-; reflexivity].
  destruct (ir_have (w_r w) =? 0); [injection E as _ <-; reflexivity|]. injection E as _ <-. apply nl_c.
Qed.

(** The restart of a scan that ran out: the restarted scan, at [W]'s input, ends where [W]'s scan ends. *)
Lemma nl_restart0 : forall dI dO Ws W, More dI dO Ws W -> dI = 0 -> IBw Ws ->
  partner dI dO W (nl_post Ws (ir_have (w_r Ws))) = nl_post W (ir_have (w_r Ws)).
Proof.
  intros dI dO Ws W M D0 Hib. pose proof M as M'. more_open M'. subst dI.
  apply iw_ext.
  - rewrite partner_s, !nl_s. rewrite Hs. destruct (hcrc_on (w_s Ws)); [| reflexivity].
    rewrite Hnx. f_equal. f_equal. apply arr_slice_agree; [lia|]. intros i Hi. symmetry. apply Hip. lia.
  - rewrite (partner_c_more 0 dO Ws W _ M (nl_c _ _)). symmetry. apply nl_c.
  - rewrite nl_r. unfold partner. cbn [w_r]. rewrite nl_r.
    apply ir_ext; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_next irset_have];
      regs_close Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt.
Qed.

Lemma nl_restart : forall dI dO Ws W c2, More dI dO Ws W -> IBw Ws -> 0 <= c2 ->
  nl_post (partner dI dO W (nl_post Ws (ir_have (w_r Ws)))) c2 = nl_post W (ir_have (w_r Ws) + c2).
Proof.
  intros dI dO Ws W c2 M Hib Hc2. pose proof M as M'. more_open M'. pose proof Hib as (Hh & Hb).
  set (h := ir_have (w_r Ws)) in *.
  assert (Esl : arr_slice (ic_input (w_c W)) (ir_next (w_r W)) h = arr_slice (ic_input (w_c Ws)) (ir_next (w_r Ws)) h).
  { rewrite Hnx. apply arr_slice_agree; [lia|]. intros i Hi. apply Hip. lia. }
  apply iw_ext.
  - rewrite !nl_s, partner_s, nl_s, partner_input, partner_next, nl_r. cbn [ir_next irset_next irset_have].
    rewrite Hs. destruct (hcrc_on (w_s Ws)) eqn:Hc.
    + rewrite hcrc_check, Hc, check_check. f_equal. cbn [is_check iset_check].
      rewrite icrc32_upd_app.
      2: { apply slice_bytes; [lia|]. intros i Hi. apply Hb. lia. }
      rewrite Hnx, (slice_split (ic_input (w_c W)) (ir_next (w_r Ws)) h c2) by lia. f_equal. f_equal.
      rewrite Hnx in Esl. exact (eq_sym Esl).
    + rewrite Hc. reflexivity.
  - rewrite !nl_c. rewrite (partner_c_more dI dO Ws W _ M (nl_c _ _)). reflexivity.
  - rewrite !nl_r. unfold partner. cbn [w_r]. rewrite nl_r.
    apply ir_ext; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_next irset_have];
      regs_close Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt.
Qed.

Lemma name_like_restart : forall flag dI dO Ws W V', More dI dO Ws W -> IBw Ws ->
  name_like flag Ws = ARun false V' -> name_like flag (partner dI dO W V') = name_like flag W.
Proof.
  intros flag dI dO Ws W V' M Hib E. pose proof M as M'. more_open M'. pose proof Hib as (Hh & Hb).
  rewrite name_like_eq in E.
  destruct (negb (Z.land (is_flags (w_s Ws)) flag =? 0)) eqn:F; [| discriminate E].
  destruct (Z.eqb_spec (ir_have (w_r Ws)) 0) as [H0|H0].
  { injection E as <-. rewrite (partner_more_eq dI dO Ws W M). reflexivity. }
  pose proof (scan_facts (ic_input (w_c Ws)) (ir_next (w_r Ws)) (ir_have (w_r Ws)) ltac:(lia)) as (A1 & A2 & A3 & A4).
  destruct (scan_zero (ic_input (w_c Ws)) (ir_next (w_r Ws)) (ir_have (w_r Ws))) as [c l] eqn:Esc.
  cbn [fst snd] in A1, A2, A3, A4, E.
  destruct (Z.eqb_spec l 0) as [L0|L0]; [discriminate E|]. injection E as <-.
  assert (Ec : c = ir_have (w_r Ws)) by (destruct A4; [contradiction | assumption]). subst c.
  set (h := ir_have (w_r Ws)) in *.
  destruct (nl_fields Ws h) as (_ & Ff & _ & _ & _).
  rewrite !name_like_eq. rewrite partner_s, Ff, Hs, F, partner_have.
  rewrite nl_r. cbn [ir_have irset_next irset_have]. fold h. rewrite Z.sub_diag. change (wrap32 0) with 0.
  rewrite Z.add_0_l, Hhv. fold h.
  destruct (Z.eqb_spec (h + dI) 0) as [X|_]; [lia|].
  rewrite partner_input, partner_next, nl_r, Hnx. cbn [ir_next irset_next irset_have]. fold h.
  pose proof (scan_cont (ic_input (w_c Ws)) (ic_input (w_c W)) (ir_next (w_r Ws)) h dI l ltac:(lia) HdI
                ltac:(lia) Esc L0 ltac:(intros i Hi; rewrite <- Hnx in Hi; apply Hip; lia)) as SC.
  rewrite SC.
  destruct (Z.eqb_spec dI 0) as [D0|D0].
  - cbn [fst snd]. destruct (Z.eqb_spec l 0) as [X|_]; [contradiction|].
    f_equal. exact (nl_restart0 dI dO Ws W M D0 Hib).
  - pose proof (scan_facts (ic_input (w_c W)) (ir_next (w_r Ws) + h) dI ltac:(lia)) as (C1 & _).
    cbn [fst snd]. f_equal. apply (nl_restart dI dO Ws W _ M Hib). lia.
Qed.

(** ** COMMENT and NAME *)

Definition K_CM (ok : bool) : AM unit := if ok then set_mode HCRC ;; arm_HCRC else aleave.
Definition K_NM (ok : bool) : AM unit :=
  if ok then us (fun s => iset_length s 0) ;; set_mode COMMENT ;; arm_COMMENT else aleave.

Lemma arm_COMMENT_eq : forall w, arm_COMMENT w = abind (name_like 4096) K_CM w. Proof. reflexivity. Qed.
Lemma arm_NAME_eq : forall w, arm_NAME w = abind (name_like 2048) K_NM w. Proof. reflexivity. Qed.

Lemma RXP_peel_nl : forall flag (REST : bool -> AM unit) dI dO Ws W V' Ws1,
  More dI dO Ws W -> name_like flag Ws = ARun true Ws1 ->
  (forall W1, More dI dO Ws1 W1 -> dispatch ivar_slow NF (partner dI dO W1 V') = REST true W1) ->
  dispatch ivar_slow NF (partner dI dO W V') = abind (name_like flag) REST W.
Proof.
  intros flag REST dI dO Ws W V' Ws1 M E H.
  destruct (name_like_more flag dI dO Ws W M) as (N1 & _ & _ & _). destruct (N1 Ws1 E) as (W1 & EW & M1).
  rewrite (partner_icall dI dO W W1 V' (eq_sym (WC_name_like flag W true W1 EW))), (H W1 M1).
  rewrite abind_run, EW. reflexivity.
Qed.

(** A scan that ran out, restarted. *)
Lemma nl_leave_restart : forall flag (K : bool -> AM unit) X dI dO Ws W V',
  (forall w, sel NF X w = abind (name_like flag) K w) -> More dI dO Ws W -> IBw Ws -> is_mode (w_s Ws) = X ->
  name_like flag Ws = ARun false V' -> dispatch ivar_slow NF (partner dI dO W V') = abind (name_like flag) K W.
Proof.
  intros flag K X dI dO Ws W V' HX M Hib Hm EN.
  destruct (name_like_run flag Ws false V' EN Hib) as (_ & Hm' & _).
  rewrite (disp_at _ X) by (rewrite partner_s, Hm'; exact Hm). rewrite HX.
  unfold abind. rewrite (name_like_restart flag dI dO Ws W V' M Hib EN). reflexivity.
Qed.

Theorem RX_COMMENT : RXP COMMENT PC arm_COMMENT.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  rewrite arm_COMMENT_eq in E. apply bind_leave in E. destruct E as [E | (ok & Ws1 & EN & E2)].
  { exfalso. destruct (name_like_more 4096 dI dO Ws W M) as (_ & _ & N3 & _). exact (N3 V' E). }
  destruct (name_like_run 4096 Ws ok Ws1 EN Hib) as (Hib1 & Hm1 & HL1 & Hb1).
  rewrite arm_COMMENT_eq. destruct ok.
  - apply (RXP_peel_nl 4096 K_CM dI dO Ws W V' Ws1 M EN). intros W1 M1. unfold K_CM.
    apply (RXP_last HCRC BitsOK arm_HCRC dI dO Ws1 W1 V' (RXP_of_RX _ _ RX_HCRC) M1); [| exact E2].
    unfold BitsOK. cbn [w_r wset_s]. rewrite Hb1. exact Hb.
  - cbv [K_CM aleave] in E2. injection E2 as <-.
    exact (nl_leave_restart 4096 K_CM COMMENT dI dO Ws W Ws1 (fun w => eq_refl) M Hib Hm EN).
Qed.

Theorem RX_NAME : RXP NAME PC arm_NAME.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  rewrite arm_NAME_eq in E. apply bind_leave in E. destruct E as [E | (ok & Ws1 & EN & E2)].
  { exfalso. destruct (name_like_more 2048 dI dO Ws W M) as (_ & _ & N3 & _). exact (N3 V' E). }
  destruct (name_like_run 2048 Ws ok Ws1 EN Hib) as (Hib1 & Hm1 & HL1 & Hb1).
  rewrite arm_NAME_eq. destruct ok.
  - apply (RXP_peel_nl 2048 K_NM dI dO Ws W V' Ws1 M EN). intros W1 M1. unfold K_NM.
    apply (RXP_peel (us (fun s => iset_length s 0)) _ dI dO Ws1 W1 V' tt (wset_s Ws1 (iset_length (w_s Ws1) 0)));
      [apply MonoA_us | wc6 | exact M1 | reflexivity |].
    intros W2 M2.
    apply (RXP_last COMMENT PC arm_COMMENT dI dO _ W2 V' RX_COMMENT M2); [| exact E2].
    split.
    + unfold BitsOK. cbn [w_r wset_s]. rewrite Hb1. exact Hb.
    + exact (inb_of _ Hib1).
  - cbv [K_NM aleave] in E2. injection E2 as <-.
    exact (nl_leave_restart 2048 K_NM NAME dI dO Ws W Ws1 (fun w => eq_refl) M Hib Hm EN).
Qed.

(** ** EXTRA's skip in closed form *)

Definition ex_c (w : iw) : Z := if ir_have (w_r w) <? is_length (w_s w) then ir_have (w_r w) else is_length (w_s w).

Definition ex_post (w : iw) (c : Z) : iw :=
  wset_s (nl_post w c) (iset_length (w_s (nl_post w c)) (wrap32 (is_length (w_s w) - c))).

Lemma extra_eq : forall w, extra_blk (w_s w) w =
  if negb (Z.land (is_flags (w_s w)) 1024 =? 0) then
    if negb (ex_c w =? 0)
    then ARun (if negb (wrap32 (is_length (w_s w) - ex_c w) =? 0) then false else true) (ex_post w (ex_c w))
    else ARun (if negb (is_length (w_s w) =? 0) then false else true) w
  else ARun true w.
Proof.
  intros w. unfold extra_blk, ex_post, nl_post, ex_c. cbv [abind gs gr aret crc_input ur us].
  destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)); [| reflexivity].
  destruct (negb ((if ir_have (w_r w) <? is_length (w_s w) then ir_have (w_r w) else is_length (w_s w)) =? 0)).
  - destruct (hcrc_on (w_s w)); cbn [w_s wset_s wset_r is_length iset_length iset_check];
      match goal with |- context [negb (?x =? 0)] => destruct (negb (x =? 0)) end; reflexivity.
  - destruct (negb (is_length (w_s w) =? 0)); reflexivity.
Qed.

Lemma hcrc_len : forall s x, hcrc_on (iset_length s x) = hcrc_on s. Proof. reflexivity. Qed.

Lemma nl_post_len : forall Q x c,
  nl_post (wset_s Q (iset_length (w_s Q) x)) c = wset_s (nl_post Q c) (iset_length (w_s (nl_post Q c)) x).
Proof.
  intros Q x c. unfold nl_post. cbn [w_s w_c w_r wset_s wset_r]. rewrite hcrc_len.
  destruct (hcrc_on (w_s Q)); reflexivity.
Qed.

Lemma ex_fields : forall w c,
  w_c (ex_post w c) = w_c w /\ w_r (ex_post w c) = w_r (nl_post w c)
  /\ is_mode (w_s (ex_post w c)) = is_mode (w_s w) /\ is_flags (w_s (ex_post w c)) = is_flags (w_s w).
Proof.
  intros w c. destruct (nl_fields w c) as (F1 & F2 & _ & _ & _). unfold ex_post. cbn [w_c w_r w_s wset_s].
  rewrite nl_c. split; [reflexivity|]. split; [reflexivity|]. split; [exact F1 | exact F2].
Qed.

Lemma ex_c_range : forall w, 0 <= is_length (w_s w) -> 0 <= ir_have (w_r w) ->
  0 <= ex_c w <= ir_have (w_r w) /\ ex_c w <= is_length (w_s w).
Proof. intros w HL Hh. unfold ex_c. destruct (Z.ltb_spec (ir_have (w_r w)) (is_length (w_s w))); lia. Qed.

Lemma flag_set : forall x, negb (Z.land x 1024 =? 0) = true -> Z.land x 1024 <> 0.
Proof. intros x F. apply negb_true_iff, Z.eqb_neq in F. exact F. Qed.

Lemma extra_noleave : forall w w', extra_blk (w_s w) w <> ALeave w'.
Proof.
  intros w w' E. rewrite extra_eq in E.
  destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)); [destruct (negb (ex_c w =? 0)) |]; discriminate E.
Qed.

(** What EXTRA's skip keeps. *)
Lemma extra_run : forall w b w1, extra_blk (w_s w) w = ARun b w1 -> IBw w ->
  (Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w) < 2 ^ 32) ->
  IBw w1 /\ is_mode (w_s w1) = is_mode (w_s w) /\ ir_bits (w_r w1) = ir_bits (w_r w) /\ w_c w1 = w_c w.
Proof.
  intros w b w1 E H HLc. pose proof H as (Hh & _). rewrite extra_eq in E.
  destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)) eqn:F;
    [| injection E as _ <-; split; [exact H | repeat split]].
  pose proof (HLc (flag_set _ F)) as HL.
  destruct (negb (ex_c w =? 0)); [| injection E as _ <-; split; [exact H | repeat split]].
  injection E as _ <-. destruct (ex_fields w (ex_c w)) as (C1 & R1 & M1 & _).
  destruct (nl_fields w (ex_c w)) as (_ & _ & _ & _ & B1).
  destruct (ex_c_range w ltac:(lia) ltac:(lia)) as (Hc & _).
  pose proof (nl_ib w (ex_c w) Hc H) as (IB1 & IB2).
  split; [| split; [exact M1 | split; [rewrite R1; exact B1 | exact C1]]].
  unfold IBw. rewrite R1, C1. rewrite nl_c in IB2. split; [exact IB1 | exact IB2].
Qed.

Lemma WC_extra : forall w b w1, extra_blk (w_s w) w = ARun b w1 -> w_c w1 = w_c w.
Proof.
  intros w b w1 E. rewrite extra_eq in E.
  destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)); [| injection E as _ <-; reflexivity].
  destruct (negb (ex_c w =? 0)); [| injection E as _ <-; reflexivity].
  injection E as _ <-. exact (proj1 (ex_fields w (ex_c w))).
Qed.

(** The restart of a skip that ran out: the restarted skip ends where [W]'s skip ends. *)
Lemma extra_restart : forall dI dO Ws W V', More dI dO Ws W -> IBw Ws ->
  (Z.land (is_flags (w_s Ws)) 1024 <> 0 -> 0 <= is_length (w_s Ws) < 2 ^ 32) ->
  extra_blk (w_s Ws) Ws = ARun false V' ->
  extra_blk (w_s (partner dI dO W V')) (partner dI dO W V') = extra_blk (w_s W) W.
Proof.
  intros dI dO Ws W V' M Hib HLc E. pose proof M as M'. more_open M'. pose proof Hib as (Hh & Hb).
  rewrite extra_eq in E. destruct (negb (Z.land (is_flags (w_s Ws)) 1024 =? 0)) eqn:F; [| discriminate E].
  pose proof (HLc (flag_set _ F)) as HL.
  unfold ex_c in E.
  destruct (Z.ltb_spec (ir_have (w_r Ws)) (is_length (w_s Ws))) as [Lt|Ge]; cbv beta iota in E.
  2: { exfalso. rewrite Z.sub_diag in E. change (wrap32 0) with 0 in E.
       destruct (is_length (w_s Ws) =? 0); cbn in E; discriminate E. }
  destruct (Z.eqb_spec (ir_have (w_r Ws)) 0) as [H0|H0].
  { rewrite H0 in E. cbn [negb Z.eqb] in E. injection E as _ <-. rewrite (partner_more_eq dI dO Ws W M). reflexivity. }
  cbn [negb] in E. injection E as Eb <-.
  set (h := ir_have (w_r Ws)) in *. set (L := is_length (w_s Ws)) in *.
  set (Q := partner dI dO W (nl_post Ws h)).
  assert (EP : partner dI dO W (ex_post Ws h) = wset_s Q (iset_length (w_s Q) (wrap32 (L - h))))
    by (unfold ex_post; rewrite partner_wset_s; reflexivity).
  assert (FQ : is_flags (w_s (wset_s Q (iset_length (w_s Q) (wrap32 (L - h))))) = is_flags (w_s Ws)).
  { change (is_flags (w_s (wset_s Q (iset_length (w_s Q) (wrap32 (L - h)))))) with (is_flags (w_s Q)).
    unfold Q. rewrite partner_s. exact (proj1 (proj2 (nl_fields Ws h))). }
  assert (HQ : ir_have (w_r (wset_s Q (iset_length (w_s Q) (wrap32 (L - h))))) = dI).
  { change (ir_have (w_r (wset_s Q (iset_length (w_s Q) (wrap32 (L - h)))))) with (ir_have (w_r Q)).
    unfold Q. rewrite partner_have, nl_r. cbn [ir_have irset_next irset_have]. fold h. rewrite Z.sub_diag.
    change (wrap32 0) with 0. lia. }
  assert (LQ : is_length (w_s (wset_s Q (iset_length (w_s Q) (wrap32 (L - h))))) = L - h).
  { transitivity (wrap32 (L - h)); [reflexivity | try apply wrap32_id; lia]. }
  rewrite EP, !extra_eq. unfold ex_c. rewrite FQ, HQ, LQ, Hs, Hhv, F. fold L h.
  set (cP := if dI <? L - h then dI else L - h).
  assert (EcW : (if h + dI <? L then h + dI else L) = h + cP)
    by (unfold cP; destruct (Z.ltb_spec dI (L - h)); destruct (Z.ltb_spec (h + dI) L); lia).
  rewrite EcW.
  assert (Ecp : 0 <= cP /\ (cP = 0 <-> dI = 0))
    by (unfold cP; destruct (Z.ltb_spec dI (L - h)); lia).
  destruct (Z.eqb_spec (h + cP) 0) as [X|_]; [lia|]. cbn [negb].
  destruct (Z.eqb_spec cP 0) as [C0|C0]; cbn [negb].
  - assert (D0 : dI = 0) by (apply Ecp; exact C0).
    destruct (Z.eqb_spec (L - h) 0) as [X|_]; [lia|]. rewrite C0, Z.add_0_r. rewrite ?wrap32_id by lia.
    destruct (Z.eqb_spec (L - h) 0) as [X|_]; [lia|]. cbn [negb].
    pose proof (nl_restart0 dI dO Ws W M D0 Hib) as NR0. fold h in NR0.
    f_equal. unfold Q. rewrite NR0. unfold ex_post. rewrite Hs. fold L. rewrite ?(wrap32_id (L - h)) by lia.
    reflexivity.
  - replace (L - h - cP) with (L - (h + cP)) by lia. f_equal.
    pose proof (nl_restart dI dO Ws W cP M Hib ltac:(lia)) as NR. fold h in NR.
    unfold ex_post. rewrite nl_post_len, LQ. unfold Q. rewrite NR.
    rewrite Hs. fold L. replace (L - h - cP) with (L - (h + cP)) by lia. reflexivity.
Qed.

(** ** EXTRA *)

Definition K_EX (ok : bool) : AM unit :=
  if ok then us (fun s => iset_length s 0) ;; set_mode NAME ;; arm_NAME else aleave.

Lemma arm_EXTRA_eq : forall w, arm_EXTRA w = abind (extra_blk (w_s w)) K_EX w. Proof. reflexivity. Qed.

Lemma RXP_peel_ex : forall (REST : bool -> AM unit) dI dO Ws W V' Ws1,
  More dI dO Ws W -> (Z.land (is_flags (w_s Ws)) 1024 <> 0 -> 0 <= is_length (w_s Ws) < 2 ^ 32) ->
  extra_blk (w_s Ws) Ws = ARun true Ws1 ->
  (forall W1, More dI dO Ws1 W1 -> dispatch ivar_slow NF (partner dI dO W1 V') = REST true W1) ->
  dispatch ivar_slow NF (partner dI dO W V') = abind (extra_blk (w_s Ws)) REST W.
Proof.
  intros REST dI dO Ws W V' Ws1 M HLc E H. pose proof (mo_s _ _ _ _ M) as Hs.
  destruct (Z.eqb_spec (Z.land (is_flags (w_s Ws)) 1024) 0) as [F0|F1].
  { (* FEXTRA clear: nothing to skip *)
    assert (Ez : forall w, extra_blk (w_s Ws) w = ARun true w) by (intros w; unfold extra_blk; rewrite F0; reflexivity).
    rewrite (Ez Ws) in E. injection E as <-. rewrite (H W M), abind_run, (Ez W). reflexivity. }
  pose proof (HLc F1) as HL.
  destruct (extra_block_at dI dO Ws W M HL) as (N1 & _ & _ & _). destruct (N1 Ws1 E) as (W1 & EW & M1).
  assert (EW' : extra_blk (w_s W) W = ARun true W1) by (rewrite Hs; exact EW).
  rewrite (partner_icall dI dO W W1 V' (eq_sym (WC_extra W true W1 EW'))), (H W1 M1).
  rewrite abind_run, EW. reflexivity.
Qed.

Theorem RX_EXTRA : RXP EXTRA PE arm_EXTRA.
Proof.
  intros dI dO Ws W V' M (Hb & Hin & HLc) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite arm_EXTRA_eq in E. apply bind_leave in E. destruct E as [E | (ok & Ws1 & EB & E2)].
  { exfalso. exact (extra_noleave Ws V' E). }
  destruct (extra_run Ws ok Ws1 EB Hib HLc) as (Hib1 & Hm1 & Hb1 & _).
  rewrite arm_EXTRA_eq, Hs. destruct ok.
  - apply (RXP_peel_ex K_EX dI dO Ws W V' Ws1 M HLc EB). intros W1 M1. unfold K_EX.
    apply (RXP_peel (us (fun s => iset_length s 0)) _ dI dO Ws1 W1 V' tt (wset_s Ws1 (iset_length (w_s Ws1) 0)));
      [apply MonoA_us | wc6 | exact M1 | reflexivity |].
    intros W2 M2.
    apply (RXP_last NAME PC arm_NAME dI dO _ W2 V' RX_NAME M2); [| exact E2].
    split.
    + unfold BitsOK. cbn [w_r wset_s]. rewrite Hb1. exact Hb.
    + exact (inb_of _ Hib1).
  - cbv [K_EX aleave] in E2. injection E2 as <-.
    rewrite (disp_at _ EXTRA) by (rewrite partner_s, Hm1; exact Hm). change (sel NF EXTRA) with arm_EXTRA.
    rewrite arm_EXTRA_eq. unfold abind. rewrite (extra_restart dI dO Ws W Ws1 M Hib HLc EB), Hs. reflexivity.
Qed.

(** ** EXLEN: its own NEEDBITS 16 (when FEXTRA is set), or EXTRA *)

Definition B_EL (s : inflate_state) : AM unit :=
  if negb (Z.land (is_flags s) 1024 =? 0) then
    NEEDBITS 16 ;;
    do hold <- HOLD ;
    us (fun s => iset_length s (wrap32 hold)) ;;
    (if hcrc_on s then CRC2 hold else aret tt) ;;
    INITBITS
  else aret tt.

Lemma arm_EXLEN_eq : forall w, arm_EXLEN w = abind (B_EL (w_s w)) (fun _ => set_mode EXTRA ;; arm_EXTRA) w.
Proof. reflexivity. Qed.

Lemma bind_run_inv : forall {A B} (m : AM A) (f : A -> AM B) w c w', abind m f w = ARun c w' ->
  exists x w1, m w = ARun x w1 /\ f x w1 = ARun c w'.
Proof.
  intros A B m f w c w' E. unfold abind in E. destruct (m w) as [x w1 | w1 | rc w1]; try discriminate E.
  exists x, w1. split; [reflexivity | exact E].
Qed.

Lemma B_EL_run : forall w w1, B_EL (w_s w) w = ARun tt w1 -> BitsOK w -> IBw w -> PE w1.
Proof.
  intros w w1 E Hb Hib. unfold B_EL in E.
  destruct (negb (Z.land (is_flags (w_s w)) 1024 =? 0)) eqn:F.
  2: { injection E as <-. split; [exact Hb | split; [exact (inb_of _ Hib) |]].
       intros X. exfalso. apply X. apply negb_false_iff, Z.eqb_eq in F. exact F. }
  apply bind_run_inv in E. destruct E as ([] & w2 & EN & ER).
  destruct (nb_ib 8 16 w w2 EN Hib) as (Hib2 & S2).
  cbv [abind HOLD gr us CRC2 aret INITBITS ur] in ER.
  destruct (hcrc_on (w_s w)); injection ER as <-;
    (split; [| split]; [ unfold BitsOK; cbn; lia | exact (inb_of _ Hib2)
                       | intros _; cbn [w_s wset_s wset_r is_length iset_length iset_check]; apply wrap32_range ]).
Qed.

Theorem RX_EXLEN : RXP EXLEN PC arm_EXLEN.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite arm_EXLEN_eq in E. apply bind_leave in E. destruct E as [E1 | ([] & Ws1 & EB & E2)].
  - (* the NEEDBITS 16 left: restart it *)
    unfold B_EL in E1. destruct (negb (Z.land (is_flags (w_s Ws)) 1024 =? 0)) eqn:F; [| discriminate E1].
    apply bind_leave in E1. destruct E1 as [NB | (x & w1 & _ & E3)].
    2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
    destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ EXLEN) by (rewrite partner_s, Sv; exact Hm). change (sel NF EXLEN) with arm_EXLEN.
    rewrite !arm_EXLEN_eq, partner_s, Sv, Hs. unfold B_EL. rewrite F.
    unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - (* it ran: the leave is in EXTRA *)
    rewrite arm_EXLEN_eq, Hs.
    apply (RXP_peel (B_EL (w_s Ws)) _ dI dO Ws W V' tt Ws1);
      [unfold B_EL, CRC2; monoa | unfold B_EL, CRC2; wc6 | exact M | exact EB |].
    intros W1 M1. cbv beta.
    apply (RXP_last EXTRA PE arm_EXTRA dI dO Ws1 W1 V' RX_EXTRA M1); [| exact E2].
    exact (B_EL_run Ws Ws1 EB Hb Hib).
Qed.

(** ** OS, TIME, FLAGS: their own NEEDBITS, or the arm they chain into *)

Theorem RX_OS : RXP OS PC arm_OS.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_OS in E. apply bind_leave in E. destruct E as [NB | ([] & Ws1 & ENB & E1)].
  - destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ OS) by (rewrite partner_s, Sv; exact Hm). change (sel NF OS) with arm_OS.
    unfold arm_OS. unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct (nb_ib 8 16 Ws Ws1 ENB Hib) as (Hib1 & S1).
    destruct (leave_noleave _ _ _ _ E1 ltac:(noleave)) as (h & Ws2 & EH & E2).
    cbv [HOLD gr] in EH. injection EH as <- <-. cbv beta in E2.
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as (s & Ws3 & EG & E3).
    cbv [gs] in EG. injection EG as <- <-. cbv beta in E3.
    destruct (leave_noleave _ _ _ _ E3 ltac:(unfold CRC2; noleave)) as ([] & Ws4 & EC & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws5 & EI & E5).
    unfold arm_OS.
    apply (RXP_peel (NEEDBITS 16) _ dI dO Ws W V' tt Ws1); [apply MonoA_NEEDBITS | wc6 | exact M | exact ENB |].
    intros W1 M1.
    apply (RXP_peel HOLD _ dI dO Ws1 W1 V' (ir_hold (w_r Ws1)) Ws1); [apply MonoA_HOLD | wc6 | exact M1 | reflexivity |].
    intros W2 M2. cbv beta.
    apply (RXP_peel (gs (fun s => s)) _ dI dO Ws1 W2 V' (w_s Ws1) Ws1); [apply MonoA_gs | wc6 | exact M2 | reflexivity |].
    intros W3 M3. cbv beta.
    apply (RXP_peel _ _ dI dO Ws1 W3 V' tt Ws4); [unfold CRC2; monoa | unfold CRC2; wc6 | exact M3 | exact EC |].
    intros W4 M4.
    apply (RXP_peel INITBITS _ dI dO Ws4 W4 V' tt Ws5); [apply MonoA_INITBITS | wc6 | exact M4 | exact EI |].
    intros W5 M5.
    apply (RXP_last EXLEN PC arm_EXLEN dI dO Ws5 W5 V' RX_EXLEN M5); [| exact E5].
    destruct (hcrc_on (w_s Ws1)); cbv [CRC2 us aret] in EC; injection EC as <-; cbv [INITBITS ur] in EI;
      injection EI as <-; (split; [ unfold BitsOK; cbn; lia | exact (inb_of _ Hib1) ]).
Qed.

Theorem RX_TIME : RXP TIME PC arm_TIME.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_TIME in E. apply bind_leave in E. destruct E as [NB | ([] & Ws1 & ENB & E1)].
  - destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ TIME) by (rewrite partner_s, Sv; exact Hm). change (sel NF TIME) with arm_TIME.
    unfold arm_TIME. unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct (nb_ib 8 32 Ws Ws1 ENB Hib) as (Hib1 & S1).
    destruct (leave_noleave _ _ _ _ E1 ltac:(noleave)) as (h & Ws2 & EH & E2).
    cbv [HOLD gr] in EH. injection EH as <- <-. cbv beta in E2.
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as (s & Ws3 & EG & E3).
    cbv [gs] in EG. injection EG as <- <-. cbv beta in E3.
    destruct (leave_noleave _ _ _ _ E3 ltac:(unfold CRC4; noleave)) as ([] & Ws4 & EC & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws5 & EI & E5).
    unfold arm_TIME.
    apply (RXP_peel (NEEDBITS 32) _ dI dO Ws W V' tt Ws1); [apply MonoA_NEEDBITS | wc6 | exact M | exact ENB |].
    intros W1 M1.
    apply (RXP_peel HOLD _ dI dO Ws1 W1 V' (ir_hold (w_r Ws1)) Ws1); [apply MonoA_HOLD | wc6 | exact M1 | reflexivity |].
    intros W2 M2. cbv beta.
    apply (RXP_peel (gs (fun s => s)) _ dI dO Ws1 W2 V' (w_s Ws1) Ws1); [apply MonoA_gs | wc6 | exact M2 | reflexivity |].
    intros W3 M3. cbv beta.
    apply (RXP_peel _ _ dI dO Ws1 W3 V' tt Ws4); [unfold CRC4; monoa | unfold CRC4; wc6 | exact M3 | exact EC |].
    intros W4 M4.
    apply (RXP_peel INITBITS _ dI dO Ws4 W4 V' tt Ws5); [apply MonoA_INITBITS | wc6 | exact M4 | exact EI |].
    intros W5 M5.
    apply (RXP_last OS PC arm_OS dI dO Ws5 W5 V' RX_OS M5); [| exact E5].
    destruct (hcrc_on (w_s Ws1)); cbv [CRC4 us aret] in EC; injection EC as <-; cbv [INITBITS ur] in EI;
      injection EI as <-; (split; [ unfold BitsOK; cbn; lia | exact (inb_of _ Hib1) ]).
Qed.

Theorem RX_FLAGS : RXP FLAGS PC arm_FLAGS.
Proof.
  intros dI dO Ws W V' M (Hb & Hin) Hm E. pose proof (ib_of dI dO Ws W M Hin) as Hib.
  pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_FLAGS in E. apply bind_leave in E. destruct E as [NB | ([] & Ws1 & ENB & E1)].
  - destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ FLAGS) by (rewrite partner_s, Sv; exact Hm). change (sel NF FLAGS) with arm_FLAGS.
    unfold arm_FLAGS. unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct (nb_ib 8 16 Ws Ws1 ENB Hib) as (Hib1 & S1).
    destruct (leave_noleave _ _ _ _ E1 ltac:(noleave)) as (h & Ws2 & EH & E2).
    cbv [HOLD gr] in EH. injection EH as <- <-. cbv beta in E2.
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as ([] & Ws3 & EU & E3).
    cbv [us] in EU. injection EU as <-. cbv beta in E3.
    destruct (leave_noleave _ _ _ _ E3 ltac:(noleave)) as (s & Ws4 & EG & E4).
    cbv [gs] in EG. injection EG as <- <-. cbv beta in E4.
    set (s3 := iset_flags (w_s Ws1) (swrap32 (ir_hold (w_r Ws1)))) in *.
    destruct (negb (Z.land (is_flags s3) 255 =? Z_DEFLATED)) eqn:C1; cbv beta iota in E4.
    { exfalso. eapply NL_use; [| exact E4]. noleave. }
    destruct (negb (Z.land (is_flags s3) 57344 =? 0)) eqn:C2; cbv beta iota in E4.
    { exfalso. eapply NL_use; [| exact E4]. noleave. }
    destruct (leave_noleave _ _ _ _ E4 ltac:(unfold CRC2; noleave)) as ([] & Ws5 & EC & E5).
    destruct (leave_noleave _ _ _ _ E5 ltac:(noleave)) as ([] & Ws6 & EI & E6).
    unfold arm_FLAGS.
    apply (RXP_peel (NEEDBITS 16) _ dI dO Ws W V' tt Ws1); [apply MonoA_NEEDBITS | wc6 | exact M | exact ENB |].
    intros W1 M1.
    apply (RXP_peel HOLD _ dI dO Ws1 W1 V' (ir_hold (w_r Ws1)) Ws1); [apply MonoA_HOLD | wc6 | exact M1 | reflexivity |].
    intros W2 M2. cbv beta.
    apply (RXP_peel _ _ dI dO Ws1 W2 V' tt (wset_s Ws1 (iset_flags (w_s Ws1) (swrap32 (ir_hold (w_r Ws1))))));
      [apply MonoA_us | wc6 | exact M2 | reflexivity |].
    intros W3 M3.
    apply (RXP_peel (gs (fun s => s)) _ dI dO (wset_s Ws1 s3) W3 V' s3 (wset_s Ws1 s3));
      [apply MonoA_gs | wc6 | exact M3 | reflexivity |].
    intros W4 M4. cbv beta. rewrite C1, C2. cbv beta iota.
    apply (RXP_peel _ _ dI dO (wset_s Ws1 s3) W4 V' tt Ws5); [unfold CRC2; monoa | unfold CRC2; wc6 | exact M4 | exact EC |].
    intros W5 M5.
    apply (RXP_peel INITBITS _ dI dO Ws5 W5 V' tt Ws6); [apply MonoA_INITBITS | wc6 | exact M5 | exact EI |].
    intros W6 M6.
    apply (RXP_last TIME PC arm_TIME dI dO Ws6 W6 V' RX_TIME M6); [| exact E6].
    destruct (hcrc_on s3); cbv [CRC2 us aret] in EC; injection EC as <-; cbv [INITBITS ur] in EI;
      injection EI as <-; (split; [ unfold BitsOK; cbn; lia | exact (inb_of _ Hib1) ]).
Qed.

End RtBudS.
