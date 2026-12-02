(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZW0 — trips from a state that starts with wbits 0 (pc-inflate,           ; I4a's open item,          ).
      NEW.

    windowBits 16 (gzip, "window from the header") leaves wbits 0 until HEAD: the gzip branch sets wbits := 15 and
    every later trip is the trip of a start at wbits 15. Before that, at HEAD and at a BAD reached from HEAD, the two
    states differ only in wbits, nothing is written and no window is made. [W0 15 w w'] is that pair; [WR] adds
    equality; [dispatch_w0]: a trip keeps [WR]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition setwb (w : iw) (k : Z) : iw := wset_s w (iset_wbits (w_s w) k).

Definition ares_w {A} (r : ares A) : iw := match r with ARun _ w => w | ALeave w => w | ARet _ w => w end.
Definition ares_set {A} (s : inflate_state) (r : ares A) : ares A :=
  match r with ARun a w => ARun a (wset_s w s) | ALeave w => ALeave (wset_s w s) | ARet rc w => ARet rc (wset_s w s) end.

(** [m] neither reads nor writes the state part, and keeps [out] and [left]. *)
Definition WsT {A} (m : AM A) : Prop :=
  forall w s, m (wset_s w s) = ares_set s (m w) /\ w_s (ares_w (m w)) = w_s w
    /\ ir_out (w_r (ares_w (m w))) = ir_out (w_r w) /\ ir_left (w_r (ares_w (m w))) = ir_left (w_r w).

Lemma WsT_gr : forall {A} (f : iregs -> A), WsT (gr f).
Proof. intros A f w s. repeat split; reflexivity. Qed.

Lemma WsT_aret : forall {A} (a : A), WsT (aret a).
Proof. intros A a w s. repeat split; reflexivity. Qed.

Lemma WsT_bind : forall {A B} (m : AM A) (f : A -> AM B), WsT m -> (forall a, WsT (f a)) -> WsT (abind m f).
Proof.
  intros A B m f Hm Hf w s. unfold abind. destruct (Hm w s) as (E1 & E2 & E3 & E4). rewrite E1.
  destruct (m w) as [a w1 | w1 | rc w1]; cbn [ares_set ares_w] in *.
  - destruct (Hf a w1 s) as (F1 & F2 & F3 & F4). split; [exact F1|].
    split; [rewrite F2; exact E2|]. split; [rewrite F3; exact E3 | rewrite F4; exact E4].
  - repeat split; assumption.
  - repeat split; assumption.
Qed.

Lemma WsT_PULLBYTE : WsT PULLBYTE.
Proof.
  intros w s. unfold PULLBYTE. cbn [w_r w_c wset_s].
  destruct (ir_have (w_r w) =? 0); repeat split; reflexivity.
Qed.

Lemma WsT_NEEDBITS_k : forall k n, WsT (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply WsT_aret|].
  apply WsT_bind; [apply WsT_gr|]. intros bits.
  destruct (bits <? n); [apply WsT_bind; [apply WsT_PULLBYTE | intros _; apply IH] | apply WsT_aret].
Qed.

(** ** The pair *)

Definition W0 (k : Z) (w w' : iw) : Prop :=
  w' = setwb w k /\ is_wbits (w_s w) = 0
  /\ (is_mode (w_s w) = HEAD \/ is_mode (w_s w) = BAD \/ is_mode (w_s w) = MEM)
  /\ is_wsize (w_s w) = 0 /\ ir_out (w_r w) = ir_left (w_r w)
  /\ Z.land (is_wrap (w_s w)) 1 = 0 /\ is_wrap (w_s w) <> 0.

Definition WR (k : Z) (w w' : iw) : Prop := w' = w \/ W0 k w w'.

Definition RR (k : Z) (r r' : ares unit) : Prop :=
  match r, r' with
  | ARun _ w, ARun _ w' => WR k w w'
  | ALeave w, ALeave w' => WR k w w'
  | ARet rc w, ARet rc' w' => rc = rc' /\ WR k w w'
  | _, _ => False
  end.

Lemma RR_refl : forall k r, RR k r r.
Proof. intros k [a w | w | rc w]; cbn; [left | left | split; [| left]]; reflexivity. Qed.

Lemma dispatch_mode : forall iv fl w m, is_mode (w_s w) = m -> dispatch iv fl w = dispatch iv fl (wset_s w (w_s w)).
Proof. intros iv fl w m _. destruct w. reflexivity. Qed.

Lemma dispatch_HEAD : forall iv fl w, is_mode (w_s w) = HEAD -> dispatch iv fl w = arm_HEAD iv w.
Proof. intros iv fl w H. unfold dispatch, abind, gs. cbv beta. rewrite H. reflexivity. Qed.

Lemma dispatch_BAD : forall iv fl w, is_mode (w_s w) = BAD -> dispatch iv fl w = arm_BAD w.
Proof. intros iv fl w H. unfold dispatch, abind, gs. cbv beta. rewrite H. reflexivity. Qed.

(** HEAD, at wbits 0 against 15: the gzip magic makes the two equal; a leave or BAD keeps the pair. *)
Lemma head_w0 : forall iv w, W0 15 w (setwb w 15) -> is_mode (w_s w) = HEAD ->
  RR 15 (arm_HEAD iv w) (arm_HEAD iv (setwb w 15)).
Proof.
  intros iv w (_ & Hwb & _ & Hws & Hol & Hw1 & Hw0) Hm.
  unfold setwb. set (s15 := iset_wbits (w_s w) 15).
  destruct (WsT_NEEDBITS_k 8 16 w s15) as (N1 & N2 & N3 & N4).
  assert (Ewr : is_wrap s15 = is_wrap (w_s w)) by reflexivity.
  assert (Ewb : is_wbits s15 = 15) by reflexivity.
  assert (Ews : w_s (wset_s w s15) = s15) by reflexivity.
  unfold arm_HEAD. rewrite !abind_run. cbn [gs]. rewrite Ews, Ewr.
  destruct (is_wrap (w_s w) =? 0) eqn:Ew0; [exfalso; apply Hw0; apply Z.eqb_eq; exact Ew0|].
  rewrite !abind_run. unfold NEEDBITS. rewrite N1.
  destruct (NEEDBITS_k 8 16 w) as [[] w1 | w1 | rc w1] eqn:EN; cbn [ares_set ares_w] in N2, N3, N4 |- *.
  - rewrite !abind_run. cbn [HOLD gr w_r wset_s].
    destruct (negb (Z.land (is_wrap (w_s w)) 2 =? 0) && (ir_hold (w_r w1) =? 35615)).
    + rewrite !abind_run. rewrite Hwb, Ewb. cbn [Z.eqb us aret wset_s w_s]. rewrite N2. apply RR_refl.
    + rewrite !abind_run. cbn [BITS gr w_r wset_s]. rewrite ?Ewr, Hw1. cbn [Z.eqb orb].
      unfold go_bad, set_msg, set_mode. rewrite !abind_run. cbn [uc us w_s w_c wset_s wset_c].
      cbn [RR]. right. unfold W0, setwb. cbn [w_s w_r wset_s wset_c]. rewrite N2.
      split; [reflexivity|]. split; [exact Hwb|]. split; [right; left; reflexivity|]. split; [exact Hws|].
      split; [rewrite N3, N4; exact Hol|]. split; [exact Hw1 | exact Hw0].
  - cbn [RR]. right. unfold W0, setwb. rewrite N2. split; [reflexivity|]. split; [exact Hwb|].
    split; [left; exact Hm|]. split; [exact Hws|]. split; [rewrite N3, N4; exact Hol|]. split; [exact Hw1 | exact Hw0].
  - cbn [RR]. split; [reflexivity|]. right. unfold W0, setwb. rewrite N2. split; [reflexivity|]. split; [exact Hwb|].
    split; [left; exact Hm|]. split; [exact Hws|]. split; [rewrite N3, N4; exact Hol|]. split; [exact Hw1 | exact Hw0].
Qed.

Lemma bad_w0 : forall w, W0 15 w (setwb w 15) -> is_mode (w_s w) = BAD -> RR 15 (arm_BAD w) (arm_BAD (setwb w 15)).
Proof.
  intros w (_ & Hwb & _ & Hws & Hol & Hw1 & Hw0) Hm. unfold arm_BAD, abind, ur, aleave. cbn. right.
  unfold W0, setwb. cbn. split; [reflexivity|]. split; [exact Hwb|]. split; [right; left; exact Hm|].
  split; [exact Hws|]. split; [exact Hol|]. split; [exact Hw1 | exact Hw0].
Qed.

Lemma dispatch_MEM : forall iv fl w, is_mode (w_s w) = MEM -> dispatch iv fl w = arm_MEM w.
Proof. intros iv fl w H. unfold dispatch, abind, gs. cbv beta. rewrite H. reflexivity. Qed.

Lemma mem_w0 : forall w, W0 15 w (setwb w 15) -> RR 15 (arm_MEM w) (arm_MEM (setwb w 15)).
Proof. intros w H. unfold arm_MEM, areturn. cbn [RR]. split; [reflexivity | right; exact H]. Qed.

Theorem dispatch_w0 : forall iv fl w w', WR 15 w w' -> RR 15 (dispatch iv fl w) (dispatch iv fl w').
Proof.
  intros iv fl w w' [-> | H]; [apply RR_refl|].
  pose proof H as (-> & _ & [Hm | [Hm | Hm]] & _).
  - rewrite (dispatch_HEAD iv fl w Hm), (dispatch_HEAD iv fl (setwb w 15) Hm). exact (head_w0 iv w H Hm).
  - rewrite (dispatch_BAD iv fl w Hm), (dispatch_BAD iv fl (setwb w 15) Hm). exact (bad_w0 w H Hm).
  - rewrite (dispatch_MEM iv fl w Hm), (dispatch_MEM iv fl (setwb w 15) Hm). exact (mem_w0 w H).
Qed.

(** ** The loop *)

Definition lstep (iv : ivariant) (fl : Z) (w : iw) : iw + (istop * iw) :=
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Definition RK (x y : iw + (istop * iw)) : Prop :=
  match x, y with
  | inl a, inl b => WR 15 a b
  | inr (st, a), inr (st', b) => st' = st /\ WR 15 a b
  | _, _ => False
  end.

Lemma lstep_w0 : forall iv fl w w', WR 15 w w' -> RK (lstep iv fl w) (lstep iv fl w').
Proof.
  intros iv fl w w' H. pose proof (dispatch_w0 iv fl w w' H) as D. unfold lstep.
  destruct (dispatch iv fl w) as [a x | x | rc x]; destruct (dispatch iv fl w') as [a' x' | x' | rc' x'];
    cbn [RR] in D; cbn [RK]; try contradiction.
  - exact D.
  - split; [reflexivity | exact D].
  - destruct D as (-> & D). split; [reflexivity | exact D].
Qed.

Lemma iterK_w0 : forall iv fl n w w', WR 15 w w' ->
  RK (iterK_nat n (lstep iv fl) w) (iterK_nat n (lstep iv fl) w').
Proof.
  intros iv fl n. induction n as [|n IH]; intros w w' H; [exact H|]. cbn [iterK_nat].
  pose proof (lstep_w0 iv fl w w' H) as L.
  destruct (lstep iv fl w) as [a | [st a]]; destruct (lstep iv fl w') as [b | [st' b]]; cbn [RK] in L;
    try contradiction.
  - exact (IH a b L).
  - cbn [RK]. exact L.
Qed.

Lemma WR_c : forall w w', WR 15 w w' -> w_c w' = w_c w.
Proof. intros w w' [-> | (-> & _)]; reflexivity. Qed.

Theorem inf_loop_w0 : forall iv fl w w', WR 15 w w' ->
  fst (inf_loop iv fl w') = fst (inf_loop iv fl w) /\ WR 15 (snd (inf_loop iv fl w)) (snd (inf_loop iv fl w')).
Proof.
  intros iv fl w w' H.
  change (inf_loop iv fl w) with (iterZ (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) (lstep iv fl)
                                    (fun w => (SLeave, w)) w).
  change (inf_loop iv fl w') with (iterZ (64 * (ic_avail_in (w_c w') + ic_avail_out (w_c w') + 64)) (lstep iv fl)
                                     (fun w => (SLeave, w)) w').
  rewrite (WR_c w w' H), !iterZ_nat.
  pose proof (iterK_w0 iv fl (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w w' H) as K.
  destruct (iterK_nat _ (lstep iv fl) w) as [a | [st a]]; destruct (iterK_nat _ (lstep iv fl) w') as [b | [st' b]];
    cbn [RK] in K; try contradiction; cbn [fst snd].
  - split; [reflexivity | exact K].
  - exact K.
Qed.

(** ** The leave, and one inflate call *)

(** A state of the pair, as a state. *)
Definition S0 (s : inflate_state) : Prop :=
  is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = MEM) /\ is_wsize s = 0
  /\ Z.land (is_wrap s) 1 = 0 /\ is_wrap s <> 0.

Definition SR (s s' : inflate_state) : Prop := s' = s \/ (s' = iset_wbits s 15 /\ S0 s).

Lemma leave_tail_w0 : forall fl s c r,
  leave_tail fl (iset_wbits s 15) c r = (iset_wbits (fst (leave_tail fl s c r)) 15, snd (leave_tail fl s c r)).
Proof.
  intros fl s c r. unfold leave_tail. cbn [is_wrap is_total iset_total iset_wbits].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

Lemma leave_w0 : forall ans fl a, W0 15 a (setwb a 15) ->
  inf_leave_p ans fl (setwb a 15)
  = ((iset_wbits (fst (fst (inf_leave_p ans fl a))) 15, snd (fst (inf_leave_p ans fl a))), snd (inf_leave_p ans fl a))
  /\ S0 (fst (fst (inf_leave_p ans fl a))).
Proof.
  intros ans fl [s c r] (_ & Hwb & Hm & Hws & Hol & Hw1 & Hw0). cbn [w_s w_r] in Hwb, Hm, Hws, Hol, Hw1, Hw0.
  assert (LN : forall s1, is_wsize s1 = 0 ->
            leave_need fl s1 (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r))
              (ir_next r)) (ir_have r)) r = false).
  { intros s1 Hs1. unfold leave_need. rewrite Hs1. cbn [Z.eqb negb orb ic_avail_out icset_avail_in icset_next_in
      icset_avail_out icset_next_out]. rewrite Hol, Z.eqb_refl. reflexivity. }
  unfold inf_leave_p, RESTORE, setwb. cbn [w_s w_c w_r wset_s].
  rewrite (LN (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) Hws).
  rewrite (LN (iset_bits (iset_hold (iset_wbits s 15) (ir_hold r)) (ir_bits r)) Hws).
  change (iset_bits (iset_hold (iset_wbits s 15) (ir_hold r)) (ir_bits r))
    with (iset_wbits (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) 15).
  rewrite leave_tail_w0. cbn [fst snd]. split; [reflexivity|].
  unfold leave_tail. cbn [fst].
  destruct (negb (Z.land (is_wrap (iset_total (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) _)) 4 =? 0) && _);
    cbn; unfold S0; cbn; repeat split; assumption.
Qed.

(** The loop's entry, as inflate_p and inflate_den build it. *)
Definition start (s : inflate_state) (c : icall) : iw :=
  let w := LOAD (mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma start_w0 : forall s c, S0 s -> W0 15 (start s c) (start (iset_wbits s 15) c).
Proof.
  intros s c (Hwb & Hm & Hws & Hw1 & Hw0). split; [reflexivity|]. split; [exact Hwb|]. split; [exact Hm|].
  split; [exact Hws|]. split; [reflexivity|]. split; [exact Hw1 | exact Hw0].
Qed.

Definition postp (ans : option (blk * (Z -> Z))) (fl : Z) (p : istop * iw) : (inflate_state * ZRet) * option Z :=
  let '(stop, w) := p in
  match stop with
  | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
  | SLeave => inf_leave_p ans fl w
  end.

Lemma inflate_p_post : forall iv ans s zc fl, inflateStateCheck s = false -> (is_mode s =? TYPE) = false ->
  inflate_p iv ans s zc fl = postp ans fl (inf_loop iv fl (start s (icall_of_zcall zc))).
Proof. intros iv ans s zc fl C T. unfold inflate_p. rewrite C, T. reflexivity. Qed.

Lemma postp_w0 : forall ans fl p p', fst p' = fst p -> WR 15 (snd p) (snd p') ->
  snd (fst (postp ans fl p')) = snd (fst (postp ans fl p)) /\ snd (postp ans fl p') = snd (postp ans fl p)
  /\ SR (fst (fst (postp ans fl p))) (fst (fst (postp ans fl p'))).
Proof.
  intros ans fl [st a] [st' a'] E H. cbn [fst snd] in E, H. subst st'.
  destruct H as [-> | H]; [split; [reflexivity | split; [reflexivity | left; reflexivity]]|].
  pose proof H as (-> & Hwb & Hm & Hws & _ & Hw1 & Hw0).
  destruct st as [| rc]; cbn [postp].
  - destruct (leave_w0 ans fl a H) as (L1 & L2). rewrite L1. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity | exact L2].
  - cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity|].
    split; [exact Hwb|]. split; [exact Hm|]. split; [exact Hws|]. split; [exact Hw1 | exact Hw0].
Qed.

Theorem inflate_p_w0 : forall iv ans s zc fl, S0 s ->
  snd (fst (inflate_p iv ans (iset_wbits s 15) zc fl)) = snd (fst (inflate_p iv ans s zc fl))
  /\ snd (inflate_p iv ans (iset_wbits s 15) zc fl) = snd (inflate_p iv ans s zc fl)
  /\ SR (fst (fst (inflate_p iv ans s zc fl))) (fst (fst (inflate_p iv ans (iset_wbits s 15) zc fl))).
Proof.
  intros iv ans s zc fl HS. pose proof HS as (Hwb & Hm & Hws & Hw1 & Hw0).
  destruct (inflateStateCheck s) eqn:Ec.
  - assert (Ec' : inflateStateCheck (iset_wbits s 15) = true) by exact Ec.
    unfold inflate_p. rewrite Ec, Ec'. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity | exact HS].
  - assert (Ec' : inflateStateCheck (iset_wbits s 15) = false) by exact Ec.
    assert (Mt : (is_mode s =? TYPE) = false) by (destruct Hm as [M | [M | M]]; rewrite M; reflexivity).
    assert (Mt' : (is_mode (iset_wbits s 15) =? TYPE) = false) by exact Mt.
    rewrite (inflate_p_post iv ans s zc fl Ec Mt), (inflate_p_post iv ans (iset_wbits s 15) zc fl Ec' Mt').
    pose proof (inf_loop_w0 iv fl _ _ (or_intror (start_w0 s (icall_of_zcall zc) HS))) as (L1 & L2).
    exact (postp_w0 ans fl _ _ L1 L2).
Qed.

(** The denied window's call (IRealSU.inflate_den). *)
Lemma lv_preI_w0 : forall w, lv_preI (setwb w 15) = (iset_wbits (fst (lv_preI w)) 15, snd (lv_preI w))
  /\ is_wbits (fst (lv_preI w)) = is_wbits (w_s w) /\ is_wsize (fst (lv_preI w)) = is_wsize (w_s w)
  /\ is_wrap (fst (lv_preI w)) = is_wrap (w_s w).
Proof.
  intros [s c r]. unfold lv_preI, RESTORE, setwb, UPDATE_CHECK_bytes. cbn.
  destruct (Z.land (is_wrap s) 4 =? 0), ((ir_out r - ir_left r) =? 0), (is_flags s =? 0), (is_last s =? 0),
    (is_mode s =? TYPE), (is_mode s =? LEN_), (is_mode s =? COPY_); cbn; repeat split; reflexivity.
Qed.

Definition postd (p : istop * iw) : inflate_state * ZRet :=
  let '(stop, w) := p in
  match stop with
  | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
  | SLeave => let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
  end.

Lemma inflate_den_post : forall iv s zc fl, inflateStateCheck s = false -> (is_mode s =? TYPE) = false ->
  inflate_den iv s zc fl = postd (inf_loop iv fl (start s (icall_of_zcall zc))).
Proof. intros iv s zc fl C T. unfold inflate_den. rewrite C, T. reflexivity. Qed.

Lemma postd_w0 : forall p p', fst p' = fst p -> WR 15 (snd p) (snd p') ->
  snd (postd p') = snd (postd p) /\ SR (fst (postd p)) (fst (postd p')).
Proof.
  intros [st a] [st' a'] E H. cbn [fst snd] in E, H. subst st'.
  destruct H as [-> | H]; [split; [reflexivity | left; reflexivity]|].
  pose proof H as (-> & Hwb & Hm & Hws & _ & Hw1 & Hw0).
  destruct st as [| rc]; cbn [postd].
  - destruct (lv_preI_w0 a) as (L1 & K1 & K2 & K3). rewrite L1.
    destruct (lv_preI a) as [s' c'] eqn:El. cbn [fst snd] in K1, K2, K3 |- *.
    split; [reflexivity|]. right. split; [reflexivity|].
    unfold S0. cbn. rewrite K1, K2, K3. split; [exact Hwb|]. split; [right; right; reflexivity|].
    split; [exact Hws|]. split; [exact Hw1 | exact Hw0].
  - cbn [fst snd]. split; [reflexivity|]. right. split; [reflexivity|].
    split; [exact Hwb|]. split; [exact Hm|]. split; [exact Hws|]. split; [exact Hw1 | exact Hw0].
Qed.

Theorem inflate_den_w0 : forall iv s zc fl, S0 s ->
  snd (inflate_den iv (iset_wbits s 15) zc fl) = snd (inflate_den iv s zc fl)
  /\ SR (fst (inflate_den iv s zc fl)) (fst (inflate_den iv (iset_wbits s 15) zc fl)).
Proof.
  intros iv s zc fl HS. pose proof HS as (Hwb & Hm & Hws & Hw1 & Hw0).
  destruct (inflateStateCheck s) eqn:Ec.
  - assert (Ec' : inflateStateCheck (iset_wbits s 15) = true) by exact Ec.
    unfold inflate_den. rewrite Ec, Ec'. cbn [fst snd].
    split; [reflexivity|]. right. split; [reflexivity | exact HS].
  - assert (Ec' : inflateStateCheck (iset_wbits s 15) = false) by exact Ec.
    assert (Mt : (is_mode s =? TYPE) = false) by (destruct Hm as [M | [M | M]]; rewrite M; reflexivity).
    assert (Mt' : (is_mode (iset_wbits s 15) =? TYPE) = false) by exact Mt.
    rewrite (inflate_den_post iv s zc fl Ec Mt), (inflate_den_post iv (iset_wbits s 15) zc fl Ec' Mt').
    pose proof (inf_loop_w0 iv fl _ _ (or_intror (start_w0 s (icall_of_zcall zc) HS))) as (L1 & L2).
    exact (postd_w0 _ _ L1 L2).
Qed.

(** ** One session call, and a session *)

Section Sess.
  Context {ptr : Type}.

  Definition iwb (i : istate ptr) (k : Z) : istate ptr := mkIState (iset_wbits (ii_x i) k) (ii_z i) (ii_s i) (ii_w i).
  Definition IR (i i' : istate ptr) : Prop := i' = i \/ (i' = iwb i 15 /\ S0 (ii_x i)).

  Definition ZR (t t' : istate ptr * Z * list Z * Z * option (list Z)) : Prop :=
    match t, t' with (i1, u1, o1, rc1, m1), (i1', u1', o1', rc1', m1') =>
      IR i1 i1' /\ u1' = u1 /\ o1' = o1 /\ rc1' = rc1 /\ m1' = m1 end.

  Lemma ZR_refl : forall t, ZR t t.
  Proof. intros [[[[i1 u1] o1] rc1] m1]. cbn. split; [left; reflexivity | repeat split]. Qed.

  Lemma ifin_w0 : forall (i i' : istate ptr) w s s' zr, ii_s i' = ii_s i -> SR s s' ->
    ZR (ifin i w (s, zr)) (ifin i' w (s', zr)).
  Proof.
    intros i i' w s s' zr Es [-> | (-> & HS)]; unfold ifin; cbn; rewrite Es.
    - split; [left; reflexivity | repeat split].
    - split; [right; split; [reflexivity | exact HS] | repeat split].
  Qed.

  Theorem zi_step_w0 : forall (i i' : istate ptr) inb ao a, IR i i' -> ZR (zi_step i inb ao a) (zi_step i' inb ao a).
  Proof.
    intros i i' inb ao a [-> | (-> & HS)]; [apply ZR_refl|].
    unfold zi_step. destruct (negb (izc_ok inb ao)).
    { cbn. split; [right; split; [reflexivity | exact HS] | repeat split]. }
    change (izc (iwb i 15) inb ao) with (izc i inb ao). cbv beta zeta.
    change (ii_x (iwb i 15)) with (iset_wbits (ii_x i) 15). change (ii_w (iwb i 15)) with (ii_w i).
    pose proof (inflate_p_w0 ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH HS) as (P1 & P2 & P3).
    destruct (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH) as [[s1 zr1] k1].
    destruct (inflate_p ivar_ref None (iset_wbits (ii_x i) 15) (izc i inb ao) Z_NO_FLUSH) as [[s1' zr1'] k1'].
    cbn [fst snd] in P1, P2, P3 |- *. subst zr1' k1'.
    destruct (ii_w i) as [p|]; [apply ifin_w0; [reflexivity | exact P3]|].
    destruct k1 as [n|]; [| apply ifin_w0; [reflexivity | exact P3]].
    destruct a as [[pw jw]|].
    - pose proof (inflate_p_w0 ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) Z_NO_FLUSH HS)
        as (Q1 & _ & Q3).
      destruct (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) Z_NO_FLUSH) as [[s2 zr2] k2].
      destruct (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (iset_wbits (ii_x i) 15) (izc i inb ao) Z_NO_FLUSH)
        as [[s2' zr2'] k2'].
      cbn [fst snd] in Q1, Q3 |- *. subst zr2'. apply ifin_w0; [reflexivity | exact Q3].
    - pose proof (inflate_den_w0 ivar_ref (ii_x i) (izc i inb ao) Z_NO_FLUSH HS) as (Q1 & Q3).
      destruct (inflate_den ivar_ref (ii_x i) (izc i inb ao) Z_NO_FLUSH) as [s2 zr2].
      destruct (inflate_den ivar_ref (iset_wbits (ii_x i) 15) (izc i inb ao) Z_NO_FLUSH) as [s2' zr2'].
      cbn [fst snd] in Q1, Q3 |- *. subst zr2'. apply ifin_w0; [reflexivity | exact Q3].
  Qed.

  Definition RunR (x y : istate ptr * list Z * list Z * list Z) : Prop :=
    match x, y with (a, u1, c1, o1), (a', u1', c1', o1') => IR a a' /\ u1' = u1 /\ c1' = c1 /\ o1' = o1 end.

  Theorem zi_run_w0 : forall ops (i i' : istate ptr) u, IR i i' -> RunR (zi_run i u ops) (zi_run i' u ops).
  Proof.
    induction ops as [|o ops IH]; intros i i' u H; [cbn; split; [exact H | repeat split]|].
    cbn [zi_run].
    pose proof (zi_step_w0 i i' (u ++ zop_extra o) (zop_ao o) (zop_alloc o) H) as Z.
    destruct (zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[i1 us] ob] rc] m].
    destruct (zi_step i' (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[i1' us'] ob'] rc'] m'].
    destruct Z as (Hi & -> & -> & -> & ->). cbv beta iota.
    pose proof (IH i1 i1' (skipn (Z.to_nat us) (u ++ zop_extra o)) Hi) as R.
    destruct (zi_run i1 (skipn (Z.to_nat us) (u ++ zop_extra o)) ops) as [[[a u2] c2] o2].
    destruct (zi_run i1' (skipn (Z.to_nat us) (u ++ zop_extra o)) ops) as [[[a' u2'] c2'] o2'].
    destruct R as (Ha & -> & -> & ->). cbn. split; [exact Ha | repeat split].
  Qed.
End Sess.

End RtBudS.
