(*        (Part D, unit E cell E9p,           ): the call-level pieces of the inflate invariant after inflatePrime (see
   InflInvC; UIc and wpad are spec/zmodel/InflateInvC's): the padded icall cpad and iregs rpad (the parts of wpad: 4 zero
   bytes in front of the input, next_in / next / in at +4) and cunpad (next_in back). The model facts the J6U call layer
   takes as named hypotheses (       , E9p model part): ENTRYc (pinvc of the padded entry record), PADc (inflate's loop
   commutes with the padding), RCc (InflateRc.inf_loop_rc over pinvc) and POSTc (inflate_p keeps UIc).
   inf_loop_exitc (the loop's exit facts over pinvc) is proved here from DISPATCH_OKc. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv
     InflateGarbBase InflateGarb InflateInvKit InflateInvLoop InflateInvApi InflateInvCall InflateRc HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePad InflateTin InflatePadObliv.   (* zlib 1.4: PADc at Z_NEED_DICT *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the icall part of wpad, and next_in back (the input stays padded: the leave and ZRet never read it) *)
Definition cpad (c : icall) : icall := icset_next_in (icset_input c (arr_pad4 (ic_input c))) (ic_next_in c + IPAD).
Definition cunpad (c : icall) : icall := icset_next_in c (ic_next_in c - IPAD).
(** the iregs part of wpad *)
Definition rpad (r : iregs) : iregs := irset_in (irset_next r (ir_next r + IPAD)) (ir_in r + IPAD).

Lemma wpad_mkW : forall s c r, wpad (mkW s c r) = mkW s (cpad c) (rpad r).
Proof. reflexivity. Qed.
Lemma zret_cunpad : forall c rc, zret_of_icall (cunpad (cpad c)) rc = zret_of_icall c rc.
Proof. intros c rc. destruct c. unfold zret_of_icall, cunpad, cpad. cbn. f_equal. lia. Qed.

(** ENTRYc: the padded entry record of a call satisfies pinvc *)
Definition entryc_stmt : Prop := forall s zc,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + IPAD < 2 ^ 32 -> WCL s ->   (* E9z window: InfcCall.entryc's WCL *)
  pinvc (zlength (zc_input zc) + IPAD) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
        (wpad (W1M s (icall_of_zcall zc))).

(** PADc: inflate's loop commutes with the padding *)
(* zlib 1.4 (                 ; the     's        (b) of       , STATEMENT CHANGE). 1.4's DICT arm writes total_in
   before it returns Z_NEED_DICT (inflate.c l.709-712; InflateTin.tinR), and it reads `in`, which wpad shifts by IPAD.
   So at that one return the padded run's total_in has IPAD more inside the wrap32 than the plain run's; everywhere
   else the loop commutes with the padding as before (InflatePad.inf_loop_pad_ex). The statement keeps its equation
   shape, so that its citers still rewrite with it:
   - [tpad w]: the padded run's total_in, from the plain final record w;
   - [wpadS stop w]: the padded run's final record ([wpad w] but at SRet Z_NEED_DICT);
   - [tmach w], [ndfix rc w], [lfix stop w]: what the MACHINE holds at a return. The code computes total_in from the
     frame's `in`, which is the plain avail_in (NI - IPAD), so at Z_NEED_DICT memory has the PLAIN total_in:
     [lfix stop (wpadS stop w) = wpad w] (lfix_wpadS). The loop statements state memory for [lfix stop w']. *)
Definition tpad (w : iw) : Z :=
  wrap64 (ic_total_in (w_c w) - wrap32 (ir_in (w_r w) - ic_avail_in (w_c w))
          + wrap32 (ir_in (w_r w) + IPAD - ic_avail_in (w_c w))).
Definition wpadS (stop : istop) (w : iw) : iw :=
  match stop with
  | SLeave => wpad w
  | SRet rc => if rc =? Z_NEED_DICT then wpad (InflatePad.tin_set w (tpad w)) else wpad w
  end.
Definition padc_stmt : Prop := forall (iv : ivariant) (flush : Z) (w : iw),
  inf_loop iv flush (wpad w)
  = (fst (inf_loop iv flush w), wpadS (fst (inf_loop iv flush w)) (snd (inf_loop iv flush w))).

Definition tmach (w : iw) : Z :=
  wrap64 (ic_total_in (w_c w) - wrap32 (ir_in (w_r w) - ic_avail_in (w_c w))
          + wrap32 (ir_in (w_r w) - IPAD - ic_avail_in (w_c w))).
Definition ndfix (rc : Z) (w : iw) : iw := if rc =? Z_NEED_DICT then InflatePad.tin_set w (tmach w) else w.
Definition lfix (stop : istop) (w : iw) : iw := match stop with SLeave => w | SRet rc => ndfix rc w end.

Section PadTin.
Local Arguments wrap64 : simpl never.
Local Arguments wrap32 : simpl never.

Lemma wrap64_sub_add : forall x a b, wrap64 (wrap64 x - a + b) = wrap64 (x - a + b).
Proof.
  intros x a b. rewrite !wrap64_mod.
  rewrite <- (Z.mod_add (x - a + b) (- (x / 2 ^ 64)) (2 ^ 64)) by lia.
  f_equal. pose proof (Z.div_mod x (2 ^ 64) ltac:(lia)). lia.
Qed.

Lemma tmach_tpad_Z : forall T i a, wrap64 T = T ->
  wrap64 (wrap64 (T - wrap32 (i - a) + wrap32 (i + IPAD - a)) - wrap32 (i + IPAD - a) + wrap32 (i + IPAD - IPAD - a)) = T.
Proof.
  intros T i a H. rewrite wrap64_sub_add. replace (i + IPAD - IPAD - a) with (i - a) by lia.
  rewrite <- H at 2. f_equal. lia.
Qed.

(** the padded final record is the plain one padded, with some total_in *)
Lemma wpadS_tin : forall stop w, exists t, wpadS stop w = wpad (InflatePad.tin_set w t).
Proof.
  intros [|rc] w; cbn [wpadS].
  - exists (ic_total_in (w_c w)). rewrite InflatePad.tin_set_id. reflexivity.
  - destruct (rc =? Z_NEED_DICT); [eexists; reflexivity|].
    exists (ic_total_in (w_c w)). rewrite InflatePad.tin_set_id. reflexivity.
Qed.

(** the machine's record at the padded run's end is the plain final record, padded *)
Lemma lfix_wpadS : forall stop w,
  (stop = SRet Z_NEED_DICT -> wrap64 (ic_total_in (w_c w)) = ic_total_in (w_c w)) ->
  lfix stop (wpadS stop w) = wpad w.
Proof.
  intros [|rc] w H; cbn [lfix wpadS]; [reflexivity|]. unfold ndfix.
  destruct (Z.eqb_spec rc Z_NEED_DICT) as [->|NE]; [| reflexivity].
  specialize (H eq_refl). destruct w as [s c r]. destruct c, r.
  unfold InflatePad.tin_set, wpad, tmach, tpad in *. cbn in H |- *.
  rewrite (tmach_tpad_Z _ _ _ H). reflexivity.
Qed.

(** at Z_NEED_DICT the plain total_in is a wrap64 (InflateTin.inf_loop_tin_nd) *)
Lemma nd_tin_wrap : forall iv flush w, fst (inf_loop iv flush w) = SRet Z_NEED_DICT ->
  wrap64 (ic_total_in (w_c (snd (inf_loop iv flush w)))) = ic_total_in (w_c (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H. pose proof (InflateTin.inf_loop_tin_nd iv flush w H) as E.
  unfold InflateTin.tinw in E. rewrite E. apply wrap64_idem.
Qed.

(** PADc holds at 1.4 (from the model's InflatePad.inf_loop_pad_ex and InflateTin.inf_loop_tin_nd) *)
Theorem padc_proof : padc_stmt.
Proof.
  intros iv flush w.
  destruct (InflatePad.inf_loop_pad_ex iv flush w) as (t & EP & Et).
  pose proof (InflateTin.inf_loop_tin_nd iv flush (wpad w)) as NP.
  pose proof (InflateTin.inf_loop_tin_nd iv flush w) as NQ.
  rewrite EP in NP |- *. cbn [fst snd] in NP.
  destruct (inf_loop iv flush w) as [stop pf]. cbn [fst snd] in *.
  f_equal. destruct stop as [|rc]; cbn [wpadS].
  - rewrite (Et ltac:(discriminate)). rewrite InflatePad.tin_set_id. reflexivity.
  - destruct (Z.eqb_spec rc Z_NEED_DICT) as [->|NE].
    + specialize (NP eq_refl). specialize (NQ eq_refl). do 2 f_equal.
      destruct pf as [s c r]. destruct c, r. destruct w as [s0 c0 r0]. destruct c0, r0.
      unfold InflateTin.tinw, InflatePad.tin_set, wpad, tpad in *. cbn in NP, NQ |- *.
      rewrite NP, NQ. rewrite wrap64_sub_add. f_equal. lia.
    + rewrite (Et ltac:(intros E; injection E as E; exact (NE E))). rewrite InflatePad.tin_set_id. reflexivity.
Qed.
End PadTin.

(** the exit facts of the padded run, read on the plain final record padded (they do not look at total_in): what
    `rewrite PADC in X` gave at 1.3.1 *)
Lemma exitc_pad : padc_stmt -> forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
  (LRNGq NI NO WN TOT0 (snd (inf_loop iv flush (wpad w))) /\ sinv (w_s (snd (inf_loop iv flush (wpad w))))
   /\ bcnt (snd (inf_loop iv flush (wpad w))) /\ cks (w_s (snd (inf_loop iv flush (wpad w))))
   /\ (forall rc, fst (inf_loop iv flush (wpad w)) = SRet rc ->
         is_hold (w_s (snd (inf_loop iv flush (wpad w)))) = ir_hold (w_r (snd (inf_loop iv flush (wpad w))))
         /\ is_bits (w_s (snd (inf_loop iv flush (wpad w)))) = ir_bits (w_r (snd (inf_loop iv flush (wpad w)))))) ->
  LRNGq NI NO WN TOT0 (wpad (snd (inf_loop iv flush w))) /\ sinv (w_s (wpad (snd (inf_loop iv flush w))))
  /\ bcnt (wpad (snd (inf_loop iv flush w))) /\ cks (w_s (wpad (snd (inf_loop iv flush w))))
  /\ (forall rc, fst (inf_loop iv flush w) = SRet rc ->
        is_hold (w_s (wpad (snd (inf_loop iv flush w)))) = ir_hold (w_r (wpad (snd (inf_loop iv flush w))))
        /\ is_bits (w_s (wpad (snd (inf_loop iv flush w)))) = ir_bits (w_r (wpad (snd (inf_loop iv flush w))))).
Proof.
  intros PADC iv flush NI NO WN TOT0 w X. rewrite (PADC iv flush w) in X. cbn [fst snd] in X.
  pose proof (nd_tin_wrap iv flush w) as NDW.
  destruct (inf_loop iv flush w) as [stop pf]. cbn [fst snd] in *.
  destruct stop as [|rc]; cbn [wpadS] in X; [exact X|].
  destruct (Z.eqb_spec rc Z_NEED_DICT) as [->|NE]; [| exact X].
  specialize (NDW eq_refl).
  (* LRNGq has the range of total_in: the plain one is a wrap64 here (NDW); everything else does not look at it *)
  assert (TR : 0 <= ic_total_in (w_c pf) < 2 ^ 64) by (rewrite <- NDW, wrap64_mod; apply Z.mod_pos_bound; lia).
  destruct X as (LR & R2). split; [| destruct pf as [s c r]; destruct c; exact R2].
  unfold LRNGq in LR |- *. destruct pf as [s c r]. destruct c.
  cbn in TR, LR |- *.
  repeat match goal with |- _ /\ _ => split end; first [exact (proj1 TR) | exact (proj2 TR) | apply LR].
Qed.

(** the same under the arbitrary-pad layer, on a destructed run (the non-header citers' shape) *)
Lemma exitc_spadS : forall pd NI NO WN TOT0 stop pf,
  (stop = SRet Z_NEED_DICT -> wrap64 (ic_total_in (w_c pf)) = ic_total_in (w_c pf)) ->
  (LRNGq NI NO WN TOT0 (InflatePadObliv.spad pd (wpadS stop pf)) /\ sinv (w_s (InflatePadObliv.spad pd (wpadS stop pf)))
   /\ bcnt (InflatePadObliv.spad pd (wpadS stop pf)) /\ cks (w_s (InflatePadObliv.spad pd (wpadS stop pf)))
   /\ (forall rc, stop = SRet rc ->
         is_hold (w_s (InflatePadObliv.spad pd (wpadS stop pf))) = ir_hold (w_r (InflatePadObliv.spad pd (wpadS stop pf)))
         /\ is_bits (w_s (InflatePadObliv.spad pd (wpadS stop pf))) = ir_bits (w_r (InflatePadObliv.spad pd (wpadS stop pf))))) ->
  LRNGq NI NO WN TOT0 (InflatePadObliv.spad pd (wpad pf)) /\ sinv (w_s (InflatePadObliv.spad pd (wpad pf)))
  /\ bcnt (InflatePadObliv.spad pd (wpad pf)) /\ cks (w_s (InflatePadObliv.spad pd (wpad pf)))
  /\ (forall rc, stop = SRet rc ->
        is_hold (w_s (InflatePadObliv.spad pd (wpad pf))) = ir_hold (w_r (InflatePadObliv.spad pd (wpad pf)))
        /\ is_bits (w_s (InflatePadObliv.spad pd (wpad pf))) = ir_bits (w_r (InflatePadObliv.spad pd (wpad pf)))).
Proof.
  intros pd NI NO WN TOT0 stop pf NDW X.
  destruct stop as [|rc]; cbn [wpadS] in X; [exact X|].
  destruct (Z.eqb_spec rc Z_NEED_DICT) as [->|NE]; [| exact X].
  specialize (NDW eq_refl).
  assert (TR : 0 <= ic_total_in (w_c pf) < 2 ^ 64) by (rewrite <- NDW, wrap64_mod; apply Z.mod_pos_bound; lia).
  destruct X as (LR & R2). split; [| destruct pf as [s c r]; destruct c; exact R2].
  unfold LRNGq in LR |- *. destruct pf as [s c r]. destruct c.
  cbn in TR, LR |- *.
  repeat match goal with |- _ /\ _ => split end; first [exact (proj1 TR) | exact (proj2 TR) | apply LR].
Qed.

(** the same for any fact that does not look at total_in (use: `pattern (wpadS stop w) in X; apply wpadS_blindP in X`) *)
Lemma wpadS_blindP : forall (P : iw -> Prop) stop w,
  (forall w0 t, P (wpad (InflatePad.tin_set w0 t)) -> P (wpad w0)) -> P (wpadS stop w) -> P (wpad w).
Proof. intros P stop w H HP. destruct (wpadS_tin stop w) as (t & E). rewrite E in HP. exact (H w t HP). Qed.
(** facts about the leave: there wpadS is wpad *)
Lemma wpadS_leaveP : forall (P : iw -> Prop) (Q : Z -> Prop) stop w,
  match stop with SLeave => P (wpadS stop w) | SRet rc => Q rc end ->
  match stop with SLeave => P (wpad w) | SRet rc => Q rc end.
Proof. intros P Q [|rc] w H; exact H. Qed.
Lemma wpadS_leave_pair : forall (A : Type) (F : iw -> A) stop w (a : A),
  (stop, F (wpad w)) = (SLeave, a) -> (stop, F (wpadS stop w)) = (SLeave, a).
Proof. intros A F stop w a E. injection E as -> <-. reflexivity. Qed.

(** the same two facts under the arbitrary-pad layer (InflatePadObliv.spad changes the input bytes only) *)
Lemma lfix_spad_wpadS : forall pd stop w,
  (stop = SRet Z_NEED_DICT -> wrap64 (ic_total_in (w_c w)) = ic_total_in (w_c w)) ->
  lfix stop (InflatePadObliv.spad pd (wpadS stop w)) = InflatePadObliv.spad pd (wpad w).
Proof.
  intros pd [|rc] w H; cbn [lfix wpadS]; [reflexivity|]. unfold ndfix.
  destruct (Z.eqb_spec rc Z_NEED_DICT) as [->|NE]; [| reflexivity].
  pose proof (lfix_wpadS (SRet Z_NEED_DICT) w H) as E. cbn [lfix wpadS] in E. unfold ndfix in E.
  rewrite Z.eqb_refl in E. rewrite <- E. destruct w as [s c r]. destruct c, r. reflexivity.
Qed.
Lemma wr_spad_wpadS : forall pd stop w,
  w_r (InflatePadObliv.spad pd (wpadS stop w)) = w_r (InflatePadObliv.spad pd (wpad w)).
Proof.
  intros pd [|rc] [s c r]; cbn [wpadS]; [reflexivity|]. destruct (rc =? Z_NEED_DICT); reflexivity.
Qed.

(** RCc: InflateRc.inf_loop_rc over pinvc *)
Definition rcc_stmt : Prop := forall (iv : ivariant) (flush NI NO WN TOT0 : Z), 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  forall w, pinvc NI NO WN TOT0 w -> RB w ->
    let r := inf_loop iv flush w in
    match fst r with SLeave => RL (retw (snd r)) | SRet rc => RR rc end.

(** POSTc: the state part of InflateCall.inflate_p_post over UIc *)
Definition postc_stmt : Prop := forall (iv : ivariant) ans s zc flush,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + IPAD < 2 ^ 32 -> WCL s -> UIc (fst (fst (inflate_p iv ans s zc flush))).   (* E9z window *)

(** InflateInvLoop.inf_loop_exit over pinvc, from DISPATCH_OKc *)
Section Exit.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis DISPATCH : dispatch_okc_stmt.

  Theorem inf_loop_exitc : forall w, pinvc NI NO WN TOT0 w ->
    let r := inf_loop iv flush w in let w' := snd r in
    LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ bcnt w' /\ cks (w_s w')
    /\ (forall rc, fst r = SRet rc -> is_hold (w_s w') = ir_hold (w_r w') /\ is_bits (w_s w') = ir_bits (w_r w')).
  Proof.
    intros w PI. cbv zeta. rewrite (inf_loop_iter iv flush). generalize (Z.to_nat (gfuel w)) as n. intros n. revert PI. revert w.
    induction n as [|n IH]; intros w PI.
    - cbn. destruct PI as (_ & LR & SI & _ & BI & KI & _). split; [exact LR|]. split; [exact SI |]. split; [exact BI|]. split; [exact (proj1 KI)|].
      intros rc X; discriminate X.
    - rewrite iterK_gstep_S. destruct (DISPATCH iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
      destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [apostc] in A.
      + apply IH. exact (proj1 A).
      + cbn [fst snd]. destruct A as (A0 & A1 & A2 & A4 & _). split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [exact A4|].
        intros rc X; discriminate X.
      + cbn [fst snd]. destruct A as (A0 & A1 & A2 & A3 & A4 & _). split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [exact A4|].
        intros _ _; exact A3.
  Qed.
End Exit.
