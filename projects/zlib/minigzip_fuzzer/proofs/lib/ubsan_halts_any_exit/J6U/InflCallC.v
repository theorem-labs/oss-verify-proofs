(*        (Part D, unit E cell E9p, 2026-10-27): the call-level pieces of the inflate invariant after inflatePrime (see
   InflInvC; UIc and wpad are spec/zmodel/InflateInvC's): the padded icall cpad and iregs rpad (the parts of wpad: 4 zero
   bytes in front of the input, next_in / next / in at +4) and cunpad (next_in back). The model facts the J6U call layer
   takes as named hypotheses (       , E9p model part): ENTRYc (pinvc of the padded entry record), PADc (inflate's loop
   commutes with the padding), RCc (InflateRc.inf_loop_rc over pinvc) and POSTc (inflate_p keeps UIc).
   inf_loop_exitc (the loop's exit facts over pinvc) is proved here from DISPATCH_OKc. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv
     InflateGarbBase InflateGarb InflateInvKit InflateInvLoop InflateInvApi InflateInvCall InflateRc HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.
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
Definition padc_stmt : Prop := forall (iv : ivariant) (flush : Z) (w : iw),
  inf_loop iv flush (wpad w) = (fst (inf_loop iv flush w), wpad (snd (inf_loop iv flush w))).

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
