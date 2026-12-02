(*           (                helper, Zi inflate_stmtA chain), AU SPEED EDITION of                             the
   Both-route port (port_r4 +             + retarget_r5 +             over Both D17b/Both/DUA/Zi/A_infwWGm.v
           ) failed      (Qed 28 s). This text is          's placed ASan twin                             (md5
           ,      ) word for word (    copy: its image-free speed edits uw_restW / rest_totW / rest_chkW / rest_winW and
   the conversion cure of w_grant_modelA), with only its image / path lines moved to AU: the Require lines of
   Zi.A_infwWm / ZiRepA / AddrAU / LayoutA (DUA -> DUAU) and AddrA.img_hi -> AddrAU.img_hi (                 ). *)
(* g-residue (inflate() G6 case G, the model side,           ): the hooked call's granted result (A_infwWm.kfWA at a
   Some) against the machine's state after updatewindow (the UWC socket r4 names it: uw_core over uw_fresh at the
   leave's state, any garbage):
   - SEQ_transW: SEQ is transitive (every liveness test reads the core: mode, flags, wrap);
   - uw_fieldsW, uw_iset_totalW, uw_iset_checkW, uw_sL_commW: updatewindow's fresh window and copy commute with the
     leave's totals and check (InflA's leave runs the tail before updatewindow, inflate.c after);
   - w_grant_modelA: the granted result's state is a SEQ twin's of that machine state, its return record the leave's
     (cL at retv); the twin's grant is J6A's (InflA_CallWb's), and both grants carry the same block (SEQ_INFL16G). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Inflate InflateArms InflateHead GzHeader Prog HarnessFacts InflateInvApi InflateHmBridge InflateIeq InflateIeqApi InflateIeqHarness InflateIeq16 InflateCarDef InflateInvCall InflateArms InflateCarInflate InflateResFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.   (* zlib 1.4: the requested pair (w_grant_rqp*A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.               (* ihm_rq: the hooked inflate keeps the pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWm ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.
#[local] Transparent InflateArms.UPDATE_CHECK_bytes.
Create HintDb totdb.
Create HintDb chkdb.

(** ** SEQ is transitive *)
Lemma SEQ_transW : forall s1 s2 s3, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ s2 s3 -> InflateIeq.SEQ s1 s3.
Proof.
  intros s1 s2 s3 H12 H23. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct H12 as (C12 & K12 & L12 & O12 & Wa12 & X12 & LB12 & DB12 & DY12 & AL12 & AW12 & AC12 & AWi12 & LL12 & CL12
                   & CO12 & WI12 & WD1 & SY12).
  destruct H23 as (C23 & K23 & L23 & O23 & Wa23 & X23 & LB23 & DB23 & DY23 & AL23 & AW23 & AC23 & AWi23 & LL23 & CL23
                   & CO23 & WI23 & WD2 & SY23).
  pose proof C12 as C12'. unfold InflateIeq.icoreq in C12'.
  injection C12' as Em _ Ewr _ Efl _ _ _ _ _ Ewh _ _ _ _ _ _ Ene _ _ _.
  assert (ECK : InflateIeq.live_check s2 = InflateIeq.live_check s1)
    by (unfold InflateIeq.live_check; cbv zeta; rewrite Em, Efl, Ewr; reflexivity).
  assert (ELL : InflateIeq.live_length s2 = InflateIeq.live_length s1)
    by (unfold InflateIeq.live_length; cbv zeta; rewrite Em, Efl; reflexivity).
  split; [rewrite C23; exact C12|].
  split; [intros H; rewrite (K23 ltac:(rewrite ECK; exact H)); exact (K12 H)|].
  split; [intros H; rewrite (L23 ltac:(rewrite ELL, Em; exact H)); exact (L12 H)|].
  split; [intros H; rewrite (O23 ltac:(rewrite Em; exact H)); exact (O12 H)|].
  split; [intros H; rewrite (Wa23 ltac:(rewrite Em; exact H)); exact (Wa12 H)|].
  split; [intros H; rewrite (X23 ltac:(rewrite Em; exact H)); exact (X12 H)|].
  split; [intros H; rewrite (LB23 ltac:(rewrite Em; exact H)); exact (LB12 H)|].
  split; [intros H; rewrite (DB23 ltac:(rewrite Em; exact H)); exact (DB12 H)|].
  split.
  { intros H. destruct (DY12 H) as (A1 & A2 & A3 & A4). destruct (DY23 ltac:(rewrite Em; exact H)) as (B1 & B2 & B3 & B4).
    rewrite B1, B2, B3, B4. split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4]. }
  split; [rewrite AL23; exact AL12|]. split; [rewrite AW23; exact AW12|]. split; [rewrite AC23; exact AC12|].
  split; [rewrite AWi23; exact AWi12|].
  split.
  { intros H j Hj. assert (EH : is_have s2 = is_have s1).
    { destruct (DY12 ltac:(unfold InflateIeq.live_dyn; rewrite H; reflexivity)) as (_ & _ & _ & E). exact E. }
    rewrite (LL23 ltac:(rewrite Em; exact H) j ltac:(rewrite EH; exact Hj)). exact (LL12 H j Hj). }
  split.
  { intros H i Hi0 Hi. assert (EH : is_have s2 = is_have s1).
    { destruct (DY12 ltac:(unfold InflateIeq.live_dyn; rewrite H; cbv; reflexivity)) as (_ & _ & _ & E). exact E. }
    rewrite (CL23 ltac:(rewrite Em; exact H) i Hi0 ltac:(rewrite EH; exact Hi)). exact (CL12 H i Hi0 Hi). }
  split.
  { intros H i Hi. rewrite (CO23 ltac:(rewrite Em; exact H) i ltac:(rewrite Ene; exact Hi)). exact (CO12 H i Hi). }
  split; [intros i Hi; rewrite (WI23 i ltac:(rewrite Ewh; exact Hi)); exact (WI12 i Hi)|].
  split; [exact WD1|].
  intros H. rewrite (SY23 ltac:(rewrite Em; exact H)). exact (SY12 H).
Qed.

(** ** updatewindow's fresh window and copy against the leave's totals and check (InflateHmBridge.uw_core_len's
    method: setters of other fields commute by conversion, the window tests read through) *)
Lemma tot_wsizeW : forall s t v, iset_wsize (iset_total s t) v = iset_total (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma tot_whaveW : forall s t v, iset_whave (iset_total s t) v = iset_total (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma tot_wnextW : forall s t v, iset_wnext (iset_total s t) v = iset_total (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma tot_windowW : forall s t v, iset_window (iset_total s t) v = iset_total (iset_window s v) t. Proof. reflexivity. Qed.
Lemma tot_is_wsizeW : forall s t, is_wsize (iset_total s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma tot_is_wbitsW : forall s t, is_wbits (iset_total s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma tot_is_whaveW : forall s t, is_whave (iset_total s t) = is_whave s. Proof. reflexivity. Qed.
Lemma tot_is_wnextW : forall s t, is_wnext (iset_total s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma tot_is_windowW : forall s t, is_window (iset_total s t) = is_window s. Proof. reflexivity. Qed.
#[local] Hint Rewrite tot_wsizeW tot_whaveW tot_wnextW tot_windowW tot_is_wsizeW tot_is_wbitsW tot_is_whaveW
  tot_is_wnextW tot_is_windowW : totdb.
Lemma chk_wsizeW : forall s t v, iset_wsize (iset_check s t) v = iset_check (iset_wsize s v) t. Proof. reflexivity. Qed.
Lemma chk_whaveW : forall s t v, iset_whave (iset_check s t) v = iset_check (iset_whave s v) t. Proof. reflexivity. Qed.
Lemma chk_wnextW : forall s t v, iset_wnext (iset_check s t) v = iset_check (iset_wnext s v) t. Proof. reflexivity. Qed.
Lemma chk_windowW : forall s t v, iset_window (iset_check s t) v = iset_check (iset_window s v) t. Proof. reflexivity. Qed.
Lemma chk_is_wsizeW : forall s t, is_wsize (iset_check s t) = is_wsize s. Proof. reflexivity. Qed.
Lemma chk_is_wbitsW : forall s t, is_wbits (iset_check s t) = is_wbits s. Proof. reflexivity. Qed.
Lemma chk_is_whaveW : forall s t, is_whave (iset_check s t) = is_whave s. Proof. reflexivity. Qed.
Lemma chk_is_wnextW : forall s t, is_wnext (iset_check s t) = is_wnext s. Proof. reflexivity. Qed.
Lemma chk_is_windowW : forall s t, is_window (iset_check s t) = is_window s. Proof. reflexivity. Qed.
#[local] Hint Rewrite chk_wsizeW chk_whaveW chk_wnextW chk_windowW chk_is_wsizeW chk_is_wbitsW chk_is_whaveW
  chk_is_wnextW chk_is_windowW : chkdb.

(*           SPEED (r2 port): uw_core's first stage (the wsize = 0 reset) named off: uw_core = uw_restW (stage 1)
   by conversion (uw_restW is HarnessFacts.uw_core's body after its first let, word for word); the commuting lemmas
   are proved on uw_restW, so cbv zeta never copies the stage-1 test (4.9 s -> under 0.9 s per sentence) *)
Definition uw_restW (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      s.
Lemma uw_core_restW : forall s src e cp, HarnessFacts.uw_core s src e cp =
  uw_restW (if is_wsize s =? 0 then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s) src e cp.
Proof. reflexivity. Qed.
Lemma if_totW : forall (b : bool) x y t, (if b then iset_total x t else iset_total y t) = iset_total (if b then x else y) t.
Proof. destruct b; reflexivity. Qed.
Lemma if_chkW : forall (b : bool) x y t, (if b then iset_check x t else iset_check y t) = iset_check (if b then x else y) t.
Proof. destruct b; reflexivity. Qed.
Lemma rest_totW : forall s t src e cp, uw_restW (iset_total s t) src e cp = iset_total (uw_restW s src e cp) t.
Proof.
  intros s t src e cp. unfold uw_restW. cbv zeta. autorewrite with totdb.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
          cbv beta iota; autorewrite with totdb).
  all: reflexivity.
Qed.
Lemma rest_chkW : forall s t src e cp, uw_restW (iset_check s t) src e cp = iset_check (uw_restW s src e cp) t.
Proof.
  intros s t src e cp. unfold uw_restW. cbv zeta. autorewrite with chkdb.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
          cbv beta iota; autorewrite with chkdb).
  all: reflexivity.
Qed.

Lemma uw_core_totW : forall s t src e cp,
  HarnessFacts.uw_core (iset_total s t) src e cp = iset_total (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. rewrite !uw_core_restW.
  rewrite tot_is_wsizeW, tot_is_wbitsW, tot_wsizeW, tot_wnextW, tot_whaveW, if_totW.
  apply rest_totW.
Qed.

Lemma uw_core_chkW : forall s t src e cp,
  HarnessFacts.uw_core (iset_check s t) src e cp = iset_check (HarnessFacts.uw_core s src e cp) t.
Proof.
  intros s t src e cp. rewrite !uw_core_restW.
  rewrite chk_is_wsizeW, chk_is_wbitsW, chk_wsizeW, chk_wnextW, chk_whaveW, if_chkW.
  apply rest_chkW.
Qed.

Section Uw.
  Variables (b : Prog.blk) (g : Z -> Z) (src : arr) (e copy : Z).
  Local Abbreviation U s := (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e copy).

  Lemma uw_fieldsW : forall s,
    is_wrap (U s) = is_wrap s /\ is_total (U s) = is_total s /\ is_flags (U s) = is_flags s
    /\ is_check (U s) = is_check s /\ is_bits (U s) = is_bits s /\ is_last (U s) = is_last s
    /\ is_mode (U s) = is_mode s.
  Proof.
    intros s. destruct (HB.uw_core_fields (HarnessFacts.uw_fresh s b g) src e copy) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    rewrite F1, F2, F3, F4, F5, F6, F7. repeat split; reflexivity.
  Qed.

  Lemma uw_iset_totalW : forall s t, U (iset_total s t) = iset_total (U s) t.
  Proof.
    intros s t. change (HarnessFacts.uw_fresh (iset_total s t) b g) with (iset_total (HarnessFacts.uw_fresh s b g) t).
    apply uw_core_totW.
  Qed.

  Lemma uw_iset_checkW : forall s k, U (iset_check s k) = iset_check (U s) k.
  Proof.
    intros s k. change (HarnessFacts.uw_fresh (iset_check s k) b g) with (iset_check (HarnessFacts.uw_fresh s b g) k).
    apply uw_core_chkW.
  Qed.

  Lemma uw_sL_commW : forall (v : InflCtx6.icv) s c r,
    Infl6C.sL (U s) c r = U (Infl6C.sL s c r) /\ Infl6C.cL v (U s) c r = Infl6C.cL v s c r.
  Proof.
    intros v s c r. destruct (uw_fieldsW s) as (Fw & Ft & Ff & Fk & _).
    assert (EN : Infl6B.noupd (U s) r = Infl6B.noupd s r) by (unfold Infl6B.noupd; rewrite Fw; reflexivity).
    assert (EK : Infl6C.ckA (U s) c r = Infl6C.ckA s c r)
      by (unfold Infl6C.ckA, InflateArms.UPDATE_CHECK_bytes; rewrite Ff, Fk; reflexivity).
    assert (ES : Infl6C.sL (U s) c r = U (Infl6C.sL s c r)).
    { unfold Infl6C.sL, Infl6B.sT. rewrite EN, EK, Ft.
      destruct (Infl6B.noupd s r); [rewrite uw_iset_totalW; reflexivity|].
      rewrite uw_iset_checkW, uw_iset_totalW. reflexivity. }
    split; [exact ES|].
    unfold Infl6C.cL. rewrite EN, EK, ES. f_equal.
    destruct (uw_fieldsW (Infl6C.sL s c r)) as (_ & _ & _ & _ & Fb & Fl & Fm).
    unfold Infl6B.dtv. rewrite Fb, Fl, Fm. reflexivity.
  Qed.
End Uw.

(** ** the granted result against the machine's updated leave state (any garbage g on the machine side) *)
Lemma w_grant_modelA : forall (v : InflCtx6.icv) ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1,
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT ->
  Inflate.inflateStateCheck ist = false -> is_head ist = 0 -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true ->
  is_window_blk (w_s (RESTORE wp)) = None ->
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR s0 r0) b g') (ic_outbuf (Infl6B.cR c0 r0))
            (ic_next_out (Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
         (Infl6B.cR c0 r0) r0) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  InflateIeq.SEQ (fst (fst X))
    (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Z.to_N t) g)
       (ic_outbuf (Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0))
  /\ snd (fst X) = zret_of_icall (Infl6C.cL v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Infl6B.retv v flush r0)
  /\ snd X = hd1.
Proof.
  intros v ist sT zc flush s0 c0 r0 wh wp hd1 t garb g so1 CARi ZC N4 SQ Hc H0 G ELp SRL NN WN HI HO EGT. cbv zeta.
  set (a1 := Some (Z.to_N t, garb t)).
  unfold A_infwWm.kfWA. cbv beta iota. fold a1.
  (* the hooked leave asks and is granted: lv_so is Some *)
  assert (NN' : HB.lv_so flush wp a1 <> None).
  { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
    destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
  (* the model's grant is inflate_p's at a1 (leave_same), up to a dead length *)
  assert (ERM : fst (HarnessFacts.inflate_p ivar_16 a1 ist zc flush) = HB.lv_fin flush wp (HB.lv_so flush wp a1)).
  { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota. symmetry.
    exact (HB.leave_same flush wp a1 G NN'). }
  assert (H0wp : is_head (w_s wp) = 0)
    by exact (ZiInflDU.loop_head0 ivar_16 flush (HB.went ist zc) wp ltac:(rewrite ZiInflDU.went_head; exact H0)
                ltac:(rewrite ELp; reflexivity)).
  assert (BR : HB.brel (HB.lv_fin flush wh (HB.lv_so flush wh a1)) (HB.lv_fin flush wp (HB.lv_so flush wp a1))).
  { destruct SRL as [-> | (l & -> & DW & Ll)]; [apply HB.brel_refl|].
    rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a1) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
    cbn [option_map]. rewrite HB.lv_fin_len_some. cbn [HB.lv_fin snd].
    apply HB.brel_len. right. split; [| exact Ll].
    apply HB.dead_live. rewrite (HB.lv_so_mode flush wp a1 s' ES). exact (proj1 DW). }
  assert (HT : InflateIeq.hlen_live (is_mode (fst (HB.lv_fin flush wp (HB.lv_so flush wp a1)))) = true ->
               is_length (fst (HB.lv_fin flush wh (HB.lv_so flush wh a1)))
               = is_length (fst (HB.lv_fin flush wp (HB.lv_so flush wp a1)))).
  { intros HH. destruct SRL as [-> | (l & -> & DW & Ll)]; [reflexivity|]. exfalso.
    destruct (HB.lv_so flush wp a1) as [s'|] eqn:ES; [| exact (NN' eq_refl)].
    cbn [HB.lv_fin fst] in HH. rewrite (HB.lv_so_mode flush wp a1 s' ES) in HH.
    destruct DW as (_ & DH). rewrite (DH H0wp) in HH. discriminate HH. }
  (* the twin's grant at the machine's garbage: leave_tail after the window, the tail commuted through *)
  pose proof (EGT (Z.to_N t) g) as EG.
  destruct (Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (Infl6C.leave_tail_eq v flush _ (Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (uw_sL_commW (Z.to_N t) g (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))) v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  (* the two grants carry the same block (SEQ_INFL16G) *)
  destruct (InflateIeq16.SEQ_INFL16G a1 (Some (Z.to_N t, g)) ist sT zc flush eq_refl CARi ZC N4 SQ)
    as (_ & (ZEQ & SQR) & EDT).
  (* (C) the conversion cure (                 ; the statement is untouched): the laid line was `rewrite ERM, EG in
     ZEQ, SQR, EDT. cbn [fst snd] in ZEQ, SQR, EDT.`: the cbn leaves no trace in the term, so at Qed the kernel met
     `fst (uw_core .., zret ..)` against `uw_core ..` where SQR is used, and on that tie it unfolds the RIGHT head,
     uw_core, over the whole state (Qed 23 s). Here the two components of EG are made by terms (f_equal, then the
     local projection equations FP / SP on variables) and rewritten in: nothing is left to convert *)
  assert (FP : forall (p : inflate_state) (q : ZRet), fst (p, q) = p) by reflexivity.
  assert (SP : forall (p : inflate_state) (q : ZRet), snd (p, q) = q) by reflexivity.
  pose proof (eq_trans (f_equal fst EG) (FP _ _)) as EGs.
  pose proof (eq_trans (f_equal snd EG) (SP _ _)) as EGz.
  rewrite EGs in SQR. rewrite EGz in ZEQ, EDT. rewrite ERM in ZEQ, SQR, EDT.
  pose proof (ZiInflHmU.brel_SEQ _ _ _ BR HT SQR) as SQJ.
  split; [exact SQJ|]. split; [| reflexivity].
  destruct BR as (_ & _ & _ & BRz). rewrite BRz.
  symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT).
Qed.

(** the granted result's own facts: its carrier (car_inflate on the run at a hooks' state that grants block t, schedule
    0) and its result ranges (infl_res_facts_car at the same answer, leave_same) *)
Lemma w_grant_factsA : forall (req garb : Z -> Z -> Z) ist zc flush hd wh wp hd1 (rq t : Z) so1,
  InflateCarDef.CAR ist -> is_head ist = 0 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  Inflate.inflateStateCheck ist = false -> HB.RG wp ->
  InflateArms.inf_loop ivar_16 flush (HB.went ist zc) = (InflateArms.SLeave, wp) -> HB.srel wh wp ->
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  InflateCarDef.CAR (fst (fst X))
  /\ InflateResFacts.res_facts (zlength (zc_input zc)) (zc_avail_out zc) (snd (fst X)).
Proof.
  intros req garb ist zc flush hd wh wp hd1 rq t so1 CARi H0 ZC N4 Hc G ELp SRL EALL. cbv zeta.
  unfold A_infwWm.kfWA. cbv beta iota.
  set (a := Some (Z.to_N t, garb t)).
  split.
  - (* the carrier: the run at a hooks' state that grants block t *)
    set (gg := mkG t 0 [] []).
    assert (HA : A_infwWm.HW.hk_ans garb gg = a).
    { unfold A_infwWm.HW.hk_ans, gg. cbn [zg_sched32 zg_cfg zg_tick].
      assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit 0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.lengthN].
        destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
        replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
      rewrite AB. reflexivity. }
    pose proof (EALL gg) as E. rewrite HA in E.
    exact (InflateCarInflate.car_inflate ivar_16 (hooksD req garb) ist zc flush hd gg _ _ eq_refl ZC N4 E CARi).
  - (* the ranges: inflate_p at the same answer has the same z_stream and output *)
    assert (NN' : HB.lv_so flush wp a <> None).
    { unfold HB.lv_so. destruct (HB.lv_need flush wp); [| discriminate].
      destruct (is_window_blk (fst (HB.lv_pre wp))); discriminate. }
    assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 a ist zc flush)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { rewrite (HB.inflate_p_went ivar_16 _ ist zc flush Hc), ELp. cbv beta iota.
      rewrite <- (HB.leave_same flush wp a G NN'). reflexivity. }
    pose proof (InflateResFacts.infl_res_facts_car a ist zc flush CARi H0 ZC N4) as RF. rewrite ERM in RF.
    assert (ESN : snd (HB.lv_fin flush wh (HB.lv_so flush wh a)) = snd (HB.lv_fin flush wp (HB.lv_so flush wp a))).
    { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|].
      rewrite HB.lv_so_len. destruct (HB.lv_so flush wp a) as [s'|] eqn:ES; [| exfalso; exact (NN' eq_refl)].
      cbn [option_map]. rewrite HB.lv_fin_len_some. reflexivity. }
    rewrite ESN. exact RF.
Qed.

(** zlib 1.4 (                 ): the requested pair (ZiSeqR.rqp) of the two granted states, for srep_infA's twin
    relation ZiSeqR.SEQr. NEW lemmas beside w_grant_modelA / w_grant_factsA, whose statements stand as they were
    (DUA/Zc/ZcInfWJFA cites them).
    - the machine's side: the socket's twin is the twin's granted inflate_p result (w_grant_modelA's EG step), and
      inflate_p keeps the pair (ZiKeepRq.inflate_p_rqp);
    - the model's side: the hooked run at a hooks' state that grants block t (w_grant_factsA's gg), and the hooked
      inflate keeps the pair (      's ZtKeepQ.ihm_rq). *)
Lemma w_grant_rqpA : forall (v : InflCtx6.icv) sT zc flush s0 c0 r0 t g,
  ir_in r0 = InflCtx6.cv_NI v - 4 -> 0 <= ir_out r0 - ir_left r0 < 2 ^ 32 ->
  (forall b g', fst (HarnessFacts.inflate_p ivar_16 (Some (b, g')) sT zc flush)
     = HarnessFacts.leave_tail flush
         (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR s0 r0) b g') (ic_outbuf (Infl6B.cR c0 r0))
            (ic_next_out (Infl6B.cR c0 r0)) (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
         (Infl6B.cR c0 r0) r0) ->
  ZiSeqR.rqp (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0) (Z.to_N t) g)
                (ic_outbuf (Infl6B.cR c0 r0)) (ir_put r0) (ir_out r0 - ir_left r0))
  = ZiSeqR.rqp sT.
Proof.
  intros v sT zc flush s0 c0 r0 t g HI HO EGT.
  pose proof (EGT (Z.to_N t) g) as EG.
  destruct (Infl6B.cR_fields c0 r0) as (Q01 & Q02 & Q03 & Q04 & _).
  rewrite (Infl6C.leave_tail_eq v flush _ (Infl6B.cR c0 r0) r0 Q01 Q04 Q03 HI HO) in EG.
  destruct (uw_sL_commW (Z.to_N t) g (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
              (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))) v (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0)
    as (C1 & C2).
  rewrite C1, C2 in EG. rewrite Q03, Q04, (ZIface.wrap32_id (ir_out r0 - ir_left r0) HO) in EG.
  pose proof (ZiKeepRq.inflate_p_rqp ivar_16 (Some (Z.to_N t, g)) sT zc flush) as K.
  (* (C) the conversion cure (                 ; the statement is untouched): the laid line was `rewrite EG in K.
     cbn [fst snd] in K. exact K.`: the cbn leaves no trace, so at Qed the kernel met `fst (uw_core .., zret ..)`
     against the goal's `uw_core ..` and unfolded uw_core (Qed 22 s). The projection is now a rewrite with a local
     equation on variables *)
  assert (FP : forall (p : inflate_state) (q : ZRet), fst (p, q) = p) by reflexivity.
  rewrite EG, FP in K. exact K.
Qed.

Lemma w_grant_rqpmA : forall (req garb : Z -> Z -> Z) ist zc flush hd wh hd1 (rq t : Z) so1,
  (forall g, InflateHead.inflate_hm ivar_16 (hooksD req garb) ist zc flush hd g
             = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (A_infwWm.HW.hk_ans garb g)), hd1),
                          A_infwWm.HW.hk_after req rq 1 g)) ->
  let X := A_infwWm.kfWA flush wh hd1 t garb (Some so1) in
  ZiSeqR.rqp (fst (fst X)) = ZiSeqR.rqp ist.
Proof.
  intros req garb ist zc flush hd wh hd1 rq t so1 EALL. cbv zeta.
  unfold A_infwWm.kfWA. cbv beta iota. cbn [fst].
  set (a := Some (Z.to_N t, garb t)).
  set (gg := mkG t 0 [] []).
  assert (HA : A_infwWm.HW.hk_ans garb gg = a).
  { unfold A_infwWm.HW.hk_ans, gg. cbn [zg_sched32 zg_cfg zg_tick].
    assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit 0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext []) t = false).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.lengthN].
      destruct (t <? 32); [apply Z.testbit_0_l|]. cbv zeta.
      replace ((Z.to_N ((t - 32) / 8) <? 0)%N) with false; [reflexivity|]. symmetry. apply N.ltb_ge. lia. }
    rewrite AB. reflexivity. }
  pose proof (EALL gg) as E. rewrite HA in E. revert E.
  destruct (HB.lv_fin flush wh (HB.lv_so flush wh a)) as [sx zx]. intros E. cbn [fst].
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** the granted states' block ids and head; the socket's twin is the grant with other window bytes *)
Lemma uw_blksW : forall s b g src e cp,
  is_self_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_self_blk s
  /\ is_window_blk (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = Some b
  /\ is_head (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_head s
  /\ is_wbits (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) = is_wbits s.
Proof.
  intros s b g src e cp. unfold HarnessFacts.uw_core. cbv zeta.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end; cbv beta iota).
  all: repeat split; reflexivity.
Qed.

Lemma win_wsizeW : forall s a v, iset_wsize (iset_window s a) v = iset_window (iset_wsize s v) a. Proof. reflexivity. Qed.
Lemma win_whaveW : forall s a v, iset_whave (iset_window s a) v = iset_window (iset_whave s v) a. Proof. reflexivity. Qed.
Lemma win_wnextW : forall s a v, iset_wnext (iset_window s a) v = iset_window (iset_wnext s v) a. Proof. reflexivity. Qed.
Lemma win_windowW : forall s a a', iset_window (iset_window s a) a' = iset_window s a'. Proof. reflexivity. Qed.
Lemma win_is_wsizeW : forall s a, is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
Lemma win_is_wbitsW : forall s a, is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
Lemma win_is_whaveW : forall s a, is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
Lemma win_is_wnextW : forall s a, is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
Create HintDb windb.
#[local] Hint Rewrite win_wsizeW win_whaveW win_wnextW win_windowW win_is_wsizeW win_is_wbitsW win_is_whaveW
  win_is_wnextW : windb.

(*           SPEED (r2 port): as uw_core_totW, through uw_restW *)
Lemma if_winW : forall (b : bool) x y a, (if b then iset_window x a else iset_window y a) = iset_window (if b then x else y) a.
Proof. destruct b; reflexivity. Qed.
Lemma rest_winW : forall X w src e cp, exists w',
  uw_restW (iset_window X w) src e cp = iset_window (uw_restW X src e cp) w'.
Proof.
  intros X w src e cp. exists (is_window (uw_restW (iset_window X w) src e cp)).
  unfold uw_restW. cbv zeta. autorewrite with windb.
  repeat (match goal with |- context [if ?c then _ else _] =>
            lazymatch c with context [if _ then _ else _] => fail | _ => destruct c end end;
          cbv beta iota; autorewrite with windb).
  all: reflexivity.
Qed.
Lemma uw_core_winW : forall X w src e cp, exists w',
  HarnessFacts.uw_core (iset_window X w) src e cp = iset_window (HarnessFacts.uw_core X src e cp) w'.
Proof.
  intros X w src e cp. rewrite !uw_core_restW.
  rewrite win_is_wsizeW, win_is_wbitsW, win_wsizeW, win_wnextW, win_whaveW, if_winW.
  apply rest_winW.
Qed.

(** isk_invA at a state with a window block (A_infwX6.isk_invA_of_car without a window on the entry's side) *)
Lemma isk_invA_winW : forall s s0 S W pv bw, InflateCarDef.CAR s -> ZiRepA.isk_invA s0 S 0 pv ->
  is_window_blk s = Some bw -> W <> 0 -> W mod 16 = 0 -> AddrAU.img_hi <= W -> W + arr_len (is_window s) <= 2 ^ 47 ->
  LayoutA.amem_rng W (arr_len (is_window s)) ->
  ZiRepA.isk_invA s S W pv.
Proof.
  intros s s0 S W pv bw CR IV EWB HW W16 WI WL WA.
  pose proof CR as (((SR & _ & WN) & SI & _) & _ & WB15 & _).
  unfold InflateInv.SRNGq in SR. unfold InflateInv.sinv in SI. cbv zeta in SI.
  cbn [iset_head is_mode is_wbits is_wsize is_whave is_wnext is_window is_window_blk] in SR, SI, WN.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepA.isk_invA in *. destruct IV as (V1 & V2 & V3 & V4 & V5 & V6 & _).
  rewrite EWB in WN. destruct WN as (WLn & WS).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|]. split; [exact V4|]. split; [exact V5|]. split; [exact V6|].
  split; [split; [intros E; exfalso; exact (HW E) | rewrite EWB; discriminate]|].
  split.
  { intros _. split; [lia|]. split; [exact WLn|]. split; [exact W16|]. split; [exact WI|]. split; [exact WL | exact WA]. }
  split.
  { destruct WS as [WS|WS]; [left; exact WS| right]. split; [exact HW| rewrite WLn; exact WS]. }
  split; [intros _; lia| exact A34].
Qed.
