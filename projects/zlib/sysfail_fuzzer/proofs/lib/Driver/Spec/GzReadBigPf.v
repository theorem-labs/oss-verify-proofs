(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateArms InflateHead
  InflateHmBridge GzHeader ZApiMisc InflateIeqApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS StrError GzPathS GzqS GzReadM
  GzReadFuel GzReadCarS GzReadRun GzReadRunPf GzRunFacts DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzRunBig GzRunBigPf.    
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
 
 
 
Definition big_step {A : Type} (g : gzst) (gof : A -> gzst) (ex : A -> Prop) (m : GH -> SMG A) (P : A -> Prop) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    exists es, ZHooksS.gs_log gh' = es ++ ZHooksS.gs_log gh /\ P a
      /\ ((gz_nbig es + kb (gof a) <= kb g)%nat \/ ((gz_nbig es <= kb g)%nat /\ ex a)).

Lemma big_step_of_bigL0 : forall {A} g (gof : A -> gzst) ex (m : GH -> SMG A) P,
  gz_bigL 0 m (fun a => P a /\ (kb (gof a) <= kb g)%nat) -> big_step g gof ex m P.
Proof.
  intros A g gof ex m P H garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & N & Pa & K).
  exists es. split; [exact L|]. split; [exact Pa|]. left. lia.
Qed.

Lemma big_step_bind : forall {A B} g (gof1 : A -> gzst) ex1 (gof : B -> gzst) ex (m : GH -> SMG A)
    (k : A -> GH -> SMG B) (P1 : A -> Prop) (P : B -> Prop),
  big_step g gof1 ex1 m P1 ->
  (forall a, P1 a -> big_step (gof1 a) gof ex (k a) P) ->
  (forall a, P1 a -> ex1 a -> gz_bigL 0 (k a) (fun b => P b /\ ex b)) ->
  big_step g gof ex (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) P.
Proof.
  intros A B g gof1 ex1 gof ex m k P1 P H1 H2 H3 garb gh b gh2 E. unfold ZIface.sbind in E.
  destruct (mbind_ret_inv _ _ _ E) as ([a gh1] & E1 & E2). cbn [fst snd] in E2.
  destruct (H1 garb gh a gh1 E1) as (es1 & L1 & P1a & C1).
  destruct C1 as [C1 | (C1 & X1)].
  - destruct (H2 a P1a garb gh1 b gh2 E2) as (es2 & L2 & Pb & C2).
    exists (es2 ++ es1). split; [rewrite L2, L1, app_assoc; reflexivity|]. split; [exact Pb|].
    rewrite gz_nbig_app. destruct C2 as [C2 | (C2 & X2)]; [left; lia | right; split; [lia | exact X2]].
  - destruct (H3 a P1a X1 garb gh1 b gh2 E2) as (es2 & L2 & N2 & Pb & Xb).
    exists (es2 ++ es1). split; [rewrite L2, L1, app_assoc; reflexivity|]. split; [exact Pb|].
    rewrite gz_nbig_app. right. split; [lia | exact Xb].
Qed.

Lemma big_step_weaken : forall {A} g (gof : A -> gzst) ex ex' (m : GH -> SMG A) (P P' : A -> Prop),
  (forall a, P a -> P' a) -> (forall a, P a -> ex a -> ex' a) -> big_step g gof ex m P -> big_step g gof ex' m P'.
Proof.
  intros A g gof ex ex' m P P' HP HX H garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & Pa & C).
  exists es. split; [exact L|]. split; [exact (HP a Pa)|].
  destruct C as [C | (C & X)]; [left; exact C | right; split; [exact C | exact (HX a Pa X)]].
Qed.

Lemma big_step_ret : forall {A} g (gof : A -> gzst) ex (a : A) (P : A -> Prop),
  P a -> (kb (gof a) <= kb g)%nat -> big_step g gof ex (fun _ => ZIface.sret a) P.
Proof. intros A g gof ex a P Pa K. apply big_step_of_bigL0. apply bigL_ret. exact (conj Pa K). Qed.

Lemma big_step_if : forall {A} g (gof : A -> gzst) ex (c : bool) (m1 m2 : GH -> SMG A) (P : A -> Prop),
  (c = true -> big_step g gof ex m1 P) -> (c = false -> big_step g gof ex m2 P) ->
  big_step g gof ex (fun hk => if c then m1 hk else m2 hk) P.
Proof. intros A g gof ex c m1 m2 P H1 H2. destruct c; [exact (H1 eq_refl) | exact (H2 eq_refl)]. Qed.

 
Lemma big_run_of_step : forall {A} g (gof : A -> gzst) ex (m : GH -> SMG A) P, big_step g gof ex m P -> gz_big_run g m.
Proof.
  intros A g gof ex m P H garb gh a gh' L0 E. destruct (H garb gh a gh' E) as (es & L & _ & C).
  unfold gz_bigok. rewrite L, L0, app_nil_r. unfold kb in C. destruct C as [C | (C & _)]; lia.
Qed.

 
 
 
Lemma bigL_read : forall fd n k (P : Z * list Z -> Prop), (forall r, P r) ->
  gz_bigL k (fun hk => ZHooksS.gh_read hk fd n) P.
Proof.
  intros fd n k P HP garb gh a gh' E. cbv beta in E. rewrite GzRunFacts.hooksS_read_eq in E.
  unfold ZHooksS.sys_read_step in E.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'] in E.
  inversion E; subst; clear E. cbn [ZHooksS.gs_log ZHooksS.gs_with].
  exists []. split; [reflexivity|]. split; [cbn; lia | apply HP].
Qed.

 
Lemma read_msgs_len :
  Z.of_nat (length GzReadM.msg_unexpected_eof) <= MSG_LEN_MAX
  /\ Z.of_nat (length GzReadM.msg_state_corrupt) <= MSG_LEN_MAX
  /\ Z.of_nat (length GzReadM.msg_too_long) <= MSG_LEN_MAX
  /\ Z.of_nat (length GzqS.gz_oom_bytes) <= MSG_LEN_MAX
  /\ Z.of_nat (length GzReadM.msg_inflate_corrupt) <= MSG_LEN_MAX
  /\ Z.of_nat (length GzReadM.msg_data_error) <= MSG_LEN_MAX.
Proof. vm_compute. repeat split; discriminate. Qed.

Lemma zmsg_len : forall id, Z.of_nat (length (ZApiMisc.zmsg id)) <= MSG_LEN_MAX.
Proof. intros id. pose proof (GzReadRunPf.zmsg_short id) as H. unfold MSG_LEN_MAX. lia. Qed.

 
Lemma tramp_alloc_some : forall req garb (gh : ZHooksS.zgS),
  exists r gh', ZHooksS.tramp_alloc req garb gh = Prog.MRet (r, gh').
Proof.
  intros req garb gh. unfold ZHooksS.tramp_alloc. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; eexists; eexists; reflexivity.
Qed.

 
Ltac top_if := match goal with |- gz_bigL _ (fun _ => if ?c then _ else _) _ => destruct c end.

 
Lemma bigL_reset2 : forall s z wb (P : InflateState.inflate_state * ZIface.zstrm * Z -> Prop), (forall r, P r) ->
  gz_bigL 0 (fun hk => Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z hk) s z wb) P.
Proof.
  intros s z wb P HP. unfold Inflate.inflateReset2.
  destruct (Inflate.inflateStateCheck s); [apply bigL_ret; apply HP|].
  destruct (wb <? 0); cbv beta iota zeta.
  all: try (top_if; [apply bigL_ret; apply HP|]).
  all: try (top_if; [apply bigL_ret; apply HP|]).
  all: apply (bigL_bind0 _ _ (fun _ => True)); [| intros ? _; apply bigL_ret; apply HP].
  all: destruct (InflateState.is_window_blk s) as [b|]; [| apply bigL_ret; exact I].
  all: top_if; [| apply bigL_ret; exact I].
  all: apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zfree; exact I | intros _ _; apply bigL_ret; exact I].
Qed.

 
Lemma bigL_init2 : forall zc wb (P : option InflateState.inflate_state * ZIface.ZRet -> Prop), (forall r, P r) ->
  gz_bigL 0 (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) zc wb) P.
Proof.
  intros zc wb P HP. unfold Inflate.inflateInit2_m. cbv zeta.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zalloc; [vm_compute; lia | intros; exact I] |].
  intros r _. destruct r as [[b gb]|]; [| apply bigL_ret; apply HP].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_reset2; intros; exact I |].
  intros [[s2 z2] r2] _. cbv beta iota. destruct (negb (r2 =? ZIface.Z_OK)).
  - apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zfree; exact I | intros _ _; apply bigL_ret; apply HP].
  - apply bigL_ret. apply HP.
Qed.

 
Definition wbok (st : InflateState.inflate_state) : Prop :=
  8 <= InflateState.is_wbits st <= 15 /\ GzReadCarS.wq st.

 
Lemma init2_wbok : forall St (hooks : ZIface.zhooks St) z g st zr g',
  Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
  wbok st.
Proof.
  intros St hooks z g st zr g' H.
  destruct (GzReadRunPf.init2_inv St hooks _ 31 g st zr g' H) as (b & gb & g1 & z2 & g2 & E2).
  set (s0 := InflateState.iset_mode (InflateState.iset_window (InflateState.iset_window_blk
         (InflateState.is_of_oracle (InflateState.iv_lay InflateState.ivar_16) (fun _ : Z => 0) b) None)
         (ZIface.arr_make 0 0)) InflateState.HEAD) in E2.
  assert (C0 : Inflate.inflateStateCheck s0 = false) by (unfold s0; reflexivity).
  assert (W0 : InflateState.is_window_blk s0 = None) by (unfold s0; reflexivity).
  clearbody s0.
  pose proof (GzReadRunPf.reset2_31 St hooks s0 _ g1 _ g2 C0 W0 E2) as Ex.
  pose proof (f_equal (fun t => GzReadRunPf.wbr (fst (fst t))) Ex) as W. cbv beta in W.
  rewrite GzReadRunPf.wbr_inflateReset in W. cbn [fst] in W.
  assert (W15 : GzReadRunPf.wbr (InflateState.iset_reqbits (InflateState.iset_wbits
            (InflateState.iset_reqwrap (InflateState.iset_wrap s0 6) 6) 15) 15) = (15, 15)) by reflexivity.
  rewrite W15 in W. unfold GzReadRunPf.wbr in W. injection W as E1 E2'.
  unfold wbok, GzReadCarS.wq. rewrite E1, E2'. split; [lia | split; [reflexivity | discriminate]].
Qed.

Lemma bigL_init2_wb : forall z,
  gz_bigL 0 (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 z) 31)
    (fun r => forall st, fst r = Some st -> wbok st).
Proof.
  intros z garb gh a gh' E.
  destruct (bigL_init2 (ZIface.mkZCall [] 0 z) 31 (fun _ => True) (fun _ => I) garb gh a gh' E) as (es & L & N & _).
  exists es. split; [exact L|]. split; [exact N|]. intros st Hs. destruct a as [ost zr]. cbn [fst] in Hs. subst ost.
  cbv beta in E. exact (init2_wbok _ _ _ _ _ _ _ E).
Qed.

 
Lemma resetH_wbr : forall St (hooks : ZIface.zhooks St) st z g st' z' rc g', GzReadCarS.wq st ->
  InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') -> GzReadRunPf.wbr st' = GzReadRunPf.wbr st.
Proof.
  intros St hooks st z g st' z' rc g' (E & NZ) H. unfold InflateSync.inflateResetH_m in H.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  - unfold InflateSync.inflateResetH in H. rewrite C in H. unfold ZIface.sret in H.
    injection H as Es _ _ _. subst st'. reflexivity.
  - rewrite (InflateSync.inflateResetH_noop InflateState.ivar_ref hooks st z C E) in H.
    unfold ZIface.sret in H. injection H as ER _.
    pose proof (GzReadRunPf.wbr_inflateReset InflateState.ivar_ref (InflateState.iset_wrap st (InflateState.is_reqwrap st)) z) as W.
    rewrite ER in W. cbn [fst] in W. rewrite W. apply GzReadRunPf.wbr_wrap.
Qed.

Lemma bigL_resetH_wb : forall st z, wbok st ->
  gz_bigL 0 (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z) (fun r => wbok (fst (fst r))).
Proof.
  intros st z (WB & WQ) garb gh a gh' E. cbv beta in E.
  destruct a as [[st' z'] rc].
  pose proof (resetH_wbr _ _ st z gh st' z' rc gh' WQ E) as W.
  pose proof (GzReadRunPf.gz_resetH_wq _ _ st z gh st' z' rc gh' WQ E) as WQ'.
  assert (Wb : InflateState.is_wbits st' = InflateState.is_wbits st)
    by (unfold GzReadRunPf.wbr in W; injection W as W1 _; exact W1).
  assert (G : wbok st') by (split; [rewrite Wb; exact WB | exact WQ']).
  destruct WQ as (Eq & _). unfold InflateSync.inflateResetH_m in E.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  - unfold InflateSync.inflateResetH in E. rewrite C in E. unfold ZIface.sret in E. inversion E; subst.
    exists []. split; [reflexivity|]. split; [cbn; lia|]. exact G.
  - rewrite (InflateSync.inflateResetH_noop InflateState.ivar_ref _ st z C Eq) in E.
    unfold ZIface.sret in E. inversion E as [[H0]]; subst.
    exists []. split; [reflexivity|]. split; [cbn; lia|]. rewrite H0. exact G.
Qed.

 
Lemma window_req_small : forall w, 8 <= w <= 15 -> bigc (ZHooksD.req_zc (ZIface.shl32 1 w) 1) = 0%nat.
Proof.
  intros w W. unfold bigc, ZHooksD.req_zc.
  rewrite (InflateIeqApi.shl32_wbits23 w) by lia.
  unfold ZIface.mul32. rewrite Z.mul_1_r.
  assert (2 ^ 8 <= 2 ^ w <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 = 256) by reflexivity. assert (P15 : 2 ^ 15 = 32768) by reflexivity.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  rewrite ZIface.wrap32_id by lia.
  destruct (Malloc.MMAP_THRESHOLD <=? 2 ^ w) eqn:T; [| reflexivity].
  apply Z.leb_le in T. unfold Malloc.MMAP_THRESHOLD in T. lia.
Qed.

 
Lemma leave_big0 : forall garb fl wh gh x gh1,
  8 <= InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)) <= 15 ->
  InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh = Prog.MRet (x, gh1) ->
  exists es, ZHooksS.gs_log gh1 = es ++ ZHooksS.gs_log gh /\ (gz_nbig es <= 0)%nat.
Proof.
  intros garb fl wh gh x gh1 WB EL.
  destruct (InflateHmBridge.lv_need fl wh) eqn:N;
    [destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh))) as [bw|] eqn:EW|].
  - assert (NA : InflateHmBridge.lv_need fl wh = false
                 \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None)
      by (right; rewrite EW; discriminate).
    destruct (GzReadRunPf.leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [y Ey].
    rewrite Ey in EL. inversion EL; subst. exists []. split; [reflexivity | cbn; lia].
  - destruct (tramp_alloc_some (ZHooksD.req_zc (ZIface.shl32 1 (InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)))) 1)
                garb gh) as (r & gh2 & EZ).
    assert (EZ' : ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb))
                    (ZIface.shl32 1 (InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)))) 1 gh = Prog.MRet (r, gh2))
      by (rewrite GzRunFacts.hooksS_zalloc_eq; exact EZ).
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiInflHmWU.inf_leave_h_alloc
               (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh r gh2 N EW EZ') in EL.
    inversion EL; subst.
    destruct (tramp_alloc_big _ _ _ _ _ EZ) as (es & L & Nb).
    exists es. split; [exact L|]. rewrite (window_req_small _ WB) in Nb. exact Nb.
  - assert (NA : InflateHmBridge.lv_need fl wh = false
                 \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None) by (left; exact N).
    destruct (GzReadRunPf.leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [y Ey].
    rewrite Ey in EL. inversion EL; subst. exists []. split; [reflexivity | cbn; lia].
Qed.

 
#[local] Strategy opaque [InflateHead.inf_loop_h InflateArms.inf_loop InflateHead.inf_leave_h].



Lemma big_inflate_hm : forall st zc fl hd (P : InflateState.inflate_state * ZIface.ZRet * GzHeader.gz_header -> Prop),
  8 <= InflateState.is_wbits st <= 15 -> (forall r, P r) ->
  gz_bigL 0 (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st zc fl hd) P.
Proof.
  intros st zc fl hd P WB HP garb gh a gh' E. cbv beta in E.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  { unfold InflateHead.inflate_hm in E. rewrite C in E. unfold ZIface.sret in E. inversion E; subst.
    exists []. split; [reflexivity|]. split; [cbn; lia | apply HP]. }
  rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 _ st zc fl hd C) in E.
  assert (NZ0 : (InflateState.is_wbits (InflateState.w_s (InflateHmBridge.went st zc)) =? 0) = false).
  { pose proof (GzReadRunPf.wbr_went st zc) as W. unfold GzReadRunPf.wbr in W. injection W as W1 _.
    rewrite W1. apply Z.eqb_neq. lia. }
  pose proof (InflateHmBridge.hsim_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)
                (InflateHmBridge.went st zc) hd (InflateHmBridge.srel_refl _)) as LR.
  pose proof (GzReadRunPf.wbr_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc) NZ0) as WL.
  rewrite GzReadRunPf.wbr_went in WL.
  revert E LR WL.
  destruct (InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd)) as [stop1 [wh hd1]].
  destruct (InflateArms.inf_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as [stop2 wp].
  intros E [_ S] WL. cbn [fst snd] in S, WL. cbv beta iota in E.
  destruct stop1 as [|rc].
  -  
    assert (Wb : InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)) = InflateState.is_wbits st).
    { pose proof (GzReadRunPf.wbr_lv_pre wh) as Pw. rewrite (GzReadRunPf.wbr_srel _ _ S), WL in Pw.
      unfold GzReadRunPf.wbr in Pw. injection Pw as P1 _. exact P1. }
    unfold ZIface.sbind in E.
    destruct (mbind_ret_inv _ _ _ E) as ([x gh1] & EL & E2). cbn [fst snd] in E2.
    unfold ZIface.sret in E2. inversion E2; subst; clear E2.
    destruct (leave_big0 garb fl wh gh _ _ ltac:(rewrite Wb; exact WB) EL) as (es & L & Nb).
    exists es. split; [exact L|]. split; [exact Nb | apply HP].
  -  
    unfold ZIface.sret in E. inversion E; subst.
    exists []. split; [reflexivity|]. split; [cbn; lia | apply HP].
Qed.

 
Lemma bigL_inflate_hm_wb : forall st inp left z, wbok st ->
  gz_bigL 0 (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st (ZIface.mkZCall inp left z)
                         ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
    (fun r => wbok (fst (fst r))).
Proof.
  intros st inp left z (WB & WQ) garb gh a gh' E.
  destruct (big_inflate_hm st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (fun _ => True)
              WB (fun _ => I) garb gh a gh' E) as (es & L & N & _).
  exists es. split; [exact L|]. split; [exact N|]. cbv beta in E.
  destruct a as [[st' zr] hd']. cbn [fst].
  assert (NZ : InflateState.is_wbits st <> 0) by lia.
  destruct (GzReadRunPf.gz_inflate_hm_wbits _ _ st _ _ _ gh st' zr hd' gh' NZ E) as [W _].
  split; [rewrite W; exact WB | exact (GzReadRunPf.gz_inflate_hm_wq _ _ st inp left z gh st' zr hd' gh' WQ E)].
Qed.

 
 
 
 
Definition RBI (g : gzst) : Prop :=
  pbound g /\ 8 <= gz_want g /\ (forall z st, gz_strm g = GzInf z st -> wbok st).

 
Definition rk (g g' : gzst) : Prop := gsame g g' /\ gz_strm g' = gz_strm g /\ gz_have g' = gz_have g.

Ltac rkr := unfold rk, gsame; repeat split; reflexivity.

Lemma rk_refl : forall g, rk g g. Proof. intros g. rkr. Qed.
Lemma rk_trans : forall g1 g2 g3, rk g1 g2 -> rk g2 g3 -> rk g1 g3.
Proof.
  unfold rk. intros g1 g2 g3 (S1 & T1 & H1) (S2 & T2 & H2).
  split; [exact (gsame_trans _ _ _ S1 S2)|]. rewrite T2, H2. split; assumption.
Qed.
Lemma error_m_rk : forall g g1 e m al, rk g g1 -> rk g (gz_error_m g1 e m al).
Proof.
  intros g g1 e m al R. apply (rk_trans g g1); [exact R|].
  unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct al]|]; rkr.
Qed.

Lemma pbound_eq : forall g g', gz_path g' = gz_path g -> pbound g -> pbound g'.
Proof. unfold pbound. intros g g' E P. rewrite E. exact P. Qed.

Lemma RBI_rk : forall g g', rk g g' -> RBI g -> RBI g'.
Proof.
  intros g g' ((Pp & _ & Pw) & T & _) (PB & W & S). split; [exact (pbound_eq g g' Pp PB)|].
  split; [rewrite Pw; exact W|]. intros z st E. rewrite T in E. exact (S z st E).
Qed.

Lemma RBI_strm : forall g g' z st, gz_path g' = gz_path g -> gz_want g' = gz_want g -> gz_strm g' = GzInf z st ->
  wbok st -> RBI g -> RBI g'.
Proof.
  intros g g' z st Pp Pw T WB (PB & W & _). split; [exact (pbound_eq g g' Pp PB)|].
  split; [rewrite Pw; exact W|]. intros z' st' E. rewrite T in E. injection E as _ <-. exact WB.
Qed.

Lemma kb_rk : forall g g', rk g g' -> kb g' = kb g.
Proof. intros g g' ((_ & Ps & _) & _). unfold kb. rewrite Ps. reflexivity. Qed.

Lemma kb_gsame : forall g g', gsame g g' -> kb g' = kb g.
Proof. intros g g' (_ & Ps & _). unfold kb. rewrite Ps. reflexivity. Qed.
Lemma kb_le_gsame : forall g g', gsame g g' -> (kb g' <= kb g)%nat.
Proof. intros g g' S. rewrite (kb_gsame g g' S). lia. Qed.

Lemma RBI_eq : forall g g', gz_path g' = gz_path g -> gz_want g' = gz_want g -> gz_strm g' = gz_strm g -> RBI g -> RBI g'.
Proof.
  intros g g' Pp Pw T (PB & W & S). split; [exact (pbound_eq g g' Pp PB)|].
  split; [rewrite Pw; exact W|]. intros z st E. rewrite T in E. exact (S z st E).
Qed.

 
Definition pw (g g' : gzst) : Prop := gz_path g' = gz_path g /\ gz_want g' = gz_want g.
Lemma pw_gsame : forall g g1 g2, pw g g1 -> gsame g1 g2 -> pw g g2.
Proof. intros g g1 g2 (P1 & W1) (P2 & _ & W2). split; [rewrite P2; exact P1 | rewrite W2; exact W1]. Qed.

 
Lemma fin_ok : forall g g1 g3 X, pw g g1 -> gsame g1 g3 -> RBI g3 -> gsame g3 X -> gz_strm X = gz_strm g3 ->
  (RBI X /\ pw g X) /\ (kb X <= kb g1)%nat.
Proof.
  intros g g1 g3 X P1 S3 R3 SX TX.
  assert (S : gsame g1 X) by exact (gsame_trans _ _ _ S3 SX).
  split; [split; [| exact (pw_gsame _ _ _ P1 S)] | rewrite (kb_gsame _ _ S); lia].
  destruct SX as (Pp & _ & Pw). exact (RBI_eq g3 X Pp Pw TX R3).
Qed.

 
 
 
Lemma big_gzerr : forall g g1 err msg, rk g g1 -> pbound g ->
  (forall s, msg = Some s -> Z.of_nat (length s) <= MSG_LEN_MAX) ->
  gz_bigL 0 (fun hk => GzErrorS.gz_error_h hk g1 err msg) (fun g2 => rk g g2).
Proof.
  intros g g1 err msg R PB MB. apply bigL_gzerr.
  - destruct R as ((Pp & _) & _). unfold pbound in PB. rewrite Pp. exact PB.
  - exact MB.
  - intros alloc. apply error_m_rk. exact R.
Qed.

Lemma big_load_loop : forall fuel fd len acc,
  gz_bigL 0 (fun hk => GzReadM.gz_load_loop hk fuel fd len acc) (fun _ => True).
Proof.
  induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop].
  - apply bigL_ret. exact I.
  - cbv zeta. apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_read; intros; exact I|].
    intros [ret bytes] _. cbv beta iota.
    top_if; [apply bigL_ret; exact I|].
    top_if; [apply IH | apply bigL_ret; exact I].
Qed.

Lemma big_load : forall g len, pbound g ->
  gz_bigL 0 (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) (fun r => rk g (snd r)).
Proof.
  intros g len PB. unfold GzReadM.gz_load_m. cbv zeta.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_set_errno; exact I|]. intros _ _.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply big_load_loop|]. intros [ret bytes] _. cbv beta iota.
  top_if.
  - apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_errno; intros; exact I|]. intros e _.
    top_if.
    + top_if; [apply bigL_ret; cbn [snd]; rkr|].
      apply (bigL_bind0 _ _ (fun g2 => rk g g2)); [| intros g2 R; apply bigL_ret; exact R].
      apply big_gzerr; [rkr | exact PB | intros s Es; injection Es as <-; apply strerror_len].
    + apply (bigL_bind0 _ _ (fun g2 => rk g g2)); [| intros g2 R; apply bigL_ret; exact R].
      apply big_gzerr; [rkr | exact PB | intros s Es; injection Es as <-; apply strerror_len].
  - top_if; apply bigL_ret; cbn [snd]; rkr.
Qed.

Lemma big_avail : forall g, pbound g ->
  gz_bigL 0 (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (fun r => rk g (snd r)).
Proof.
  intros g PB. unfold GzReadM.gz_avail_m.
  top_if; [apply bigL_ret; cbn [snd]; rkr|].
  top_if; [apply bigL_ret; cbn [snd]; rkr|].
  destruct (gz_in g) as [[bi ii]|]; [| apply bigL_ret; cbn [snd]; rkr].
  cbv zeta.
  apply (bigL_bind0 _ _ (fun r => rk g (snd r))).
  - eapply (bigL_weaken 0 0); [lia | | apply big_load; exact PB].
    intros r R. eapply rk_trans; [| exact R]; rkr.
  - intros [[rc bytes] g1] R. cbn [snd] in R. cbv beta iota zeta.
    top_if; apply bigL_ret; cbn [snd]; (apply (rk_trans g g1); [exact R | rkr]).
Qed.

 
 
 
Lemma bigc_le1 : forall r, (bigc r <= 1)%nat.
Proof. intros r. unfold bigc. destruct (_ <=? r); lia. Qed.

Lemma bigL_free_opt : forall b k, gz_bigL k (fun hk => GzReadM.gz_free_opt hk b) (fun _ => True).
Proof. intros b k. unfold GzReadM.gz_free_opt. destruct b; [apply bigL_free | apply bigL_ret]; exact I. Qed.

 
Lemma big_look_alloc0 : forall g, RBI g -> gz_size g = 0 ->
  gz_bigL 2 (fun hk => GzReadM.gz_look_alloc gzerr hk g)
    (fun r => RBI (snd r) /\ pw g (snd r)
              /\ ((fst r = true /\ gz_size (snd r) <> 0) \/ (fst r = false /\ gz_have (snd r) = gz_have g))).
Proof.
  intros g RB S0.
  assert (W8 : 8 <= gz_want g) by (destruct RB as (_ & W & _); exact W).
  assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
  unfold GzReadM.gz_look_alloc.
  replace (negb (gz_size g =? 0)) with false by (rewrite S0; reflexivity).
  cbv zeta.
  eapply bigL_weaken with (k := (1 + (1 + 0))%nat); [lia | intros a Ha; exact Ha |].
  apply (bigL_bind 1 (1 + 0) _ _ (fun _ => True)); [apply bigL_malloc; [apply bigc_le1 | intros; exact I] |].
  intros ri _.
  apply (bigL_bind 1 0 _ _ (fun _ => True)); [apply bigL_malloc; [apply bigc_le1 | intros; exact I] |].
  intros ro _.
  destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv beta iota zeta.
  -  
    apply (bigL_bind0 _ _ (fun r => forall st, fst r = Some st -> wbok st)); [apply bigL_init2_wb|].
    intros [ost zr] WI. cbv beta iota. destruct ost as [st|].
    + apply bigL_ret. cbn [fst snd].
      split; [eapply (RBI_strm g); [reflexivity | reflexivity | reflexivity | exact (WI st eq_refl) | exact RB] |].
      split; [split; reflexivity|]. left. split; [reflexivity | simpl; lia].
    + apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I|]. intros _ _.
      apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I|]. intros _ _.
      apply (bigL_bind0 _ _ (fun g2 => rk g g2)).
      * apply big_gzerr; [unfold rk, gsame; repeat split; try reflexivity; simpl; lia | exact PB
                         | intros s Es; injection Es as <-; apply read_msgs_len].
      * intros g2 R. apply bigL_ret. cbn [fst snd]. split; [exact (RBI_rk g g2 R RB)|].
        destruct R as ((Pp & _ & Pw) & _ & Ph). split; [exact (conj Pp Pw)|]. right. split; [reflexivity | exact Ph].
  -  
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun g2 => rk g g2)).
    + apply big_gzerr; [rkr | exact PB | intros s Es; injection Es as <-; apply read_msgs_len].
    + intros g2 R. apply bigL_ret. cbn [fst snd]. split; [exact (RBI_rk g g2 R RB)|].
      destruct R as ((Pp & _ & Pw) & _ & Ph). split; [exact (conj Pp Pw)|]. right. split; [reflexivity | exact Ph].
  -  
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun g2 => rk g g2)).
    + apply big_gzerr; [rkr | exact PB | intros s Es; injection Es as <-; apply read_msgs_len].
    + intros g2 R. apply bigL_ret. cbn [fst snd]. split; [exact (RBI_rk g g2 R RB)|].
      destruct R as ((Pp & _ & Pw) & _ & Ph). split; [exact (conj Pp Pw)|]. right. split; [reflexivity | exact Ph].
  -  
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free_opt|]. intros _ _.
    apply (bigL_bind0 _ _ (fun g2 => rk g g2)).
    + apply big_gzerr; [rkr | exact PB | intros s Es; injection Es as <-; apply read_msgs_len].
    + intros g2 R. apply bigL_ret. cbn [fst snd]. split; [exact (RBI_rk g g2 R RB)|].
      destruct R as ((Pp & _ & Pw) & _ & Ph). split; [exact (conj Pp Pw)|]. right. split; [reflexivity | exact Ph].
Qed.

Lemma big_look_alloc1 : forall g, gz_size g <> 0 ->
  gz_bigL 0 (fun hk => GzReadM.gz_look_alloc gzerr hk g) (fun r => fst r = true /\ snd r = g).
Proof.
  intros g S. unfold GzReadM.gz_look_alloc.
  replace (negb (gz_size g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact S).
  apply bigL_ret. split; reflexivity.
Qed.

 
Lemma big_look_alloc : forall g, RBI g ->
  big_step g snd (fun r => fst r = false /\ gz_have (snd r) = gz_have g)
    (fun hk => GzReadM.gz_look_alloc gzerr hk g) (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros g RB garb gh a gh' E. destruct (Z.eq_dec (gz_size g) 0) as [S0|S1].
  - destruct (big_look_alloc0 g RB S0 garb gh a gh' E) as (es & L & N & R & P & C).
    exists es. split; [exact L|]. split; [exact (conj R P)|].
    assert (K : kb g = 2%nat) by (unfold kb; rewrite S0; reflexivity). rewrite K.
    destruct C as [(T & Sz) | (F & H)].
    + left. assert (K' : kb (snd a) = 0%nat) by (unfold kb; destruct (Z.eqb_spec (gz_size (snd a)) 0); [contradiction | reflexivity]).
      rewrite K'. lia.
    + right. split; [lia | exact (conj F H)].
  - destruct (big_look_alloc1 g S1 garb gh a gh' E) as (es & L & N & T & Eg).
    exists es. split; [exact L|]. rewrite Eg. split; [exact (conj RB (conj eq_refl eq_refl))|]. left. lia.
Qed.

 
 
 
Lemma big_inf_reset : forall g, RBI g ->
  gz_bigL 0 (fun hk => GzReadM.gz_inf_reset hk g) (fun g' => RBI g' /\ gsame g g').
Proof.
  intros g RB. unfold GzReadM.gz_inf_reset.
  destruct (gz_strm g) as [| z ds | z st] eqn:T; [apply bigL_ret; split; [exact RB | gsr] | apply bigL_ret; split; [exact RB | gsr] |].
  apply (bigL_bind0 _ _ (fun r => wbok (fst (fst r)))).
  - apply bigL_resetH_wb. destruct RB as (_ & _ & S). exact (S z st T).
  - intros [[st' z'] rc] WB. cbv beta iota. apply bigL_ret.
    split; [eapply (RBI_strm g); [reflexivity | reflexivity | reflexivity | exact WB | exact RB] | gsr].
Qed.

 
Lemma big_look_commit : forall g g1 g2 (F : gzst -> gzst), pw g g1 -> gsame g1 g2 -> RBI g2 ->
  (forall x, gsame x (F x) /\ gz_strm (F x) = gz_strm x) ->
  gz_bigL 0 (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (0, F g3)))
    (fun a => (RBI (snd a) /\ pw g (snd a)) /\ (kb (snd a) <= kb g1)%nat).
Proof.
  intros g g1 g2 F P1 S2 R2 HF.
  apply (bigL_bind0 _ _ (fun g3 => RBI g3 /\ gsame g2 g3)); [apply big_inf_reset; exact R2|].
  intros g3 (R3 & S3). apply bigL_ret. cbn [snd]. destruct (HF g3) as [SF TF].
  exact (fin_ok g g1 g3 (F g3) P1 (gsame_trans _ _ _ S2 S3) R3 SF TF).
Qed.

 
Lemma big_look : forall g, RBI g ->
  big_step g snd (fun r => fst r = -1 /\ gz_have (snd r) = gz_have g)
    (fun hk => GzReadM.gz_look_m strerr gzerr hk g) (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros g RB. unfold GzReadM.gz_look_m.
  apply (big_step_bind g snd (fun r => fst r = false /\ gz_have (snd r) = gz_have g) snd _ _ _
           (fun r => RBI (snd r) /\ pw g (snd r))); [apply big_look_alloc; exact RB | |].
  - intros [ok g1] (RB1 & PW1). cbn [snd] in RB1, PW1. cbv beta iota.
    assert (PB1 : pbound g1) by (destruct RB1 as (PB1 & _); exact PB1).
    apply big_step_of_bigL0.
    top_if; [apply bigL_ret; cbn [snd]; split; [exact (conj RB1 PW1) | cbn [fst snd]; lia] |].
    top_if.
    + cbv zeta. top_if.
      * apply (bigL_bind0 _ _ (fun r => rk g1 (snd r))); [apply big_avail; exact PB1|].
        intros [rc g2] R2. cbn [snd] in R2. cbv beta iota.
        assert (RB2 : RBI g2) by exact (RBI_rk g1 g2 R2 RB1).
        assert (S2 : gsame g1 g2) by exact (proj1 R2).
        top_if; [apply bigL_ret; cbn [snd]; exact (fin_ok g g1 g2 g2 PW1 S2 RB2 (gsame_refl g2) eq_refl)|].
        top_if; [apply bigL_ret; cbn [snd]; exact (fin_ok g g1 g2 g2 PW1 S2 RB2 (gsame_refl g2) eq_refl)|].
        apply (big_look_commit g g1 g2); [exact PW1 | exact S2 | exact RB2 | intros x; split; [gsr | reflexivity]].
      * apply (big_look_commit g g1 g1); [exact PW1 | apply gsame_refl | exact RB1 | intros x; split; [gsr | reflexivity]].
    + apply (bigL_bind0 _ _ (fun r => rk g1 (snd r))); [apply big_avail; exact PB1|].
      intros [rc g2] R2. cbn [snd] in R2. cbv beta iota.
      assert (RB2 : RBI g2) by exact (RBI_rk g1 g2 R2 RB1).
      assert (S2 : gsame g1 g2) by exact (proj1 R2).
      top_if; [apply bigL_ret; cbn [snd]; exact (fin_ok g g1 g2 g2 PW1 S2 RB2 (gsame_refl g2) eq_refl)|].
      top_if; [apply bigL_ret; cbn [snd]; exact (fin_ok g g1 g2 g2 PW1 S2 RB2 (gsame_refl g2) eq_refl)|].
      top_if.
      * apply (big_look_commit g g1 g2); [exact PW1 | exact S2 | exact RB2 | intros x; split; [gsr | reflexivity]].
      * cbv zeta. apply bigL_ret. cbn [snd].
        destruct (gz_out g2) as [[bo oo]|];
          (apply (fin_ok g g1 g2); [exact PW1 | exact S2 | exact RB2 | gsr | reflexivity]).
  - intros [ok g1] (RB1 & PW1) (F & H). cbn [fst snd] in RB1, PW1, F, H. subst ok. cbn [negb].
    apply bigL_ret. cbn [fst snd]. split; [exact (conj RB1 PW1) | split; [reflexivity | exact H]].
Qed.

 
 
 
Lemma big_decomp_loop : forall fuel had ret acc g, RBI g ->
  gz_bigL 0 (fun hk => GzReadM.gz_decomp_loop strerr gzerr hk fuel had ret acc g)
    (fun r => RBI (snd r) /\ gsame g (snd r)).
Proof.
  induction fuel as [|f IH]; intros had ret acc g RB; cbn [GzReadM.gz_decomp_loop].
  - apply bigL_ret. split; [exact RB | gsr].
  - cbv zeta.
    assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
    apply (bigL_bind0 _ _ (fun r => rk g (snd r))).
    { top_if; [apply big_avail; exact PB | apply bigL_ret; cbn [snd]; rkr]. }
    intros [rc g1] R1. cbn [snd] in R1. cbv beta iota.
    assert (RB1 : RBI g1) by exact (RBI_rk g g1 R1 RB).
    top_if; [apply bigL_ret; cbn [snd]; split; [exact RB1 | exact (proj1 R1)]|].
    top_if.
    { apply (bigL_bind0 _ _ (fun g2 => rk g g2)).
      - top_if; [apply big_gzerr; [exact R1 | exact PB | intros s Es; injection Es as <-; apply read_msgs_len]
                | apply bigL_ret; exact R1].
      - intros g2 R2. apply bigL_ret. cbn [snd]. split; [exact (RBI_rk g g2 R2 RB) | exact (proj1 R2)]. }
    destruct (gz_strm g1) as [| z ds | z st] eqn:T;
      [apply bigL_ret; cbn [snd]; split; [exact RB1 | exact (proj1 R1)]
      | apply bigL_ret; cbn [snd]; split; [exact RB1 | exact (proj1 R1)] |].
    apply (bigL_bind0 _ _ (fun r => wbok (fst (fst r)))).
    { apply bigL_inflate_hm_wb. destruct RB1 as (_ & _ & S). exact (S z st T). }
    intros [[st' zr] hd'] WB. cbv beta iota zeta.
     
    set (g2 := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                 (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                    (gz_set_next_in (GpBuf (match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end
                                            + ZIface.zr_consumed zr)) g1))).
    assert (G2 : forall X, gsame g2 X -> gz_strm X = gz_strm g2 -> RBI X /\ gsame g X).
    { intros X SX TX. assert (RB2 : RBI g2).
      { eapply (RBI_strm g1); [reflexivity | reflexivity | reflexivity | exact WB | exact RB1]. }
      split; [destruct SX as (Pp & _ & Pw); exact (RBI_eq g2 X Pp Pw TX RB2)|].
      apply (gsame_trans g g1); [exact (proj1 R1)|]. apply (gsame_trans g1 g2); [gsr | exact SX]. }
    assert (G2e : forall X e m, gsame g2 X -> gz_strm X = gz_strm g2 ->
              (forall s, m = Some s -> Z.of_nat (length s) <= MSG_LEN_MAX) ->
              gz_bigL 0 (fun hk => GzErrorS.gz_error_h hk X e m) (fun g3 => RBI g3 /\ gsame g g3)).
    { intros X e m SX TX MB. destruct (G2 X SX TX) as [RX SgX].
      assert (PBX : pbound X) by (destruct RX as (PBX & _); exact PBX).
      eapply (bigL_weaken 0 0); [lia | | exact (big_gzerr X X e m (rk_refl X) PBX MB)].
      intros g3 R3. split; [exact (RBI_rk X g3 R3 RX)|]. exact (gsame_trans _ _ _ SgX (proj1 R3)). }
    destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))).
    all: top_if;
      [apply (bigL_bind0 _ _ (fun g3 => RBI g3 /\ gsame g g3));
         [apply G2e; [gsr | reflexivity | intros s Es; injection Es as <-; apply read_msgs_len]
         | intros g3 R3; apply bigL_ret; exact R3] |].
    all: top_if;
      [apply (bigL_bind0 _ _ (fun g3 => RBI g3 /\ gsame g g3));
         [apply G2e; [gsr | reflexivity | intros s Es; injection Es as <-; apply read_msgs_len]
         | intros g3 R3; apply bigL_ret; exact R3] |].
    all: top_if;
      [top_if;
         [apply bigL_ret; cbn [snd]; apply G2; [gsr | reflexivity]
         | apply (bigL_bind0 _ _ (fun g3 => RBI g3 /\ gsame g g3));
             [apply G2e; [gsr | reflexivity | intros s Es; injection Es as <-;
                           destruct (_ =? ZIface.MSG_NULL); [apply read_msgs_len | apply zmsg_len]]
             | intros g3 R3; apply bigL_ret; exact R3]] |].
    all: top_if; [apply bigL_ret; cbn [snd]; apply G2; [gsr | reflexivity] |].
    all: eapply (bigL_weaken 0 0); [lia | | apply IH; apply G2; [gsr | reflexivity]].
    all: intros r (Rr & Sr); split; [exact Rr|].
    all: eapply gsame_trans; [| exact Sr].
    all: refine (proj2 (G2 _ _ _)); [gsr | reflexivity].
Qed.

Lemma big_decomp : forall fuel g tgt n, RBI g ->
  gz_bigL 0 (fun hk => GzReadM.gz_decomp_m strerr gzerr hk fuel g tgt n) (fun r => RBI (snd r) /\ gsame g (snd r)).
Proof.
  intros fuel g tgt n RB. unfold GzReadM.gz_decomp_m.
  apply (bigL_bind0 _ _ (fun r => RBI (snd r) /\ gsame g (snd r))); [apply big_decomp_loop; exact RB|].
  intros [[ret bytes] g1] (R1 & S1). cbn [snd] in R1, S1. cbv beta iota zeta.
  assert (FIN : forall X, gsame g1 X -> gz_strm X = gz_strm g1 -> RBI X /\ gsame g X).
  { intros X SX TX. destruct SX as (Pp & Ps & Pw) eqn:ESX.
    split; [exact (RBI_eq g1 X Pp Pw TX R1)|]. exact (gsame_trans _ _ _ S1 (conj Pp (conj Ps Pw))). }
  destruct tgt; [destruct (gz_out g1) as [[bo oo]|]|];
    top_if; apply bigL_ret; cbn [snd]; apply FIN; (gsr || reflexivity).
Qed.

 
 
 
Lemma pw_refl : forall g, pw g g. Proof. intros g. split; reflexivity. Qed.
Lemma pw_trans : forall g1 g2 g3, pw g1 g2 -> pw g2 g3 -> pw g1 g3.
Proof. intros g1 g2 g3 (P1 & W1) (P2 & W2). split; [rewrite P2; exact P1 | rewrite W2; exact W1]. Qed.
Lemma pw_of_gsame : forall g g', gsame g g' -> pw g g'.
Proof. intros g g' (P & _ & W). exact (conj P W). Qed.
Lemma pw_of_rk : forall g g', rk g g' -> pw g g'.
Proof. intros g g' (S & _). exact (pw_of_gsame _ _ S). Qed.

 
Lemma fin2 : forall g X, RBI g -> gsame g X -> gz_strm X = gz_strm g -> (RBI X /\ pw g X) /\ (kb X <= kb g)%nat.
Proof.
  intros g X RB S T. split; [split; [destruct S as (Pp & _ & Pw); exact (RBI_eq g X Pp Pw T RB) | exact (pw_of_gsame _ _ S)]|].
  rewrite (kb_gsame _ _ S). lia.
Qed.

 
Lemma big_step_kb : forall {A} g g' (gof : A -> gzst) ex (m : GH -> SMG A) P,
  kb g' = kb g -> big_step g' gof ex m P -> big_step g gof ex m P.
Proof.
  intros A g g' gof ex m P K H garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & Pa & C).
  exists es. split; [exact L|]. split; [exact Pa|]. rewrite <- K. exact C.
Qed.




Lemma big_fetch_loop : forall f fuel g, RBI g -> gz_have g = 0 ->
  big_step g snd (fun r => fst r = -1 /\ gz_have (snd r) = 0)
    (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g)
    (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros f fuel. induction fuel as [|fu IH]; intros g RB H0; cbn [GzReadM.gz_fetch_loop].
  { apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia]. }
  cbv zeta.
  assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
   
  assert (AG : forall g1, RBI g1 -> pw g g1 ->
            big_step g1 snd (fun r => fst r = -1 /\ gz_have (snd r) = 0)
              (fun hk => if (gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))
                         then GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fu g1
                         else ZIface.sret (0, g1))
              (fun r => RBI (snd r) /\ pw g (snd r))).
  { intros g1 RB1 P1. apply big_step_if.
    - intros C. apply andb_prop in C as [C1 _]. apply Z.eqb_eq in C1.
      eapply big_step_weaken; [| | exact (IH g1 RB1 C1)].
      + intros r (R & P). split; [exact R | exact (pw_trans _ _ _ P1 P)].
      + intros r _ X. exact X.
    - intros _. apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia]. }
  apply big_step_if; intros HL.
  -  
    apply (big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = gz_have g) snd _ _ _
             (fun r => RBI (snd r) /\ pw g (snd r))); [apply big_look; exact RB | |].
    + intros [rc g1] (RB1 & P1). cbn [snd] in RB1, P1. cbv beta iota.
      apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia]|].
      apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia]|].
      exact (AG g1 RB1 P1).
    + intros [rc g1] (RB1 & P1) (F & Hh). cbn [fst snd] in RB1, P1, F, Hh. subst rc. cbv beta iota.
      rewrite Z.eqb_refl. apply bigL_ret. split; [exact (conj RB1 P1) | split; [reflexivity | rewrite Hh; exact H0]].
  - apply big_step_if; intros HC.
    +  
      destruct (gz_out g) as [[bo oo]|]; [| apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia]].
      cbv zeta. apply big_step_of_bigL0.
      apply (bigL_bind0 _ _ (fun r => rk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (snd r)));
        [apply big_load; exact PB|].
      intros [[rc bytes] g1] R. cbn [snd] in R. cbv beta iota zeta.
      assert (Rg : rk g g1) by (eapply rk_trans; [| exact R]; unfold rk, gsame; repeat split; reflexivity
                                || (destruct R as ((Pp & Ps & Pw) & T & Hv); unfold rk, gsame; repeat split; reflexivity)).
      top_if; apply bigL_ret; cbn [snd];
        (apply (fin2 g); [exact RB | | ];
         [ destruct Rg as ((Pp & Ps & Pw) & _); unfold gsame; cbn; rewrite Pp, Ps, Pw; repeat split; reflexivity
         | destruct Rg as (_ & T & _); cbn; exact T ]).
    + apply big_step_if; intros HG.
      *  
        apply (big_step_bind g snd (fun _ => False) snd _ _ _ (fun r => RBI (snd r) /\ gsame g (snd r))).
        -- apply big_step_of_bigL0. eapply (bigL_weaken 0 0); [lia | | apply big_decomp; exact RB].
           intros r (R & S). split; [exact (conj R S) | rewrite (kb_gsame _ _ S); lia].
        -- intros [[rc bytes] g1] (RB1 & S1). cbn [snd] in RB1, S1. cbv beta iota.
           apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB1 | exact (pw_of_gsame _ _ S1)] | cbn [fst snd]; lia]|].
           exact (AG g1 RB1 (pw_of_gsame _ _ S1)).
        -- intros _ _ [].
      *  
        apply big_step_of_bigL0.
        apply (bigL_bind0 _ _ (fun g1 => rk g g1));
          [apply big_gzerr; [apply rk_refl | exact PB | intros s Es; injection Es as <-; apply read_msgs_len] |].
        intros g1 R. apply bigL_ret. cbn [snd].
        split; [split; [exact (RBI_rk g g1 R RB) | exact (pw_of_rk _ _ R)] | rewrite (kb_rk _ _ R); lia].
Qed.

 
Lemma big_fetch : forall f fuel g, RBI g -> gz_have g = 0 ->
  big_step g snd (fun r => fst r = -1 /\ gz_have (snd r) = 0)
    (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g)
    (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros f fuel g RB H0. unfold GzReadM.gz_fetch_m. apply big_step_if; intros _.
  - apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia].
  - exact (big_fetch_loop f fuel g RB H0).
Qed.

 
Lemma big_skip_loop : forall f fuel ffuel g, RBI g ->
  big_step g snd (fun r => fst r = -1)
    (fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel ffuel g)
    (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros f fuel ffuel. induction fuel as [|fu IH]; intros g RB; cbn [GzReadM.gz_skip_loop].
  { apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia]. }
  cbv zeta.
  assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
  assert (NX : forall g1, RBI g1 -> pw g g1 ->
            big_step g1 snd (fun r => fst r = -1)
              (fun hk => if gz_skip g1 =? 0 then ZIface.sret (0, g1)
                         else GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fu ffuel g1)
              (fun r => RBI (snd r) /\ pw g (snd r))).
  { intros g1 RB1 P1. apply big_step_if; intros _.
    - apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia].
    - eapply big_step_weaken; [| | exact (IH g1 RB1)].
      + intros r (R & P). split; [exact R | exact (pw_trans _ _ _ P1 P)].
      + intros r _ X. exact X. }
  apply big_step_if; intros HH.
  -  
    apply (big_step_kb g (GzReadM.gz_skip_have_m g)); [apply kb_gsame; gsr|].
    apply NX; [apply (RBI_eq g); [reflexivity | reflexivity | reflexivity | exact RB] | split; reflexivity].
  - apply big_step_if; intros HE.
    +  
      apply big_step_of_bigL0.
      apply (bigL_bind0 _ _ (fun g1 => rk g g1)).
      * top_if; [apply big_gzerr; [apply rk_refl | exact PB | intros s Es; injection Es as <-; apply read_msgs_len]
                | apply bigL_ret; apply rk_refl].
      * intros g1 R. apply bigL_ret. cbn [snd].
        apply (fin2 g); [exact RB | |].
        -- destruct R as ((Pp & Ps & Pw) & _). unfold gsame. cbn. rewrite Pp, Ps, Pw. repeat split; reflexivity.
        -- destruct R as (_ & T & _). cbn. exact T.
    +  
      assert (H0 : gz_have g = 0) by (destruct (Z.eqb_spec (gz_have g) 0); [assumption | discriminate HH]).
      apply (big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = 0) snd _ _ _
               (fun r => RBI (snd r) /\ pw g (snd r))); [apply big_fetch; [exact RB | exact H0] | |].
      * intros [rc g1] (RB1 & P1). cbn [snd] in RB1, P1. cbv beta iota.
        apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia]|].
        exact (NX g1 RB1 P1).
      * intros [rc g1] (RB1 & P1) (F & Hh). cbn [fst snd] in RB1, P1, F, Hh. subst rc. cbv beta iota.
        rewrite Z.eqb_refl, Hh. cbn [andb Z.eqb]. apply bigL_ret. split; [exact (conj RB1 P1) | reflexivity].
Qed.

 
Lemma big_read_loop : forall f fuel ffuel len acc g, RBI g ->
  big_step g snd (fun _ => True)
    (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel ffuel len acc g)
    (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros f fuel ffuel. induction fuel as [|fu IH]; intros len acc g RB; cbn [GzReadM.gz_read_loop].
  { apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia]. }
  cbv zeta.
  assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
   
  assert (PR : forall n bytes (err : bool) g1, RBI g1 -> pw g g1 ->
            big_step g1 snd (fun _ => True)
              (fun hk => if (len - n =? 0) || err
                         then ZIface.sret (acc ++ bytes,
                                GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1)
                         else GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fu ffuel (len - n) (acc ++ bytes)
                                (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1))
              (fun r => RBI (snd r) /\ pw g (snd r))).
  { intros n bytes err g1 RB1 P1.
    assert (RB2 : RBI (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1))
      by (apply (RBI_eq g1); [reflexivity | reflexivity | reflexivity | exact RB1]).
    apply big_step_if; intros _.
    - apply big_step_ret; [split; [exact RB2 | exact P1] | apply kb_le_gsame; gsr].
    - apply (big_step_kb g1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1));
        [apply kb_gsame; gsr|].
      eapply big_step_weaken; [| | exact (IH (len - n) (acc ++ bytes) _ RB2)].
      + intros r (R & P). split; [exact R | exact (pw_trans _ _ _ P1 P)].
      + intros r _ X. exact X. }
  apply big_step_if; intros HH.
  -  
    apply (big_step_kb g (GzReadM.gz_set_xfer (gz_have g - Z.min (Z.min len 4294967295) (gz_have g))
                            (gz_next g + Z.min (Z.min len 4294967295) (gz_have g)) (gz_pos g) (gz_skip g) g));
      [apply kb_gsame; gsr|].
    apply PR; [apply (RBI_eq g); [reflexivity | reflexivity | reflexivity | exact RB] | split; reflexivity].
  - apply big_step_if; intros HE.
    +  
      apply big_step_of_bigL0.
      apply (bigL_bind0 _ _ (fun g1 => rk g g1)).
      * top_if; [apply big_gzerr; [apply rk_refl | exact PB | intros s Es; injection Es as <-; apply read_msgs_len]
                | apply bigL_ret; apply rk_refl].
      * intros g1 R. apply bigL_ret. cbn [snd].
        split; [split; [exact (RBI_rk g g1 R RB) | exact (pw_of_rk _ _ R)] | rewrite (kb_rk _ _ R); lia].
    + apply big_step_if; intros HF.
      *  
        assert (H0 : gz_have g = 0) by (destruct (Z.eqb_spec (gz_have g) 0); [assumption | discriminate HH]).
        apply (big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = 0) snd _ _ _
                 (fun r => RBI (snd r) /\ pw g (snd r))); [apply big_fetch; [exact RB | exact H0] | |].
        -- intros [rc g1] (RB1 & P1). cbn [snd] in RB1, P1. cbv beta iota zeta.
           apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB1 | exact P1] | cbn [fst snd]; lia]|].
           eapply big_step_weaken; [| | exact (IH len acc g1 RB1)].
           ++ intros r (R & P). split; [exact R | exact (pw_trans _ _ _ P1 P)].
           ++ intros r _ X. exact X.
        -- intros [rc g1] (RB1 & P1) (F & Hh). cbn [fst snd] in RB1, P1, F, Hh. subst rc. cbv beta iota zeta.
           rewrite Z.eqb_refl, Hh. cbn [andb Z.eqb]. rewrite orb_true_r.
           apply bigL_ret. split; [exact (conj RB1 P1) | exact I].
      * apply big_step_if; intros HC.
        --  
           apply (big_step_bind g snd (fun _ => False) snd _ _ _ (fun r => RBI (snd r) /\ rk g (snd r))).
           ++ apply big_step_of_bigL0. eapply (bigL_weaken 0 0); [lia | | apply big_load; exact PB].
              intros r R. split; [exact (conj (RBI_rk g _ R RB) R) | rewrite (kb_rk _ _ R); lia].
           ++ intros [[rc bytes] g1] (RB1 & R1). cbn [snd] in RB1, R1. cbv beta iota.
              exact (PR _ bytes _ g1 RB1 (pw_of_rk _ _ R1)).
           ++ intros _ _ [].
        --  
           apply (big_step_bind g snd (fun _ => False) snd _ _ _ (fun r => RBI (snd r) /\ gsame g (snd r))).
           ++ apply big_step_of_bigL0. eapply (bigL_weaken 0 0); [lia | | apply big_decomp; exact RB].
              intros r (R & S). split; [exact (conj R S) | rewrite (kb_gsame _ _ S); lia].
           ++ intros [[rc bytes] g1] (RB1 & S1). cbn [snd] in RB1, S1. cbv beta iota zeta.
              apply (big_step_kb g1 (gz_set_have 0 g1)); [apply kb_gsame; gsr|].
              apply PR; [apply (RBI_eq g1); [reflexivity | reflexivity | reflexivity | exact RB1]
                        | exact (pw_of_gsame _ _ S1)].
           ++ intros _ _ [].
Qed.

 
Lemma big_read : forall f fuel sfuel ffuel len g, RBI g ->
  big_step g snd (fun _ => True)
    (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel sfuel ffuel len g)
    (fun r => RBI (snd r) /\ pw g (snd r)).
Proof.
  intros f fuel sfuel ffuel len g RB. unfold GzReadM.gz_read_m.
  apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia]|].
  apply (big_step_bind g snd (fun r => fst r = -1) snd _ _ _ (fun r => RBI (snd r) /\ pw g (snd r))).
  - apply big_step_if; intros _.
    + apply big_step_ret; [split; [exact RB | apply pw_refl] | cbn [fst snd]; lia].
    + unfold GzReadM.gz_skip_m. apply big_skip_loop. exact RB.
  - intros [rc0 g0] (RB0 & P0). cbn [snd] in RB0, P0. cbv beta iota.
    apply big_step_if; intros _; [apply big_step_ret; [split; [exact RB0 | exact P0] | cbn [fst snd]; lia]|].
    apply (big_step_bind g0 snd (fun _ => True) snd _ _ _ (fun r => RBI (snd r) /\ pw g (snd r))).
    + eapply big_step_weaken; [| | apply big_read_loop; exact RB0].
      * intros r (R & P). split; [exact R | exact (pw_trans _ _ _ P0 P)].
      * intros r _ X. exact X.
    + intros [bytes g1] (RB1 & P1). cbn [snd] in RB1, P1. cbv beta iota zeta.
      destruct (negb (len - Z.of_nat (length bytes) =? 0) && negb (gz_eof g1 =? 0));
        (apply big_step_ret; [| cbn [fst snd]; apply kb_le_gsame; gsr]);
        (split; [apply (RBI_eq g1); [reflexivity | reflexivity | reflexivity | exact RB1] | exact P1]).
    + intros [bytes g1] (RB1 & P1) _. cbn [snd] in RB1, P1. cbv beta iota zeta.
      destruct (negb (len - Z.of_nat (length bytes) =? 0) && negb (gz_eof g1 =? 0)); apply bigL_ret;
        (split; [split; [apply (RBI_eq g1); [reflexivity | reflexivity | reflexivity | exact RB1] | exact P1] | exact I]).
  - intros [rc0 g0] (RB0 & P0) F. cbn [fst snd] in RB0, P0, F. subst rc0. cbv beta iota.
    rewrite Z.eqb_refl. apply bigL_ret. split; [exact (conj RB0 P0) | exact I].
Qed.



Lemma big_gzread : forall f fuel sfuel ffuel len g, (gz_mode g = GZ_READ -> RBI g) ->
  big_step g (fun r => snd r) (fun _ => True)
    (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel sfuel ffuel len g)
    (fun _ => True).
Proof.
  intros f fuel sfuel ffuel len g HR. unfold GzReadM.gzread_m.
  apply big_step_if; intros HM; [apply big_step_ret; [exact I | cbn [snd]; lia]|].
  assert (RB : RBI g) by (apply HR; destruct (Z.eqb_spec (gz_mode g) GZ_READ); [assumption | discriminate HM]).
  assert (PB : pbound g) by (destruct RB as (PB & _); exact PB).
  apply big_step_if; intros _; [apply big_step_ret; [exact I | cbn [snd]; lia]|].
  apply (big_step_bind g (fun g0 => g0) (fun _ => False) (fun r => snd r) _ _ _ (fun g0 => rk g g0)).
  - apply big_step_of_bigL0.
    eapply (bigL_weaken 0 0); [lia | intros g0 R; split; [exact R | rewrite (kb_rk _ _ R); lia] |].
    top_if; [apply big_gzerr; [apply rk_refl | exact PB | intros s Es; discriminate Es] | apply bigL_ret; apply rk_refl].
  - intros g0 R0.
    assert (RB0 : RBI g0) by exact (RBI_rk g g0 R0 RB).
    assert (PB0 : pbound g0) by (destruct RB0 as (PB0 & _); exact PB0).
    apply big_step_if; intros _.
    + apply big_step_of_bigL0.
      apply (bigL_bind0 _ _ (fun g1 => rk g0 g1)).
      * top_if; [apply big_gzerr; [apply rk_refl | exact PB0 | intros s Es; injection Es as <-; apply read_msgs_len]
                | apply bigL_ret; apply rk_refl].
      * intros g1 R1. apply bigL_ret. split; [exact I | cbn [snd]; rewrite (kb_rk _ _ R1); lia].
    + apply (big_step_bind g0 snd (fun _ => True) (fun r => snd r) _ _ _ (fun r => RBI (snd r))).
      * eapply big_step_weaken; [| | apply big_read; exact RB0]; [intros r (R & _); exact R | intros r _ X; exact X].
      * intros [bytes g1] RB1. cbn [snd] in RB1. cbv beta iota.
        assert (PB1 : pbound g1) by (destruct RB1 as (PB1 & _); exact PB1).
        apply big_step_if; intros _; [| apply big_step_ret; [exact I | cbn [snd]; lia]].
        apply big_step_if; intros _; [apply big_step_ret; [exact I | cbn [snd]; lia]|].
        apply big_step_if; intros _; [| apply big_step_ret; [exact I | cbn [snd]; lia]].
        apply big_step_of_bigL0.
        apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_errno; intros; exact I|]. intros e _.
        apply (bigL_bind0 _ _ (fun g2 => rk g1 g2));
          [apply big_gzerr; [apply rk_refl | exact PB1 | intros s Es; injection Es as <-; apply strerror_len] |].
        intros g2 R2. apply bigL_ret. split; [exact I | cbn [snd]; rewrite (kb_rk _ _ R2); lia].
      * intros [bytes g1] RB1 _. cbn [snd] in RB1. cbv beta iota.
        assert (PB1 : pbound g1) by (destruct RB1 as (PB1 & _); exact PB1).
        top_if; [| apply bigL_ret; split; [exact I | exact I]].
        top_if; [apply bigL_ret; split; [exact I | exact I]|].
        top_if; [| apply bigL_ret; split; [exact I | exact I]].
        apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_errno; intros; exact I|]. intros e _.
        apply (bigL_bind0 _ _ (fun _ => True)).
        -- eapply (bigL_weaken 0 0); [lia | intros; exact I |].
           apply (big_gzerr g1 g1); [apply rk_refl | exact PB1 | intros s Es; injection Es as <-; apply strerror_len].
        -- intros g2 _. apply bigL_ret. split; [exact I | exact I].
  - intros _ _ [].
Qed.

 
 
 
 
Lemma RBI_of_rhinv_wq : forall g, GzReadM.gz_rhinv g ->
  (forall z st, gz_strm g = GzInf z st -> GzReadCarS.wq st) -> RBI g.
Proof.
  intros g H WQ.
  pose proof (GzReadM.gz_rhinv_path g H) as P. pose proof (GzReadM.gz_rhinv_want g H) as (W & _).
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C & _).
  split; [exact P|]. split; [lia|].
  intros z st T. split; [apply GzReadRunPf.wbits_range; [exact (C z st T) | exact (WQ z st T)] | exact (WQ z st T)].
Qed.

 
Lemma RBI_of_rhinvE_rdW : forall g, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> RBI g.
Proof. intros g (H & _) (_ & WQ & _). exact (RBI_of_rhinv_wq g H WQ). Qed.



Theorem gzread_big : forall (g : GzStateS.gzst) (len : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
  0 <= len <= Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.SC_IO ->
  GzRunBig.gz_big_run g (fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk
    GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL len g).
Proof.
  intros g len OI _. apply (big_run_of_step g (fun r => snd r) (fun _ => True) _ (fun _ => True)).
  apply big_gzread. intros HM.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in OI.
  destruct OI as (_ & [(_ & H & WQ & _) | (HW & _)] & _).
  - exact (RBI_of_rhinv_wq g H WQ).
  - rewrite HM in HW. discriminate HW.
Qed.
