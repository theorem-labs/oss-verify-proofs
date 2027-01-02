(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzOpenM GzDopenM GzWrite_m GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Deflate Api14 Trees DeflInvBk DeflateInv.
Import ListNotations.
Open Scope Z_scope.

 
Local Lemma sbind_ret_gzsi : forall {St A B} (m : SM St A) (k : A -> SM St B) s b s',
  sbind m k s = MRet (b, s') -> exists a s1, m s = MRet (a, s1) /\ k a s1 = MRet (b, s').
Proof.
  intros St A B m k s b s' H. unfold sbind in H. destruct (m s) as [[a s1]| | |] eqn:E; cbn in H; try discriminate H.
  exists a, s1. split; [reflexivity| exact H].
Qed.

 
Local Ltac sm_step H :=
  lazymatch type of H with
  | sbind _ _ _ = MRet _ =>
      let a := fresh "a" in let s1 := fresh "s" in let E := fresh "E" in
      apply sbind_ret_gzsi in H; destruct H as (a & s1 & E & H); cbv beta in H
  | sret _ _ = MRet _ => cbv [sret] in H; injection H; clear H; intros; subst
  | context [match ?x with _ => _ end] => destruct x eqn:?; cbv beta iota zeta in H
  | context [if ?b then _ else _] => destruct b eqn:?; cbv beta iota zeta in H
  end.
Local Ltac sm_run H := repeat (progress (try (sm_step H))).

 
Lemma gz_opened_want8 : forall self pblk path gm fd start, 8 <= gz_want (gz_opened self pblk path gm fd start).
Proof. intros. unfold gz_opened, GZBUFSIZE. cbn. lia. Qed.

 
Lemma gz_open_m_want8 : forall {G} (hk : ZHooksS.gzhooks G) path fd mode s g s',
  GzOpenM.gz_open_m hk path fd mode s = MRet (Some g, s') -> 8 <= gz_want g.
Proof.
  intros G hk path fd mode s g s' H.
  unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail in H.
  sm_run H; try discriminate; try (injection H as <-); apply gz_opened_want8.
Qed.

 
Lemma gzdopen_m_want8 : forall {G} (hk : ZHooksS.gzhooks G) fd mode s g s',
  GzDopenM.gzdopen_m hk fd mode s = MRet (Some g, s') -> 8 <= gz_want g.
Proof.
  intros G hk fd mode s g s' H. unfold GzDopenM.gzdopen_m in H.
  destruct (fd <? 0); [cbv [sret] in H; discriminate H|].
  apply sbind_ret_gzsi in H as (r & s1 & _ & H). destruct r as [[pb ?]|]; [| cbv [sret] in H; discriminate H].
  apply sbind_ret_gzsi in H as (og & s2 & E & H). apply sbind_ret_gzsi in H as (u & s3 & _ & H).
  cbv [sret] in H. injection H as -> _. exact (gz_open_m_want8 hk _ _ _ _ _ _ E).
Qed.

 
Lemma gzbuffer_want8 : forall g sz, 8 <= gz_want g -> 8 <= gz_want (snd (gzbuffer_m g sz)).
Proof.
  intros g sz H. unfold gzbuffer_m. cbn [snd].
  destruct (gzbuffer_rc (gz_mode g) (gz_size g) sz =? 0); [| exact H].
  unfold gz_set_want, gzbuffer_want. cbn. destruct (Z.ltb_spec 8 sz); lia.
Qed.

 
Local Ltac wsz :=
  cbv [gz_error_m gz_set_errmsg];
  repeat (match goal with |- context [if ?b then _ else _] => destruct b | |- context [match ?x with _ => _ end] => destruct x end);
  split; reflexivity.

 
Lemma gz_error_h_want_size : forall {G} (hk : ZHooksS.gzhooks G) g e msg s g1 s1,
  GzErrorS.gz_error_h hk g e msg s = MRet (g1, s1) -> gz_want g1 = gz_want g /\ gz_size g1 = gz_size g.
Proof.
  intros G hk g e msg s g1 s1 H. unfold GzErrorS.gz_error_h in H.
  apply sbind_ret_gzsi in H as (u & s2 & _ & H).
  destruct msg as [m|].
  - destruct (e =? Z_MEM_ERROR).
    + cbv [sret] in H. injection H as <- _. wsz.
    + apply sbind_ret_gzsi in H as (r & s3 & _ & H). cbv [sret] in H. injection H as <- _. wsz.
  - cbv [sret] in H. injection H as <- _. wsz.
Qed.

 
Lemma gz_init_want_size : forall {G} (hk : ZHooksS.gzhooks G) (gzerr : gzst -> Z -> option (list Z) -> SM G gzst) g s r g' s',
  (forall g0 e msg s0 g1 s1, gzerr g0 e msg s0 = MRet (g1, s1) -> gz_want g1 = gz_want g0 /\ gz_size g1 = gz_size g0) ->
  GzWrite_m.gz_init_m hk gzerr g s = MRet ((r, g'), s') -> gz_want g' = gz_want g /\ (gz_size g' = gz_size g \/ gz_size g' = gz_want g).
Proof.
  intros G hk gzerr g s r g' s' KE H. unfold GzWrite_m.gz_init_m in H. cbv zeta in H.
  sm_run H;
    first [ match goal with E : gzerr _ _ _ _ = MRet _ |- _ =>
              destruct (KE _ _ _ _ _ _ E) as [W S]; split; [exact W| left; exact S] end
          | cbn; split; [reflexivity| right; reflexivity] ].
Qed.

 
Lemma gz_look_alloc_want_size : forall (gzerrh : forall G, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> SM G gzst)
    {G} (hk : ZHooksS.gzhooks G) g s b g' s',
  (forall G0 (hk0 : ZHooksS.gzhooks G0) g0 e msg s0 g1 s1, gzerrh G0 hk0 g0 e msg s0 = MRet (g1, s1) ->
     gz_want g1 = gz_want g0 /\ gz_size g1 = gz_size g0) ->
  GzReadM.gz_look_alloc gzerrh hk g s = MRet ((b, g'), s') ->
  gz_want g' = gz_want g /\ (gz_size g' = 0 \/ gz_size g' = gz_size g \/ gz_size g' = gz_want g).
Proof.
  intros gzerrh G hk g s b g' s' KE H. unfold GzReadM.gz_look_alloc in H. cbv zeta in H.
  sm_run H;
    first [ match goal with E : gzerrh _ _ _ _ _ _ = MRet _ |- _ =>
              destruct (KE _ _ _ _ _ _ _ _ E) as [W S]; cbn in W, S; rewrite W, S; cbn;
              split; [reflexivity| first [left; reflexivity| right; left; reflexivity]] end
          | cbn; split; [reflexivity| first [right; left; reflexivity| right; right; reflexivity]] ].
Qed.

 
Lemma gz_reset_want_size : forall g, gz_want (gz_reset_m g) = gz_want g /\ gz_size (gz_reset_m g) = gz_size g.
Proof. intros g. split; reflexivity. Qed.

 
Lemma gz_size8_wok : forall g, GzWrite_m.gz_wok g -> gz_size g <> 0 -> 8 <= gz_size g.
Proof.
  intros g W NZ. destruct W as (_ & W8 & _ & _ & _ & _ & _ & _ & _ & SZ).
  destruct (SZ NZ) as (EQ & _). rewrite EQ. exact W8.
Qed.

 
Definition gz_wcfg (ds : DeflateState.deflate_state) : Z * Z := (DeflateState.ds_w_size ds, DeflateState.ds_lit_bufsize ds).



Lemma bk_wcfg : forall s s', DeflInvBk.bk s' = DeflInvBk.bk s -> gz_wcfg s' = gz_wcfg s.
Proof. intros s s' E. unfold DeflInvBk.bk in E. injection E as _ _ _ _ _ E6 _ E8. unfold gz_wcfg. rewrite E6, E8. reflexivity. Qed.

Lemma lm_init14_wcfg : forall s, gz_wcfg (Api14.lm_init14 s) = gz_wcfg s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end. reflexivity.
Qed.

Local Lemma deflateResetKeep14_wcfg_fst : forall s, gz_wcfg (fst (Api14.deflateResetKeep14 s)) = gz_wcfg s.
Proof.
  intros s. unfold Api14.deflateResetKeep14.
  destruct (Deflate.deflateStateCheck s); [reflexivity|].
  unfold gz_wcfg, Api14.rk_prefix, Trees.tr_init. cbv zeta. cbn [fst].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma deflateResetKeep14_wcfg : forall s s' r, Api14.deflateResetKeep14 s = (s', r) -> gz_wcfg s' = gz_wcfg s.
Proof.
  intros s s' r E. apply (f_equal fst) in E. cbn [fst] in E. rewrite <- E. apply deflateResetKeep14_wcfg_fst.
Qed.

 
Lemma deflateReset14_wcfg : forall s s' rc, Api14.deflateReset14 s = (s', rc) -> gz_wcfg s' = gz_wcfg s.
Proof.
  intros s s' rc E. unfold Api14.deflateReset14 in E.
  destruct (Api14.deflateResetKeep14 s) as [s1 r] eqn:K.
  rewrite <- (deflateResetKeep14_wcfg _ _ _ K).
  destruct (r =? Z_OK); injection E as <- _; [apply lm_init14_wcfg| reflexivity].
Qed.

 
Lemma deflateInit2_14_wcfg : forall {St} (hz : zhooks St) zc lvl strat s ds zr s',
  Api14.deflateInit2_14_m hz zc lvl 8 31 8 strat s = MRet ((Some ds, zr), s') -> gz_wcfg ds = (32768, 16384).
Proof.
  intros St hz zc lvl strat s ds zr s' H.
  unfold Api14.deflateInit2_14_m in H. destruct (Deflate.di_bad lvl 8 31 8 strat); [cbv [sret] in H; discriminate H|].
  unfold Api14.dinit14_body in H. apply sbind_ret_gzsi in H as (r0 & s1 & _ & H).
  destruct r0 as [[b0 g0]|]; [| cbv [sret] in H; discriminate H].
  unfold Api14.dinit14_k1 in H. apply sbind_ret_gzsi in H as (rw & s2 & _ & H).
  unfold Api14.dinit14_k2 in H. apply sbind_ret_gzsi in H as (rp & s3 & _ & H).
  unfold Api14.dinit14_k3 in H. apply sbind_ret_gzsi in H as (rh & s4 & _ & H).
  unfold Api14.dinit14_k4 in H. apply sbind_ret_gzsi in H as (rb & s5 & _ & H).
  unfold Api14.dinit14_k5 in H.
  set (S0 := Deflate.s_pb _ rb) in H.
  destruct (DeflateState.ds_window_blk S0), (DeflateState.ds_prev_blk S0), (DeflateState.ds_head_blk S0),
           (DeflateState.ds_pending_buf_blk S0);
    try (apply sbind_ret_gzsi in H as (u & s6 & _ & H); cbv [sret] in H; discriminate H).
  match type of H with context [Api14.deflateReset14 ?x] => destruct (Api14.deflateReset14 x) as [s7 rc] eqn:ER end.
  cbv [sret] in H. injection H as <- _.
  rewrite (deflateReset14_wcfg _ _ _ ER). subst S0.
  destruct rw as [[? ?]|], rp as [[? ?]|], rh as [[? ?]|], rb as [[? ?]|]; vm_compute; reflexivity.
Qed.

 
Local Lemma wok_wcfg : forall g z ds, GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384.
Proof.
  intros g z ds W NZ D0 ES. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SZ).
  destruct (SZ NZ) as (_ & _ & _ & _ & DEF).
  destruct (DEF D0) as (b & os & z' & ds' & q & _ & _ & _ & ES' & _ & EW & EL & _).
  rewrite ES in ES'. injection ES' as -> ->. split; assumption.
Qed.

 
Lemma wok_lbs_le_wsize : forall g z ds, GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  DeflateState.ds_lit_bufsize ds <= DeflateState.ds_w_size ds.
Proof. intros g z ds W NZ D0 ES. destruct (wok_wcfg g z ds W NZ D0 ES) as [EW EL]. lia. Qed.

 
Lemma wok_pbs : forall g z ds, GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  DeflateInv.dcfg ds -> DeflateState.ds_pending_buf_size ds = 65536 /\ DeflateState.ds_w_size ds + 6 <= DeflateState.ds_pending_buf_size ds.
Proof.
  intros g z ds W NZ D0 ES C. destruct (wok_wcfg g z ds W NZ D0 ES) as [EW EL].
  pose proof (DeflateInv.cf_pbs _ C) as P. lia.
Qed.

 
Lemma wok_pbs_DI : forall g z ds, GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  DeflateInv.DI ds -> DeflateState.ds_pending_buf_size ds = 65536 /\ DeflateState.ds_w_size ds + 6 <= DeflateState.ds_pending_buf_size ds.
Proof. intros g z ds W NZ D0 ES [C _]. exact (wok_pbs g z ds W NZ D0 ES C). Qed.
