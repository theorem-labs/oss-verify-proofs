(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBufferS GzSeekM GzBoundS GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzRunFacts GzReadRun GzReadRunPd GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf GzReadUiPf GzBytesL GzRdOpsM GzGetsM GzOpenM GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM GzWrite_m GzWriteRun GzCompRunPf GzqM GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Lemma sbind_inv : forall {St A B} (m : ZIface.SM St A) (f : A -> ZIface.SM St B) s b s',
  ZIface.sbind m f s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ f a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]| | |] eqn:E; cbn [Prog.mbind fst snd] in H; try discriminate H.
  exists a, s1. split; [reflexivity | exact H].
Qed.
Lemma sret_inv : forall {St A} (x : A) (s : St) b s', ZIface.sret x s = Prog.MRet (b, s') -> b = x /\ s' = s.
Proof. intros St A x s b s' H. unfold ZIface.sret in H. inversion H. split; reflexivity. Qed.

 
Lemma grow_refl : forall b g, 0 <= b -> GzGrowS.grow b g g.
Proof. intros b g Hb L. split; [exact L | lia]. Qed.

 
Lemma gzbuffer_grow : GzGrowS.gzbuffer_grow_stmt.
Proof.
  intros g sz. unfold GzBufferS.gzbuffer_m. cbn [snd].
  destruct (GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz =? 0); [| apply grow_refl; lia].
  intros L. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. unfold gz_set_want. cbn. lia.
Qed.

 
Lemma gzrewind_grow : GzGrowS.gzrewind_grow_stmt.
Proof.
  intros g gh a gh' _ H. unfold GzSeekM.gzrewind_m in H.
  destruct (GzSeekM.gzrewind_ok g).
  - apply sbind_inv in H as (r & s1 & _ & H).
    destruct (r =? -1).
    + apply sret_inv in H as (-> & _). apply grow_refl. lia.
    + apply sbind_inv in H as (u & s2 & _ & H). apply sret_inv in H as (-> & _). cbn [snd].
      intros L. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. unfold gz_reset_m. cbn. lia.
  - apply sret_inv in H as (-> & _). apply grow_refl. lia.
Qed.

 
Definition post {St A} (P : A -> Prop) (m : ZIface.SM St A) : Prop :=
  forall s a s', m s = Prog.MRet (a, s') -> P a.
Lemma post_ret : forall {St A} (P : A -> Prop) (a : A), P a -> @post St A P (ZIface.sret a).
Proof. intros St A P a H s a' s' E. unfold ZIface.sret in E. injection E as <- _. exact H. Qed.
Lemma post_bind : forall {St A B} (Q : B -> Prop) (P : A -> Prop) (m : ZIface.SM St B) (f : B -> ZIface.SM St A),
  post Q m -> (forall b, Q b -> post P (f b)) -> post P (ZIface.sbind m f).
Proof.
  intros St A B Q P m f Hm Hf s a s' E. apply sbind_inv in E as (b & s1 & E1 & E2).
  exact (Hf b (Hm s b s1 E1) s1 a s' E2).
Qed.
Lemma post_true : forall {St A} (m : ZIface.SM St A), post (fun _ => True) m.
Proof. intros St A m s a s' _. exact Logic.I. Qed.
Lemma post_mono : forall {St A} (P P' : A -> Prop) (m : ZIface.SM St A), post P m -> (forall a, P a -> P' a) -> post P' m.
Proof. intros St A P P' m H HP s a s' E. exact (HP a (H s a s' E)). Qed.

 
Definition FR (g g' : gzst) : Prop := gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g.
Ltac fr_close :=
  unfold FR in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; cbn in *; split; congruence.
Ltac dif := match goal with |- context [if ?c then _ else _] => destruct c end.
 
Ltac pb_true := apply post_bind with (Q := fun _ => True); [apply post_true|].

Lemma error_m_FR : forall g e m a, FR g (gz_error_m g e m a) /\ gz_have (gz_error_m g e m a) = gz_have g.
Proof.
  intros g e m a. unfold gz_error_m, gz_set_errmsg.
  destruct m as [s|]; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; repeat split; reflexivity.
Qed.
Lemma error_h_FR : forall G (hk : ZHooksS.gzhooks G) g err msg,
  post (fun g' => FR g g' /\ gz_have g' = gz_have g) (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk g err msg. unfold GzErrorS.gz_error_h. pb_true. intros _ _.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR); [apply post_ret, error_m_FR|].
    pb_true. intros r _. apply post_ret, error_m_FR.
  - apply post_ret, error_m_FR.
Qed.
 
Ltac pb_err :=
  match goal with |- post _ (ZIface.sbind (GzErrorS.gz_error_h ?hk ?g ?e ?m) _) =>
    apply post_bind with (Q := fun g' => FR g g' /\ gz_have g' = gz_have g); [apply error_h_FR|] end.

Lemma load_FR : forall G (hk : ZHooksS.gzhooks G) g len,
  post (fun r => FR g (snd r)) (GzReadM.gz_load_m strerr gzerr hk g len).
Proof.
  intros G hk g len. unfold GzReadM.gz_load_m. cbv zeta. pb_true. intros _ _. pb_true. intros [ret bytes] _.
  cbv beta iota. dif.
  - pb_true. intros e _. dif.
    + dif; [apply post_ret; fr_close|]. pb_err. intros g2 F. apply post_ret. fr_close.
    + pb_err. intros g2 F. apply post_ret. fr_close.
  - dif; apply post_ret; fr_close.
Qed.
Ltac pb_load :=
  match goal with |- post _ (ZIface.sbind (GzReadM.gz_load_m _ _ ?hk ?g ?len) _) =>
    apply post_bind with (Q := fun r => FR g (snd r)); [apply load_FR|] end.

Lemma avail_FR : forall G (hk : ZHooksS.gzhooks G) g,
  post (fun r => FR g (snd r)) (GzReadM.gz_avail_m strerr gzerr hk g).
Proof.
  intros G hk g. unfold GzReadM.gz_avail_m.
  dif; [apply post_ret; fr_close|]. dif; [apply post_ret; fr_close|].
  destruct (gz_in g) as [[bi ii]|]; [|apply post_ret; fr_close]. cbv zeta.
  pb_load. intros [[rc bytes] g1] F. cbv beta iota. dif; apply post_ret; fr_close.
Qed.
Ltac pb_avail :=
  match goal with |- post _ (ZIface.sbind (GzReadM.gz_avail_m _ _ ?hk ?g) _) =>
    apply post_bind with (Q := fun r => FR g (snd r)); [apply avail_FR|] end.

Lemma alloc_FR : forall G (hk : ZHooksS.gzhooks G) g,
  post (fun r => FR g (snd r)) (GzReadM.gz_look_alloc gzerr hk g).
Proof.
  intros G hk g. unfold GzReadM.gz_look_alloc.
  dif; [apply post_ret; fr_close|]. cbv zeta. pb_true. intros ri _. pb_true. intros ro _.
  destruct ri as [[bi fi]|], ro as [[bo fo]|].
  - pb_true. intros [ost zr] _. cbv beta iota. destruct ost as [st|].
    + apply post_ret. fr_close.
    + pb_true. intros _ _. pb_true. intros _ _. pb_err. intros g2 F. apply post_ret. fr_close.
  - pb_true. intros _ _. pb_true. intros _ _. pb_err. intros g2 F. apply post_ret. fr_close.
  - pb_true. intros _ _. pb_true. intros _ _. pb_err. intros g2 F. apply post_ret. fr_close.
  - pb_true. intros _ _. pb_true. intros _ _. pb_err. intros g2 F. apply post_ret. fr_close.
Qed.

Lemma reset_FR : forall G (hk : ZHooksS.gzhooks G) g, post (fun g' => FR g g') (GzReadM.gz_inf_reset hk g).
Proof.
  intros G hk g. unfold GzReadM.gz_inf_reset.
  destruct (gz_strm g) as [| |z st]; try (apply post_ret; fr_close).
  pb_true. intros [[st' z'] x] _. cbv beta iota. apply post_ret. fr_close.
Qed.

Lemma look_FR : forall G (hk : ZHooksS.gzhooks G) g,
  post (fun r => FR g (snd r)) (GzReadM.gz_look_m strerr gzerr hk g).
Proof.
  intros G hk g. unfold GzReadM.gz_look_m.
  apply post_bind with (Q := fun r => FR g (snd r)); [apply alloc_FR|]. intros [ok g1] F1. cbv beta iota zeta.
  dif; [apply post_ret; fr_close|]. dif.
  - dif.
    + pb_avail. intros [rc g2] F2. cbv beta iota. dif; [apply post_ret; fr_close|]. dif; [apply post_ret; fr_close|].
      apply post_bind with (Q := fun g' => FR g2 g'); [apply reset_FR|]. intros g3 F3. apply post_ret. fr_close.
    + apply post_bind with (Q := fun g' => FR g1 g'); [apply reset_FR|]. intros g3 F3. apply post_ret. fr_close.
  - pb_avail. intros [rc g2] F2. cbv beta iota. dif; [apply post_ret; fr_close|]. dif; [apply post_ret; fr_close|].
    dif.
    + apply post_bind with (Q := fun g' => FR g2 g'); [apply reset_FR|]. intros g3 F3. apply post_ret. fr_close.
    + apply post_ret. destruct (gz_out g2) as [[bo oo]|]; fr_close.
Qed.

Lemma decomp_loop_FR : forall G (hk : ZHooksS.gzhooks G) fuel had ret acc g,
  post (fun r => FR g (snd r)) (GzReadM.gz_decomp_loop strerr gzerr hk fuel had ret acc g).
Proof.
  intros G hk fuel. induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop];
    [apply post_ret; fr_close|]. cbv zeta.
  apply post_bind with (Q := fun r => FR g (snd r)).
  { dif; [apply avail_FR | apply post_ret; fr_close]. }
  intros [rc g1] F1. cbv beta iota. dif; [apply post_ret; fr_close|]. dif.
  - apply post_bind with (Q := fun g' => FR g1 g').
    { dif; [eapply post_mono; [apply error_h_FR|]; intros g' [F' _]; exact F' | apply post_ret; fr_close]. }
    intros g2 F2. apply post_ret. fr_close.
  - destruct (gz_strm g1) as [| |z st]; try (apply post_ret; fr_close).
    pb_true. intros [[st' zr] hd] _. cbv beta iota zeta.
    repeat dif; first
      [ apply post_ret; fr_close
      | pb_err; intros g3 F3; apply post_ret; fr_close
      | eapply post_mono; [apply IH|]; intros r F; fr_close ].
Qed.

Lemma decomp_FR : forall G (hk : ZHooksS.gzhooks G) fuel g tgt n,
  post (fun r => FR g (snd r) /\ (tgt = GzReadM.GzToUser -> gz_have (snd r) = Z.of_nat (length (snd (fst r)))))
    (GzReadM.gz_decomp_m strerr gzerr hk fuel g tgt n).
Proof.
  intros G hk fuel g tgt n. unfold GzReadM.gz_decomp_m.
  apply post_bind with (Q := fun r => FR g (snd r)); [apply decomp_loop_FR|]. intros [[ret bytes] g1] F1.
  cbv beta iota zeta. destruct tgt.
  - destruct (gz_out g1) as [[bo oo]|]; dif; apply post_ret; (split; [fr_close | intros X; discriminate X]).
  - dif; apply post_ret; (split; [fr_close | intros _; reflexivity]).
Qed.

 
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).

Lemma fetch_loop_FR : forall G (hk : ZHooksS.gzhooks G) df fuel g,
  post (fun r => FR g (snd r)) (GzReadM.gz_fetch_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) hk fuel g).
Proof.
  intros G hk df fuel. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_fetch_loop]; [apply post_ret; fr_close|].
  cbv zeta. dif.
  - apply post_bind with (Q := fun r => FR g (snd r)); [cbv beta; unfold GzReadFuel.rd_look; apply look_FR|].
    intros [rc g1] F1. cbv beta iota. dif; [apply post_ret; fr_close|]. dif; [apply post_ret; fr_close|].
    dif; [eapply post_mono; [apply IH|]; intros r F; fr_close | apply post_ret; fr_close].
  - dif.
    + destruct (gz_out g) as [[bo oo]|]; [|apply post_ret; fr_close].
      pb_load. intros [[rc bytes] g1] F1. cbv beta iota. dif; apply post_ret; fr_close.
    + dif.
      * apply post_bind with (Q := fun r => FR g (snd r)).
        { eapply post_mono; [unfold GzReadFuel.rd_decomp; apply decomp_FR|]. intros r [F _]. exact F. }
        intros [[rc bs] g1] F1. cbv beta iota. dif; [apply post_ret; fr_close|].
        dif; [eapply post_mono; [apply IH|]; intros r F; fr_close | apply post_ret; fr_close].
      * pb_err. intros g1 F1. apply post_ret. fr_close.
Qed.
Lemma fetch_FR : forall G (hk : ZHooksS.gzhooks G) df fuel g,
  post (fun r => FR g (snd r)) (GzReadM.gz_fetch_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) hk fuel g).
Proof. intros G hk df fuel g. unfold GzReadM.gz_fetch_m. dif; [apply post_ret; fr_close | apply fetch_loop_FR]. Qed.



Lemma rdW_of_entry : forall g, gz_mode g = GZ_READ -> GzGrowS.gz_entry g ->
  GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g.
Proof.
  intros g RD (C & W). destruct (W RD) as (WQ & UI & WB).
  destruct C as (_ & [[_ RH] | [WR _]] & _ & MO); [| rewrite RD in WR; discriminate WR].
  split; [split; [exact RH | exact MO]|].
  destruct WB as (WB1 & WB2). split; [split; [exact WB1 | exact WB2] | split; [exact WQ | exact UI]].
Qed.
 
Lemma rhinv_have : forall g, GzReadM.gz_rhinv g -> 0 <= gz_have g <= GzGrowS.GZ_B2.
Proof.
  intros g RH. pose proof (GzReadM.gz_rhinv_want g RH) as [_ S].
  destruct RH as (_ & _ & _ & H0 & H1 & _). unfold GzGrowS.GZ_B2.
  destruct (Z.ltb_spec 0 (gz_have g)) as [P|P]; [specialize (H1 P); lia | lia].
Qed.
 
Lemma runL_res : forall {A} n j (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R gh a gh',
  GzRunFacts.gz_runL n j ZHooksD.G0 m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh') /\ exists kept, R a kept.
Proof.
  intros A n j m own R gh a gh' H SW E.
  destruct (H gh SW) as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & SW0 & R0).
  rewrite E in E0. injection E0 as <- <-. split; [exact SW0 | exists (GzRunS.gz_kept own es); exact R0].
Qed.

 
Lemma gz_fetch_grow : GzGrowS.gz_fetch_grow_stmt.
Proof.
  intros g f gh a gh' EN RD H0 SW E.
  destruct (rdW_of_entry g RD EN) as [[RH MO] WD].
  assert (RI : GzReadRun.gz_rinvE g) by (split; [split; [exact RH | exact H0] | exact MO]).
  pose proof (GzReadRunPd.gz_fetch_runW g f RI WD) as RF.
  destruct (runL_res _ _ _ _ _ gh a gh' RF SW E) as (_ & kept & ((RH' & _) & _ & _) & _).
  pose proof (fetch_FR _ _ f f g gh a gh' E) as (P1 & S1).
  pose proof (rhinv_have _ RH') as HV.
  intros (L1 & L2). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. lia.
Qed.

 
Lemma s64_id : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z.leb_spec 0 x) as [P|P].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
  - rewrite <- (Z.mod_add x 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec (x + 1 * 2 ^ 64) (2 ^ 63)); lia.
Qed.

 
Lemma rhinv_parts : forall g, GzReadM.gz_rhinv g ->
  0 <= gz_have g /\ (0 < gz_have g -> 0 <= gz_next g /\ gz_next g + gz_have g <= 2 * gz_size g) /\ 0 <= gz_skip g.
Proof. intros g (_ & _ & _ & H0 & H1 & _ & _ & S0 & _). exact (conj H0 (conj H1 S0)). Qed.
Lemma rhinv_xfer : forall g h n p s, GzReadM.gz_rhinv g -> 0 <= h ->
  (0 < h -> 0 <= n /\ n + h <= 2 * gz_size g) -> 0 <= s -> GzReadM.gz_rhinv (GzReadM.gz_set_xfer h n p s g).
Proof.
  intros g h n p s RH H0 H1 S0.
  destruct RH as (C1 & C2 & C3 & _ & _ & C6 & C7 & _ & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj H0 (conj H1 (conj C6 (conj C7 (conj S0 (conj C9 (conj C10 (conj C11
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj C18 C19)))))))))))))))))).
Qed.
Lemma rhinvE_xfer : forall g h n p s, GzReadRun.gz_rhinvE g -> 0 <= h ->
  (0 < h -> 0 <= n /\ n + h <= 2 * gz_size g) -> 0 <= s -> GzReadRun.gz_rhinvE (GzReadM.gz_set_xfer h n p s g).
Proof. intros g h n p s [RH MO] H0 H1 S0. split; [apply rhinv_xfer; assumption | exact MO]. Qed.
Lemma rdW_xfer : forall g h n p s, GzReadRun.gz_rdW g -> GzReadRun.gz_rdW (GzReadM.gz_set_xfer h n p s g).
Proof. intros g h n p s W. exact W. Qed.
Lemma rhinvE_again : forall g a, GzReadRun.gz_rhinvE g -> (a = 0 \/ a = 1) -> GzReadRun.gz_rhinvE (gz_set_again a g).
Proof.
  intros g a [RH MO] A. split; [|exact MO].
  destruct RH as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _ & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj A (conj C10 (conj C11
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj C18 C19)))))))))))))))))).
Qed.
Lemma rhinvE_eof : forall g e, GzReadRun.gz_rhinvE g -> (e = 0 \/ e = 1) -> GzReadRun.gz_rhinvE (gz_set_eof e g).
Proof.
  intros g e [RH MO] A. split; [|exact MO].
  destruct RH as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & _ & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj A (conj C11
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj C18 C19)))))))))))))))))).
Qed.
Lemma rhinvE_past : forall g p, GzReadRun.gz_rhinvE g -> (p = 0 \/ p = 1) -> GzReadRun.gz_rhinvE (gz_set_past p g).
Proof.
  intros g p [RH MO] A. split; [|exact MO].
  destruct RH as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & _ & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj A
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj C18 C19)))))))))))))))))).
Qed.



Definition InE (e : Z) : Prop :=
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR].
Ltac inE := unfold InE; cbn [In]; repeat (first [left; reflexivity | right]).
Lemma rhinv_errmsg : forall g e m, GzReadM.gz_rhinv g -> InE e -> GzReadM.gz_rhinv (gz_set_errmsg e m g).
Proof.
  intros g e m RH IE.
  destruct RH as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & _ & C19).
  exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj C11
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj IE C19)))))))))))))))))).
Qed.
Lemma error_m_shape : forall g e m a,
  exists e' ms, gz_error_m g e m a = gz_set_errmsg e' ms g /\ (e' = e \/ e' = Z_MEM_ERROR).
Proof.
  intros g e m a. unfold gz_error_m.
  destruct m as [s|]; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; eexists; eexists;
    (split; [reflexivity | first [left; reflexivity | right; reflexivity]]).
Qed.
Lemma error_m_inv : forall g e m a, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> InE e ->
  GzReadRun.gz_rhinvE (gz_error_m g e m a) /\ GzReadRun.gz_rdW (gz_error_m g e m a).
Proof.
  intros g e m a [RH MO] WD IE. pose proof (GzReadRunPf.msgok_error_m g e m a) as MO'.
  destruct (error_m_shape g e m a) as (e' & ms & EQ & HE). rewrite EQ in *.
  split; [split; [apply rhinv_errmsg; [exact RH|] | exact MO'] | exact WD].
  destruct HE as [-> | ->]; [exact IE | inE].
Qed.
Lemma error_h_rh : forall G (hk : ZHooksS.gzhooks G) g err msg,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> InE err ->
  post (fun g' => GzReadRun.gz_rhinvE g' /\ GzReadRun.gz_rdW g' /\ FR g g' /\ gz_have g' = gz_have g)
    (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk g err msg RE WD IE.
  assert (K : forall m a, GzReadRun.gz_rhinvE (gz_error_m g err m a) /\ GzReadRun.gz_rdW (gz_error_m g err m a)
                          /\ FR g (gz_error_m g err m a) /\ gz_have (gz_error_m g err m a) = gz_have g).
  { intros m a. destruct (error_m_inv g err m a RE WD IE) as [R W]. destruct (error_m_FR g err m a) as [F H].
    exact (conj R (conj W (conj F H))). }
  unfold GzErrorS.gz_error_h. pb_true. intros _ _.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR); [apply post_ret, K|]. pb_true. intros r _. apply post_ret, K.
  - apply post_ret, K.
Qed.
Lemma error_h_sys : forall g err msg gh g' gh', SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg gh = Prog.MRet (g', gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros g err msg gh g' gh' SW E. unfold GzErrorS.gz_error_h in E. apply sbind_inv in E as (u & gh1 & E1 & E2).
  assert (SW1 : SysState.sys_wf (ZHooksS.gs_sys gh1)).
  { unfold GzErrorS.gz_msg_free_h in E1. destruct (gz_msg_freed g) as [b|].
    - exact (proj2 (GzBytesL.hooksS_free_keep SysState.sys_wf ZHooksD.G0 b gh u gh1 SW E1)).
    - apply sret_inv in E1 as (_ & ->). exact SW. }
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR); [apply sret_inv in E2 as (_ & ->); exact SW1|].
    apply sbind_inv in E2 as (r & gh2 & E3 & E4). apply sret_inv in E4 as (_ & ->).
    exact (proj2 (GzBytesL.hooksS_malloc_keep SysState.sys_wf ZHooksD.G0 _ gh1 r gh2 SW1 E3)).
  - apply sret_inv in E2 as (_ & ->). exact SW1.
Qed.

 
Lemma load_rh : forall G (hk : ZHooksS.gzhooks G) g len, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
  post (fun r => GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) /\ FR g (snd r) /\ gz_have (snd r) = gz_have g)
    (GzReadM.gz_load_m strerr gzerr hk g len).
Proof.
  intros G hk g len RE WD.
  assert (RE0 : GzReadRun.gz_rhinvE (gz_set_again 0 g)) by (apply rhinvE_again; [exact RE | left; reflexivity]).
  assert (RE1 : GzReadRun.gz_rhinvE (gz_set_again 1 (gz_set_again 0 g)))
    by (apply rhinvE_again; [exact RE0 | right; reflexivity]).
  assert (RE2 : GzReadRun.gz_rhinvE (gz_set_eof 1 (gz_set_again 0 g)))
    by (apply rhinvE_eof; [exact RE0 | right; reflexivity]).
  unfold GzReadM.gz_load_m. cbv zeta. pb_true. intros _ _. pb_true. intros [ret bytes] _. cbv beta iota. dif.
  - pb_true. intros e _. dif.
    + dif.
      * apply post_ret. cbn [snd]. split; [exact RE1 | split; [exact WD | split; [fr_close | reflexivity]]].
      * apply post_bind with (Q := fun g' => GzReadRun.gz_rhinvE g' /\ GzReadRun.gz_rdW g'
                                    /\ FR (gz_set_again 1 (gz_set_again 0 g)) g'
                                    /\ gz_have g' = gz_have (gz_set_again 1 (gz_set_again 0 g)));
          [apply error_h_rh; [exact RE1 | exact WD | inE]|].
        intros g2 (R2 & W2 & F2 & H2). apply post_ret. cbn [snd].
        split; [exact R2 | split; [exact W2 | split; [fr_close | rewrite H2; reflexivity]]].
    + apply post_bind with (Q := fun g' => GzReadRun.gz_rhinvE g' /\ GzReadRun.gz_rdW g'
                                  /\ FR (gz_set_again 0 g) g' /\ gz_have g' = gz_have (gz_set_again 0 g));
        [apply error_h_rh; [exact RE0 | exact WD | inE]|].
      intros g2 (R2 & W2 & F2 & H2). apply post_ret. cbn [snd].
      split; [exact R2 | split; [exact W2 | split; [fr_close | rewrite H2; reflexivity]]].
  - dif; apply post_ret; cbn [snd].
    + split; [exact RE2 | split; [exact WD | split; [fr_close | reflexivity]]].
    + split; [exact RE0 | split; [exact WD | split; [fr_close | reflexivity]]].
Qed.

Ltac fin6 RE WD SW :=
  unfold GzBoundS.gz_lowU; split; [lia | split; [lia | split; [lia | split; [exact RE | split; [exact WD | exact SW]]]]].



Lemma skip_loop_grow : forall df fuel g gh r gh' P0,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzBoundS.gz_lowU g -> gz_pos g + gz_skip g <= P0 -> P0 <= 2 ^ 62 ->
  GzReadM.gz_skip_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) (ZHooksS.hooksS ZHooksD.G0) fuel df g gh
    = Prog.MRet (r, gh') ->
  GzBoundS.gz_lowU (snd r) /\ gz_pos (snd r) + gz_skip (snd r) <= P0 /\ gz_have (snd r) <= GzGrowS.GZ_B2
  /\ GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros df fuel. induction fuel as [|f IH]; intros g gh r gh' P0 RE WD SW L PS P2 E;
    cbn [GzReadM.gz_skip_loop] in E; pose proof (rhinv_have g (proj1 RE)) as HV;
    pose proof (rhinv_parts g (proj1 RE)) as (HA & HN & HS); unfold GzBoundS.gz_lowU in L.
  { apply sret_inv in E as (-> & ->). cbn [snd]. unfold GzBoundS.gz_lowU.
    split; [lia | split; [lia | split; [lia | split; [exact RE | split; [exact WD | exact SW]]]]]. }
  cbv zeta in E. destruct (negb (gz_have g =? 0)) eqn:HZ.
  - apply negb_true_iff, Z.eqb_neq in HZ. cbv beta in E. unfold GzReadM.gz_skip_have_m in E. cbv zeta in E.
    set (n := Z.min (gz_have g) (gz_skip g)) in E.
    set (g1 := GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g - n) g) in E.
    assert (N0 : 0 <= n <= gz_have g /\ n <= gz_skip g) by (unfold n; lia).
    assert (EP : gz_pos g1 = gz_pos g + n) by (unfold g1; cbn; apply s64_id; unfold GzGrowS.GZ_B2 in HV; lia).
    assert (ES : gz_skip g1 = gz_skip g - n) by reflexivity.
    assert (EH : gz_have g1 = gz_have g - n) by reflexivity.
    assert (RE1 : GzReadRun.gz_rhinvE g1).
    { unfold g1. apply rhinvE_xfer; [exact RE | lia | | lia]. intros P. destruct (HN ltac:(lia)). lia. }
    assert (WD1 : GzReadRun.gz_rdW g1) by (unfold g1; apply rdW_xfer; exact WD).
    destruct (gz_skip g1 =? 0).
    + apply sret_inv in E as (-> & ->). cbn [snd]. fin6 RE1 WD1 SW.
    + apply (IH g1 gh r gh' P0 RE1 WD1 SW); [unfold GzBoundS.gz_lowU; lia | lia | exact P2 | exact E].
  - apply negb_false_iff, Z.eqb_eq in HZ. destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + apply sbind_inv in E as (g1 & s1 & E1 & E2). apply sret_inv in E2 as (-> & ->).
      assert (F : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ FR g g1 /\ gz_have g1 = gz_have g
                  /\ SysState.sys_wf (ZHooksS.gs_sys s1)).
      { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        - destruct (error_h_rh _ _ g ZIface.Z_BUF_ERROR _ RE WD ltac:(inE) gh g1 s1 E1) as (R1 & W1 & F1 & H1).
          exact (conj R1 (conj W1 (conj F1 (conj H1 (error_h_sys _ _ _ gh g1 s1 SW E1))))).
        - apply sret_inv in E1 as (-> & ->). exact (conj RE (conj WD (conj (conj eq_refl eq_refl) (conj eq_refl SW)))). }
      destruct F as (R1 & W1 & (P1 & S1) & H1 & SW1).
      pose proof (rhinv_parts g1 (proj1 R1)) as (HA1 & HN1 & _).
      assert (R2 : GzReadRun.gz_rhinvE (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))).
      { apply rhinvE_past; [| right; reflexivity]. apply rhinvE_xfer; [exact R1 | exact HA1 | exact HN1 | lia]. }
      cbn [snd]. split; [unfold GzBoundS.gz_lowU; cbn; lia|]. split; [cbn; lia|].
      split; [unfold GzGrowS.GZ_B2; cbn; lia|]. split; [exact R2|]. split; [exact W1 | exact SW1].
    + apply sbind_inv in E as ([rc g1] & s1 & E1 & E2). cbv beta iota in E2.
      assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct (runL_res _ _ _ _ _ gh (rc, g1) s1 (GzReadRunPd.gz_fetch_runW g df RI WD) SW E1)
        as (SW1 & kept & (RE1 & _ & _) & WD1).
      pose proof (fetch_FR _ _ df df g gh (rc, g1) s1 E1) as (P1 & S1). cbn [snd] in P1, S1, RE1, WD1.
      pose proof (rhinv_have g1 (proj1 RE1)) as HV1.
      destruct ((rc =? -1) && (gz_have g1 =? 0)).
      * apply sret_inv in E2 as (-> & ->). cbn [snd]. fin6 RE1 WD1 SW1.
      * cbv beta in E2. destruct (gz_skip g1 =? 0).
        -- apply sret_inv in E2 as (-> & ->). cbn [snd]. fin6 RE1 WD1 SW1.
        -- apply (IH g1 s1 r gh' P0 RE1 WD1 SW1); [unfold GzBoundS.gz_lowU; lia | lia | exact P2 | exact E2].
Qed.

 
Lemma gz_skip_grow : GzGrowS.gz_skip_grow_stmt.
Proof.
  intros g f sf gh a gh' EN RD (L & B) SW E. destruct (rdW_of_entry g RD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & _).
  unfold GzReadM.gz_skip_m in E. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in B.
  destruct (skip_loop_grow f sf g gh a gh' (gz_pos g + gz_skip g) RE WD SW L ltac:(lia) ltac:(lia) E)
    as (L' & PS & HV & _).
  intros _. split; [exact L' | unfold GzBoundS.gz_sum; lia].
Qed.

 
Lemma decomp_user_len : forall df g gh n rc bytes g1 gh1,
  GzReadRunPf.dinv g -> 0 <= n < 2 ^ 32 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadM.gz_decomp_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) df g GzReadM.GzToUser n gh
    = Prog.MRet ((rc, bytes, g1), gh1) ->
  Z.of_nat (length bytes) <= n.
Proof.
  intros df g gh n rc bytes g1 gh1 D N SW E. unfold GzReadM.gz_decomp_m in E.
  apply sbind_inv in E as ([[ret bs] g0] & gh0 & E1 & E2).
  destruct (runL_res _ _ _ _ _ gh _ gh0
              (GzReadRunPf.decomp_loop_runL GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 df n g D ltac:(lia) ltac:(lia)) SW E1)
    as (_ & kept & (_ & _ & _ & LEN & _)).
  cbn [snd fst] in LEN. cbv beta iota zeta in E2.
  destruct (ret =? ZIface.Z_STREAM_END); apply sret_inv in E2 as (EQ & _); injection EQ as _ -> _; exact LEN.
Qed.



Lemma read_loop_grow : forall df fuel len acc g gh r gh' P0,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzBoundS.gz_lowU g -> 0 <= len -> gz_pos g + gz_skip g + len <= P0 -> P0 <= 2 ^ 62 + 2 ^ 32 ->
  GzReadM.gz_read_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) (ZHooksS.hooksS ZHooksD.G0) fuel df len acc g gh
    = Prog.MRet (r, gh') ->
  GzBoundS.gz_lowU (snd r) /\ gz_pos (snd r) + gz_skip (snd r) <= P0 /\ gz_have (snd r) <= GzGrowS.GZ_B2.
Proof.
  intros df fuel. induction fuel as [|f IH]; intros len acc g gh r gh' P0 RE WD SW L L0 PS P2 E;
    cbn [GzReadM.gz_read_loop] in E; pose proof (rhinv_have g (proj1 RE)) as HV;
    pose proof (rhinv_parts g (proj1 RE)) as (HA & HN & HS); unfold GzBoundS.gz_lowU in L.
  { apply sret_inv in E as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia. }
   
  assert (PR : forall n bytes err g1 gh1, GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 ->
     SysState.sys_wf (ZHooksS.gs_sys gh1) -> 0 <= gz_skip g1 /\ 0 <= gz_pos g1 + n + gz_have g1 -> 0 <= n <= len ->
     gz_pos g1 + gz_skip g1 + len <= P0 ->
     (if (len - n =? 0) || err
      then ZIface.sret (acc ++ bytes,
             GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1)
      else GzReadM.gz_read_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) (ZHooksS.hooksS ZHooksD.G0) f df
             (len - n) (acc ++ bytes)
             (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1)) gh1
       = Prog.MRet (r, gh') ->
     GzBoundS.gz_lowU (snd r) /\ gz_pos (snd r) + gz_skip (snd r) <= P0 /\ gz_have (snd r) <= GzGrowS.GZ_B2).
  { intros n bytes err g1 gh1 RE1 WD1 SW1 L1 N0 PS1 E1.
    pose proof (rhinv_have g1 (proj1 RE1)) as HV1. pose proof (rhinv_parts g1 (proj1 RE1)) as (HA1 & HN1 & HS1).
    set (g2 := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1) in E1.
    assert (EP : gz_pos g2 = gz_pos g1 + n) by (unfold g2; cbn; apply s64_id; unfold GzGrowS.GZ_B2 in HV1; lia).
    assert (ES : gz_skip g2 = gz_skip g1) by reflexivity.
    assert (EH : gz_have g2 = gz_have g1) by reflexivity.
    assert (RE2 : GzReadRun.gz_rhinvE g2) by (unfold g2; apply rhinvE_xfer; [exact RE1 | exact HA1 | exact HN1 | exact HS1]).
    assert (WD2 : GzReadRun.gz_rdW g2) by (unfold g2; apply rdW_xfer; exact WD1).
    destruct ((len - n =? 0) || err).
    - apply sret_inv in E1 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia.
    - apply (IH (len - n) (acc ++ bytes) g2 gh1 r gh' P0 RE2 WD2 SW1);
        [unfold GzBoundS.gz_lowU; lia | lia | lia | exact P2 | exact E1]. }
  cbv zeta in E. destruct (negb (gz_have g =? 0)) eqn:HZ.
  -  
    apply negb_true_iff, Z.eqb_neq in HZ. cbv beta in E.
    set (n := Z.min (Z.min len 4294967295) (gz_have g)) in E.
    set (g1 := GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (gz_pos g) (gz_skip g) g) in E.
    assert (N0 : 0 <= n <= len /\ n <= gz_have g) by (unfold n; lia).
    assert (RE1 : GzReadRun.gz_rhinvE g1).
    { unfold g1. apply rhinvE_xfer; [exact RE | lia | | lia]. intros P. destruct (HN ltac:(lia)). lia. }
    assert (WD1 : GzReadRun.gz_rdW g1) by (unfold g1; apply rdW_xfer; exact WD).
    eapply (PR n _ _ g1 gh RE1 WD1 SW); [unfold g1; cbn; lia | lia | unfold g1; cbn; lia | exact E].
  - apply negb_false_iff, Z.eqb_eq in HZ. destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    +  
      apply sbind_inv in E as (g1 & s1 & E1 & E2). apply sret_inv in E2 as (-> & _).
      assert (F : FR g g1 /\ gz_have g1 = gz_have g).
      { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        - exact (error_h_FR _ _ _ _ _ gh g1 s1 E1).
        - apply sret_inv in E1 as (-> & _). split; [split|]; reflexivity. }
      destruct F as ((P1 & S1) & H1). cbn [snd]. unfold GzBoundS.gz_lowU. lia.
    + assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) eqn:BR.
      *  
        apply sbind_inv in E as ([rc g1] & s1 & E1 & E2). cbv beta iota in E2.
        destruct (runL_res _ _ _ _ _ gh (rc, g1) s1 (GzReadRunPd.gz_fetch_runW g df RI WD) SW E1)
          as (SW1 & kept & (RE1 & _ & _) & WD1).
        pose proof (fetch_FR _ _ df df g gh (rc, g1) s1 E1) as (P1 & S1). cbn [snd] in P1, S1, RE1, WD1.
        pose proof (rhinv_have g1 (proj1 RE1)) as HV1.
        destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))).
        -- apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia.
        -- apply (IH len acc g1 s1 r gh' P0 RE1 WD1 SW1); [unfold GzBoundS.gz_lowU; lia | lia | lia | exact P2 | exact E2].
      * destruct (gz_how g =? COPY) eqn:HC.
        --  
           apply sbind_inv in E as ([[rc bytes] g1] & s1 & E1 & E2). cbv beta iota in E2.
           pose proof (GzReadM.gz_rhinv_path g (proj1 RE)) as PO.
           destruct (runL_res _ _ _ _ _ gh _ s1
                       (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g (Z.min len 4294967295) (gz_blks g) ltac:(lia) (proj2 RE) PO
                          (Permutation_refl _)) SW E1) as (SW1 & kept & (_ & _ & _ & LEN)).
           destruct (load_rh _ _ g (Z.min len 4294967295) RE WD gh _ s1 E1) as (RE1 & WD1 & (P1 & S1) & H1).
           cbn [snd fst] in LEN, RE1, WD1, P1, S1, H1.
           eapply (PR (Z.of_nat (length bytes)) bytes _ g1 s1 RE1 WD1 SW1); [lia | lia | lia | exact E2].
        --  
           apply sbind_inv in E as ([[rc bytes] g1] & s1 & E1 & E2). cbv beta iota in E2.
           unfold GzReadFuel.rd_decomp in E1.
           pose proof (proj1 RE) as (_ & HW & C3 & _ & _ & _ & _ & _ & _ & _ & _ & C12 & _ & _ & _ & C16 & _).
           apply orb_false_iff in BR as (BL & BN). apply Z.eqb_neq in BL, HC. apply Z.ltb_ge in BN.
           assert (HG : gz_how g = GZIP) by (destruct HW as [X|[X|X]]; [contradiction | contradiction | exact X]).
           assert (S0 : 0 < gz_size g).
           { destruct C3 as [(Z0 & _) | (P & _)]; [| exact P].
             destruct (C12 HG) as (z & st & ES). rewrite (C16 Z0) in ES. discriminate ES. }
           assert (D : GzReadRunPf.dinv g) by (split; [exact RE | split; [exact S0 | exact WD]]).
           pose proof (decomp_user_len df g gh (Z.min len 4294967295) rc bytes g1 s1 D ltac:(lia) SW E1) as LEN.
           destruct (runL_res _ _ _ _ _ gh _ s1
                       (GzReadRunPd.gz_decomp_user_runW g df (Z.min len 4294967295) ltac:(lia) ltac:(lia) RI WD HG) SW E1)
             as (SW1 & kept & ((RE1 & _ & _) & WD1)).
           pose proof (decomp_FR _ _ df g GzReadM.GzToUser (Z.min len 4294967295) gh _ s1 E1) as ((P1 & S1) & HB).
           specialize (HB eq_refl). cbn [snd fst] in RE1, WD1, P1, S1, HB.
           eapply (PR (gz_have g1) bytes _ (gz_set_have 0 g1) s1 RE1 WD1 SW1); [cbn; lia | lia | cbn; lia | exact E2].
Qed.

 
Lemma gz_read_core : forall g f fu sf len gh a gh',
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzBoundS.gz_bndU g ->
  0 <= len <= 2 ^ 32 ->
  GzReadM.gz_read_m strerr gzerr LK (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS ZHooksD.G0) fu sf f len g gh
    = Prog.MRet (a, gh') ->
  GzBoundS.gz_lowU (snd a) /\ GzBoundS.gz_sum (snd a) <= GzBoundS.gz_sum g + (len + GzGrowS.GZ_B2).
Proof.
  intros g f fu sf len gh a gh' RE WD SW (L & B) LN E.
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in B. unfold GzReadM.gz_read_m in E.
  destruct (len =? 0) eqn:LZ.
  { apply sret_inv in E as (-> & _). cbn [snd]. split; [exact L | unfold GzBoundS.gz_sum; lia]. }
  apply sbind_inv in E as ([rc0 g0] & s0 & E1 & E2). cbv beta iota in E2.
  assert (K : GzBoundS.gz_lowU g0 /\ gz_pos g0 + gz_skip g0 <= gz_pos g + gz_skip g /\ gz_have g0 <= GzGrowS.GZ_B2
              /\ GzReadRun.gz_rhinvE g0 /\ GzReadRun.gz_rdW g0 /\ SysState.sys_wf (ZHooksS.gs_sys s0)).
  { destruct (gz_skip g =? 0).
    - apply sret_inv in E1 as (EQ & ->). injection EQ as _ ->.
      split; [exact L | split; [lia | split; [lia | split; [exact RE | split; [exact WD | exact SW]]]]].
    - unfold GzReadM.gz_skip_m in E1.
      exact (skip_loop_grow f sf g gh (rc0, g0) s0 _ RE WD SW L (Z.le_refl _) ltac:(lia) E1). }
  destruct K as (L0 & PS0 & HV0 & RE0 & WD0 & SW0). unfold GzBoundS.gz_lowU in L0.
  destruct (rc0 =? -1).
  { apply sret_inv in E2 as (-> & _). cbn [snd]. split; [unfold GzBoundS.gz_lowU; lia | unfold GzBoundS.gz_sum; lia]. }
  apply sbind_inv in E2 as ([bytes g1] & s1 & E3 & E4). cbv beta iota zeta in E4.
  destruct (read_loop_grow f fu len [] g0 s0 (bytes, g1) s1 (gz_pos g + gz_skip g + len) RE0 WD0 SW0
              ltac:(unfold GzBoundS.gz_lowU; lia) ltac:(lia) ltac:(lia) ltac:(lia) E3) as (L1 & PS1 & HV1).
  cbn [snd] in L1, PS1, HV1. unfold GzBoundS.gz_lowU in L1.
  destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0)));
    apply sret_inv in E4 as (-> & _); cbn [snd]; unfold GzBoundS.gz_lowU, GzBoundS.gz_sum; cbn; lia.
Qed.
Lemma gz_read_grow : GzGrowS.gz_read_grow_stmt.
Proof.
  intros g f fu sf len gh a gh' EN RD B LN SW E. destruct (rdW_of_entry g RD EN) as [RE WD].
  intros _. exact (gz_read_core g f fu sf len gh a gh' RE WD SW B LN E).
Qed.

 
Lemma gzread_grow : GzGrowS.gzread_grow_stmt.
Proof.
  intros g f fu sf len gh a gh' EN B LN SW E. unfold GzReadM.gzread_m in E.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD.
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply negb_false_iff, Z.eqb_eq in MD.
  destruct (rdW_of_entry g MD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply sbind_inv in E as (g0 & s0 & E1 & E2).
  assert (K : GzReadRun.gz_rhinvE g0 /\ GzReadRun.gz_rdW g0 /\ FR g g0 /\ gz_have g0 = gz_have g
              /\ SysState.sys_wf (ZHooksS.gs_sys s0)).
  { destruct (negb (gz_again g =? 0)).
    - destruct (error_h_rh _ _ g ZIface.Z_OK None RE WD ltac:(inE) gh g0 s0 E1) as (R0 & W0 & F0 & H0).
      exact (conj R0 (conj W0 (conj F0 (conj H0 (error_h_sys _ _ _ gh g0 s0 SW E1))))).
    - apply sret_inv in E1 as (-> & ->). exact (conj RE (conj WD (conj (conj eq_refl eq_refl) (conj eq_refl SW)))). }
  destruct K as (RE0 & WD0 & (Q0 & S0) & H0 & SW0).
  destruct (2147483648 <=? len).
  - apply sbind_inv in E2 as (g1 & s1 & E3 & E4). apply sret_inv in E4 as (-> & _).
    assert (F : FR g0 g1 /\ gz_have g1 = gz_have g0).
    { destruct (negb (GzReadM.gz_serious g0)).
      - exact (error_h_FR _ _ _ _ _ s0 g1 s1 E3).
      - apply sret_inv in E3 as (-> & _). split; [split|]; reflexivity. }
    destruct F as ((P1 & S1) & H1). cbn [snd]. intros L.
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. unfold GzGrowS.GZ_B2. lia.
  - apply sbind_inv in E2 as ([bytes g1] & s1 & E3 & E4). cbv beta iota in E4.
    assert (B0 : GzBoundS.gz_bndU g0)
      by (destruct B as (L & BB); unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; lia).
    destruct (gz_read_core g0 f fu sf len s0 (bytes, g1) s1 RE0 WD0 SW0 B0 LN E3) as (L1 & SM1). cbn [snd] in L1, SM1.
    assert (X : forall g2, FR g1 g2 -> gz_have g2 = gz_have g1 ->
                  GzBoundS.gz_lowU g2 /\ GzBoundS.gz_sum g2 <= GzBoundS.gz_sum g + (len + GzGrowS.GZ_B2)).
    { intros g2 (P2 & S2) H2. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. lia. }
    intros _. destruct (length bytes =? 0)%nat.
    + destruct (GzReadM.gz_serious g1).
      * apply sret_inv in E4 as (-> & _). cbn [snd]. apply X; [split|]; reflexivity.
      * destruct (negb (gz_again g1 =? 0)).
        -- apply sbind_inv in E4 as (e & s2 & _ & E5). apply sbind_inv in E5 as (g2 & s3 & E6 & E7).
           apply sret_inv in E7 as (-> & _). cbn [snd].
           destruct (error_h_FR _ _ _ _ _ s2 g2 s3 E6) as (F2 & H2). exact (X g2 F2 H2).
        -- apply sret_inv in E4 as (-> & _). cbn [snd]. apply X; [split|]; reflexivity.
    + apply sret_inv in E4 as (-> & _). cbn [snd]. apply X; [split|]; reflexivity.
Qed.

 
Lemma again_clear_inv : forall g gh g1 gh1,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (if negb (gz_again g =? 0) then GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g ZIface.Z_OK None
   else ZIface.sret g) gh = Prog.MRet (g1, gh1) ->
  GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ FR g g1 /\ gz_have g1 = gz_have g
  /\ SysState.sys_wf (ZHooksS.gs_sys gh1).
Proof.
  intros g gh g1 gh1 RE WD SW E1. destruct (negb (gz_again g =? 0)).
  - destruct (error_h_rh _ _ g ZIface.Z_OK None RE WD ltac:(inE) gh g1 gh1 E1) as (R0 & W0 & F0 & H0).
    exact (conj R0 (conj W0 (conj F0 (conj H0 (error_h_sys _ _ _ gh g1 gh1 SW E1))))).
  - apply sret_inv in E1 as (-> & ->). exact (conj RE (conj WD (conj (conj eq_refl eq_refl) (conj eq_refl SW)))).
Qed.

 
Lemma gzgetc_grow : GzGrowS.gzgetc_grow_stmt.
Proof.
  intros g f fu sf gh a gh' EN B SW E. unfold GzRdOpsM.gzgetc_m in E.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD.
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply negb_false_iff, Z.eqb_eq in MD.
  destruct (rdW_of_entry g MD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply sbind_inv in E as (g1 & s1 & E1 & E2). unfold GzRdOpsM.gz_again_clear in E1.
  destruct (again_clear_inv g gh g1 s1 RE WD SW E1) as (RE1 & WD1 & (Q1 & S1) & H1 & SW1).
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  intros _. destruct (negb (gz_have g1 =? 0)) eqn:HZ.
  - apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzRdOpsM.gz_take1.
    apply negb_true_iff, Z.eqb_neq in HZ.
    assert (EP : SysState.s64 (gz_pos g1 + 1) = gz_pos g1 + 1) by (apply s64_id; unfold GzGrowS.GZ_B2 in HV; lia).
    rewrite EP. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. cbn. unfold GzGrowS.GZ_B2 in *. lia.
  - apply sbind_inv in E2 as ([bytes g2] & s2 & E3 & E4).
    assert (B1 : GzBoundS.gz_bndU g1)
      by (unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND; lia).
    destruct (gz_read_core g1 f fu sf 1 s1 (bytes, g2) s2 RE1 WD1 SW1 B1 ltac:(lia) E3) as (L2 & SM2).
    cbn [snd] in L2, SM2. cbv beta in E4. cbn [fst snd] in E4.
    destruct bytes as [|b bs]; apply sret_inv in E4 as (-> & _); cbn [snd];
      (split; [exact L2 | unfold GzBoundS.gz_sum in *; lia]).
Qed.

 
Lemma gzfread_grow : GzGrowS.gzfread_grow_stmt.
Proof.
  intros g f fu sf size nitems gh a gh' EN B Hs Hn RG SW E. unfold GzRdOpsM.gzfread_m in E.
  assert (BP : 0 <= GzGrowS.gzfread_bound size nitems).
  { unfold GzGrowS.gzfread_bound, GzGrowS.GZ_B2. destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)); [lia|].
    pose proof (Z.mul_nonneg_nonneg size nitems Hs Hn). lia. }
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD.
  { apply sret_inv in E as (-> & _). apply grow_refl. exact BP. }
  apply negb_false_iff, Z.eqb_eq in MD.
  destruct (rdW_of_entry g MD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
  { apply sret_inv in E as (-> & _). apply grow_refl. exact BP. }
  apply sbind_inv in E as (g1 & s1 & E1 & E2). unfold GzRdOpsM.gz_again_clear in E1.
  destruct (again_clear_inv g gh g1 s1 RE WD SW E1) as (RE1 & WD1 & (Q1 & S1) & H1 & SW1).
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  intros _. unfold GzGrowS.gzfread_bound in *.
  destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)) eqn:OV.
  - destruct (GzReadM.gz_serious g1).
    + apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia.
    + apply sbind_inv in E2 as (g2 & s2 & E3 & E4). apply sret_inv in E4 as (-> & _). cbn [snd].
      destruct (error_h_FR _ _ _ _ _ s1 g2 s2 E3) as ((Q2 & S2) & H2).
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia.
  - destruct (size * nitems =? 0) eqn:ZE.
    + apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzGrowS.GZ_B2. nia.
    + apply sbind_inv in E2 as ([bytes g2] & s2 & E3 & E4). apply sret_inv in E4 as (-> & _). cbn [snd].
      apply Z.eqb_neq in ZE. apply andb_false_iff in OV.
      assert (LN : 0 <= size * nitems <= 2 ^ 32).
      { destruct RG as [R0|[R0|R0]]; [subst size; lia | nia |].
        destruct OV as [O|O]; [apply negb_false_iff, Z.eqb_eq in O; subst size; lia | apply Z.leb_gt in O; lia]. }
      assert (B1 : GzBoundS.gz_bndU g1)
        by (unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND; lia).
      destruct (gz_read_core g1 f fu sf (size * nitems) s1 (bytes, g2) s2 RE1 WD1 SW1 B1 LN E3) as (L2 & SM2).
      cbn [snd] in L2, SM2. split; [exact L2 | unfold GzBoundS.gz_sum in *; lia].
Qed.



Lemma gzungetc_grow : GzGrowS.gzungetc_grow_stmt.
Proof.
  intros g f sf c gh a gh' EN B SW E. unfold GzRdOpsM.gzungetc_m in E.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD.
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply negb_false_iff, Z.eqb_eq in MD.
  destruct (rdW_of_entry g MD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  apply sbind_inv in E as (g1 & s1 & E1 & E2).
   
  assert (K : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1) /\ FR g g1
              /\ gz_have g1 <= gz_have g + GzGrowS.GZ_B2 /\ 0 <= gz_have g1 /\ gz_pos g1 + gz_have g1 >= 0).
  { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:LH.
    - apply sbind_inv in E1 as ([rc g0] & s0 & E3 & E4). apply sret_inv in E4 as (-> & ->). cbn [snd].
      apply andb_true_iff in LH as (_ & HZ). apply Z.eqb_eq in HZ.
      assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct (runL_res _ _ _ _ _ gh (rc, g0) s0 (GzReadRunPd.gz_look_runW g RI WD) SW E3)
        as (SW0 & kept & (RE0 & _ & _) & WD0).
      assert (F0 : FR g g0) by (exact (look_FR _ _ g gh (rc, g0) s0 E3)).
      pose proof (rhinv_have g0 (proj1 RE0)) as HV0. destruct F0 as (Q0 & S0).
      split; [exact RE0 | split; [exact WD0 | split; [exact SW0 | split; [split; [exact Q0 | exact S0] |]]]]. lia.
    - apply sret_inv in E1 as (-> & ->).
      split; [exact RE | split; [exact WD | split; [exact SW | split; [split; reflexivity |]]]]. lia. }
  destruct K as (RE1 & WD1 & SW1 & (Q1 & S1) & H1 & HA1 & PH1).
  destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)).
  { apply sret_inv in E2 as (-> & _). cbn [snd]. intros _. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia. }
  apply sbind_inv in E2 as (g2 & s2 & E3 & E4). unfold GzRdOpsM.gz_again_clear in E3.
  destruct (again_clear_inv g1 s1 g2 s2 RE1 WD1 SW1 E3) as (RE2 & WD2 & (Q2 & S2) & H2 & SW2).
  apply sbind_inv in E4 as ([rc3 g3] & s3 & E5 & E6). cbv beta zeta in E6. cbn [fst snd] in E6.
   
  assert (K3 : GzBoundS.gz_lowU g3 /\ gz_pos g3 + gz_skip g3 <= gz_pos g + gz_skip g
               /\ gz_pos g3 + gz_skip g3 + gz_have g3 <= gz_pos g + gz_skip g + gz_have g + GzGrowS.GZ_B2
               /\ 0 <= gz_have g3 <= GzGrowS.GZ_B2).
  { destruct (negb (gz_skip g2 =? 0)).
    - unfold GzReadM.gz_skip_m in E5.
      destruct (skip_loop_grow f sf g2 s2 (rc3, g3) s3 _ RE2 WD2 SW2 ltac:(unfold GzBoundS.gz_lowU; lia) (Z.le_refl _)
                  ltac:(lia) E5) as (L3 & PS3 & HV3 & RE3 & _).
      cbn [snd] in L3, PS3, HV3, RE3. pose proof (rhinv_parts g3 (proj1 RE3)) as (HA3 & _ & _).
      split; [exact L3 | lia].
    - apply sret_inv in E5 as (EQ & _). injection EQ as _ ->. pose proof (rhinv_have g2 (proj1 RE2)) as HV2.
      split; [unfold GzBoundS.gz_lowU; lia | lia]. }
  destruct K3 as (L3 & PS3 & SM3 & HV3). unfold GzBoundS.gz_lowU in L3. intros _.
  assert (EP : SysState.s64 (gz_pos g3 - 1) = gz_pos g3 - 1) by (apply s64_id; unfold GzGrowS.GZ_B2 in HV3; lia).
  destruct (rc3 =? -1); [apply sret_inv in E6 as (-> & _); cbn [snd]; unfold GzBoundS.gz_lowU, GzBoundS.gz_sum; lia|].
  destruct (c <? 0); [apply sret_inv in E6 as (-> & _); cbn [snd]; unfold GzBoundS.gz_lowU, GzBoundS.gz_sum; lia|].
  destruct (gz_have g3 =? 0) eqn:H30.
  { apply Z.eqb_eq in H30. apply sret_inv in E6 as (-> & _). cbn [snd]. unfold GzRdOpsM.gz_push_empty. cbv zeta.
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. cbn. rewrite EP. lia. }
  destruct (gz_have g3 =? 2 * gz_size g3).
  { destruct (GzReadM.gz_serious g3).
    - apply sret_inv in E6 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia.
    - apply sbind_inv in E6 as (g4 & s4 & E7 & E8). apply sret_inv in E8 as (-> & _). cbn [snd].
      destruct (error_h_FR _ _ _ _ _ s3 g4 s4 E7) as ((Q4 & S4) & H4).
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia. }
  apply sret_inv in E6 as (-> & _). cbn [snd].
  assert (SL : forall h, gz_pos h = gz_pos g3 -> gz_skip h = gz_skip g3 -> gz_have h = gz_have g3 ->
                 GzBoundS.gz_lowU (GzRdOpsM.gz_push c h)
                 /\ GzBoundS.gz_sum (GzRdOpsM.gz_push c h) <= GzBoundS.gz_sum g + GzGrowS.GZ_B2).
  { intros h Ph Sh Hh. unfold GzRdOpsM.gz_push. cbv zeta. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. cbn.
    rewrite Ph. rewrite EP. lia. }
  destruct (gz_next g3 =? 0); apply SL; reflexivity.
Qed.

 
Lemma gzgetc_macro_grow : GzGrowS.gzgetc_macro_grow_stmt.
Proof.
  intros g f fu sf gh a gh' EN B WH SW E. unfold GzRdOpsM.gzgetc_macro_m in E.
  destruct (negb (gz_have g =? 0)) eqn:HZ.
  - apply negb_true_iff, Z.eqb_neq in HZ. apply sret_inv in E as (-> & _). cbn [snd].
    assert (HV : 0 <= gz_have g <= GzGrowS.GZ_B2).
    { destruct EN as ((_ & [[RD RH] | [WR _]] & _ & _) & _); [exact (rhinv_have g RH) | exfalso; exact (HZ (WH WR))]. }
    destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
    assert (EP : SysState.s64 (gz_pos g + 1) = gz_pos g + 1) by (apply s64_id; unfold GzGrowS.GZ_B2 in HV; lia).
    intros _. unfold GzRdOpsM.gz_take1. rewrite EP. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. cbn.
    unfold GzGrowS.GZ_B2 in *. lia.
  - exact (gzgetc_grow g f fu sf gh a gh' EN B SW E).
Qed.

 
Lemma rhinvE_setx : forall g h n p, GzReadRun.gz_rhinvE g -> 0 <= h ->
  (0 < h -> 0 <= n /\ n + h <= 2 * gz_size g) -> GzReadRun.gz_rhinvE (gz_set_x h n p g).
Proof.
  intros g h n p [RH MO] H0 H1. split; [|exact MO].
  destruct RH as (C1 & C2 & C3 & _ & _ & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  exact (conj C1 (conj C2 (conj C3 (conj H0 (conj H1 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj C11
    (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj C18 C19)))))))))))))))))).
Qed.
Lemma eol_index_range : forall l i k, GzGetsM.eol_index l i = Some k -> i <= k < i + Z.of_nat (length l).
Proof.
  induction l as [|b t IH]; intros i k E; cbn [GzGetsM.eol_index] in E; [discriminate E|].
  destruct (b =? 10); [injection E as <-; cbn [length]; lia|].
  apply IH in E. cbn [length]. lia.
Qed.
Lemma gets_loop_grow : forall df fuel left acc g gh r gh' P0,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzBoundS.gz_lowU g -> 0 <= left -> gz_pos g + gz_skip g + left <= P0 -> P0 <= 2 ^ 62 + 2 ^ 32 ->
  GzGetsM.gzgets_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) (ZHooksS.hooksS ZHooksD.G0) fuel df left acc g gh
    = Prog.MRet (r, gh') ->
  GzBoundS.gz_lowU (snd r) /\ gz_pos (snd r) + gz_skip (snd r) <= P0 /\ gz_have (snd r) <= GzGrowS.GZ_B2.
Proof.
  intros df fuel. induction fuel as [|f IH]; intros left acc g gh r gh' P0 RE WD SW L L0 PS P2 E;
    cbn [GzGetsM.gzgets_loop] in E; pose proof (rhinv_have g (proj1 RE)) as HV;
    pose proof (rhinv_parts g (proj1 RE)) as (HA & HN & HS); unfold GzBoundS.gz_lowU in L.
  { apply sret_inv in E as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia. }
  apply sbind_inv in E as ([rc g1] & s1 & E1 & E2). cbv beta iota in E2.
  assert (K : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1) /\ FR g g1
              /\ (gz_have g <> 0 -> g1 = g)).
  { destruct (gz_have g =? 0) eqn:HZ.
    - apply Z.eqb_eq in HZ.
      assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct (runL_res _ _ _ _ _ gh (rc, g1) s1 (GzReadRunPd.gz_fetch_runW g df RI WD) SW E1)
        as (SW1 & kept & (RE1 & _ & _) & WD1).
      pose proof (fetch_FR _ _ df df g gh (rc, g1) s1 E1) as F1.
      split; [exact RE1 | split; [exact WD1 | split; [exact SW1 | split; [exact F1 | intros X; contradiction]]]].
    - apply sret_inv in E1 as (EQ & ->). injection EQ as _ ->.
      split; [exact RE | split; [exact WD | split; [exact SW | split; [split; reflexivity | intros _; reflexivity]]]]. }
  destruct K as (RE1 & WD1 & SW1 & (Q1 & S1) & G1).
  pose proof (rhinv_have g1 (proj1 RE1)) as HV1. pose proof (rhinv_parts g1 (proj1 RE1)) as (HA1 & HN1 & HS1).
  assert (L1 : 0 <= gz_pos g1 + gz_have g1).
  { destruct (Z.eq_dec (gz_have g) 0) as [Z0|Z0]; [lia | rewrite (G1 Z0); lia]. }
  destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)).
  { apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia. }
  destruct (gz_have g1 =? 0) eqn:H10.
  { apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. cbn. lia. }
  apply Z.eqb_neq in H10. cbv zeta in E2.
  set (n0 := Z.min (gz_have g1) left) in E2.
  set (ch := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1)) in E2.
  assert (CL : Z.of_nat (length ch) <= n0) by (unfold ch, n0; rewrite length_firstn; lia).
  assert (ST : forall n b, 0 <= n <= n0 ->
     (if (left - n =? 0) || b then ZIface.sret (acc ++ firstn (Z.to_nat n) ch, GzGetsM.gz_x_consume n g1)
      else GzGetsM.gzgets_loop strerr gzerr LK (@GzReadFuel.rd_decomp strerr df) (ZHooksS.hooksS ZHooksD.G0) f df
             (left - n) (acc ++ firstn (Z.to_nat n) ch) (GzGetsM.gz_x_consume n g1)) s1 = Prog.MRet (r, gh') ->
     GzBoundS.gz_lowU (snd r) /\ gz_pos (snd r) + gz_skip (snd r) <= P0 /\ gz_have (snd r) <= GzGrowS.GZ_B2).
  { intros n b N E3. unfold n0 in N.
    set (g2 := GzGetsM.gz_x_consume n g1) in E3.
    assert (EP : gz_pos g2 = gz_pos g1 + n)
      by (unfold g2, GzGetsM.gz_x_consume; cbn; apply s64_id; unfold GzGrowS.GZ_B2 in HV1; lia).
    assert (ES : gz_skip g2 = gz_skip g1) by reflexivity.
    assert (EH : gz_have g2 = gz_have g1 - n) by reflexivity.
    assert (RE2 : GzReadRun.gz_rhinvE g2).
    { unfold g2, GzGetsM.gz_x_consume. apply rhinvE_setx; [exact RE1 | lia |]. intros P. destruct (HN1 ltac:(lia)). lia. }
    assert (WD2 : GzReadRun.gz_rdW g2) by exact WD1.
    destruct ((left - n =? 0) || b).
    - apply sret_inv in E3 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU. lia.
    - apply (IH (left - n) (acc ++ firstn (Z.to_nat n) ch) g2 s1 r gh' P0 RE2 WD2 SW1);
        [unfold GzBoundS.gz_lowU; lia | lia | lia | exact P2 | exact E3]. }
  destruct (GzGetsM.eol_index ch 0) as [i|] eqn:EOL; cbv beta iota in E2.
  - pose proof (eol_index_range ch 0 i EOL) as RI. apply (ST (i + 1) true); [lia | exact E2].
  - apply (ST n0 false); [unfold n0; lia | exact E2].
Qed.
Lemma gzgets_grow : GzGrowS.gzgets_grow_stmt.
Proof.
  intros g f sf len gh a gh' EN B LN SW E. unfold GzGetsM.gzgets_m in E.
  destruct (len <? 1) eqn:LT1. { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply Z.ltb_ge in LT1.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD.
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply negb_false_iff, Z.eqb_eq in MD. destruct (rdW_of_entry g MD EN) as [RE WD].
  pose proof (rhinv_parts g (proj1 RE)) as (HA & _ & HS). pose proof (rhinv_have g (proj1 RE)) as HV.
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)).
  { apply sret_inv in E as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  apply sbind_inv in E as (g0 & s0 & E1 & E2).
  destruct (again_clear_inv g gh g0 s0 RE WD SW E1) as (RE0 & WD0 & (Q0 & S0) & H0 & SW0).
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  apply sbind_inv in E2 as ([rs g1] & s1 & E3 & E4). cbv beta iota zeta in E4.
  assert (K : GzBoundS.gz_lowU g1 /\ gz_pos g1 + gz_skip g1 <= gz_pos g + gz_skip g /\ gz_have g1 <= GzGrowS.GZ_B2
              /\ GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1)).
  { destruct (negb (gz_skip g0 =? 0)).
    - destruct (skip_loop_grow f sf g0 s0 (rs, g1) s1 _ RE0 WD0 SW0 ltac:(unfold GzBoundS.gz_lowU; lia) (Z.le_refl _)
                  ltac:(lia) E3) as (L1 & PS1 & HV1 & RE1 & WD1 & SW1).
      cbn [snd] in *. split; [exact L1 | split; [lia | split; [exact HV1 | split; [exact RE1 | split; [exact WD1 | exact SW1]]]]].
    - apply sret_inv in E3 as (EQ & ->). injection EQ as _ ->.
      split; [unfold GzBoundS.gz_lowU; lia | split; [lia | split; [lia | split; [exact RE0 | split; [exact WD0 | exact SW0]]]]]. }
  destruct K as (L1 & PS1 & HV1 & RE1 & WD1 & SW1). unfold GzBoundS.gz_lowU in L1. intros _.
  destruct (rs =? -1).
  { apply sret_inv in E4 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia. }
  apply sbind_inv in E4 as ([bytes g2] & s2 & E5 & E6). cbv beta iota in E6.
  assert (K2 : GzBoundS.gz_lowU g2 /\ gz_pos g2 + gz_skip g2 <= gz_pos g + gz_skip g + len /\ gz_have g2 <= GzGrowS.GZ_B2).
  { destruct (len - 1 =? 0).
    - apply sret_inv in E5 as (EQ & _). injection EQ as _ ->. split; [unfold GzBoundS.gz_lowU; lia | lia].
    - destruct (gets_loop_grow f (Z.to_nat (len - 1)) (len - 1) [] g1 s1 (bytes, g2) s2 (gz_pos g1 + gz_skip g1 + (len - 1))
                  RE1 WD1 SW1 ltac:(unfold GzBoundS.gz_lowU; lia) ltac:(lia) ltac:(lia) ltac:(lia) E5) as (L2 & PS2 & HV2).
      cbn [snd] in *. split; [exact L2 | lia]. }
  destruct K2 as (L2 & PS2 & HV2). unfold GzBoundS.gz_lowU in L2.
  destruct ((length bytes =? 0)%nat && (1 <? len)); apply sret_inv in E6 as (-> & _); cbn [snd];
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum; lia.
Qed.

 
Lemma opened_zero : forall self pblk path gm fd st,
  GzBoundS.gz_lowU (gz_opened self pblk path gm fd st) /\ GzBoundS.gz_sum (gz_opened self pblk path gm fd st) = 0.
Proof. intros. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, gz_opened. cbn. lia. Qed.
Lemma open_post : forall G (hk : ZHooksS.gzhooks G) path fd mode,
  post (fun o => forall g', o = Some g' -> GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' = 0) (GzOpenM.gz_open_m hk path fd mode).
Proof.
  intros G hk path fd mode.
  assert (TL : forall self pblk gm fd',
            post (fun o => forall g', o = Some g' -> GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' = 0)
              (GzOpenM.gz_open_tail hk self pblk path gm fd')).
  { intros self pblk gm fd'. unfold GzOpenM.gz_open_tail.
    dif; [pb_true; intros _ _; apply post_ret; intros g' E; injection E as <-; apply opened_zero|].
    dif; [pb_true; intros st _; apply post_ret; intros g' E; injection E as <-; apply opened_zero|].
    apply post_ret; intros g' E; injection E as <-; apply opened_zero. }
  unfold GzOpenM.gz_open_m. pb_true. intros r _.
  destruct r as [[self x]|]; [| apply post_ret; intros g' E; discriminate E].
  destruct (gz_mode_of mode) as [gm|]; [| pb_true; intros _ _; apply post_ret; intros g' E; discriminate E].
  pb_true. intros r2 _. destruct r2 as [[pblk y]|]; [| pb_true; intros _ _; apply post_ret; intros g' E; discriminate E].
  dif.
  - pb_true. intros fd' _. dif; [| apply TL].
    pb_true. intros _ _. pb_true. intros _ _. apply post_ret; intros g' E; discriminate E.
  - pb_true. intros _ _. apply TL.
Qed.
Lemma gzopen_new : GzGrowS.gzopen_new_stmt.
Proof. intros path mode gh g' gh' E. exact (open_post _ _ path (-1) mode gh (Some g') gh' E g' eq_refl). Qed.
Lemma gzdopen_new : GzGrowS.gzdopen_new_stmt.
Proof.
  intros fd mode gh g' gh' E. unfold GzDopenM.gzdopen_m in E.
  destruct (fd <? 0); [apply sret_inv in E as (E0 & _); discriminate E0|].
  apply sbind_inv in E as (r & s1 & _ & E2). destruct r as [[pb z]|]; [| apply sret_inv in E2 as (E0 & _); discriminate E0].
  apply sbind_inv in E2 as (o & s2 & E3 & E4). apply sbind_inv in E4 as (u & s3 & _ & E5).
  apply sret_inv in E5 as (EO & _). subst o.
  exact (open_post _ _ _ fd mode s1 (Some g') s2 E3 g' eq_refl).
Qed.



Ltac dife := match goal with |- context [if ?c then _ else _] => let E := fresh "DI" in destruct c eqn:E end.
Ltac zbools := repeat match goal with
  | H : (_ >? _) = true |- _ => apply Z.gtb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.
Lemma plan_eq : forall g offset whence,
  - 2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g -> gz_pos g + gz_skip g <= 2 ^ 62 -> 0 <= gz_have g <= 2 ^ 32 ->
  - 2 ^ 63 <= offset < 2 ^ 63 ->
  GzSeekM.gzseek64_plan g offset whence = GzSeekM.gzseek64_plan_z g offset whence.
Proof.
  intros g offset whence Hp Hk Hpk Hh Ho. unfold GzSeekM.gzseek64_plan, GzSeekM.gzseek64_plan_z. cbv zeta.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [reflexivity|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR))); [reflexivity|].
  destruct (negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR))); [reflexivity|].
  assert (HX : 0 <= (if gz_past g =? 0 then gz_skip g else 0) <= gz_skip g) by (destruct (gz_past g =? 0); lia).
  rewrite (s64_id (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0))) by lia.
  set (P0 := if whence =? SysState.SEEK_SET then 0 else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)).
  assert (HP0 : - 2 ^ 32 <= P0 <= 2 ^ 62) by (unfold P0; destruct (whence =? SysState.SEEK_SET); lia).
  rewrite (s64_id (- P0)) by lia.
  destruct ((0 <? P0) && (GzSeekM.GZ_OFF_MAX - P0 <? offset)) eqn:G1; [reflexivity|].
  destruct (offset <? - P0) eqn:G2; [reflexivity|].
  assert (HPO : 0 <= P0 + offset <= GzSeekM.GZ_OFF_MAX).
  { zbools. apply andb_false_iff in G1. unfold GzSeekM.GZ_OFF_MAX in *. destruct G1 as [G1|G1]; zbools; lia. }
  rewrite (s64_id (P0 + offset)) by (unfold GzSeekM.GZ_OFF_MAX in HPO; lia).
  destruct ((gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + gz_pos g <? P0 + offset)) eqn:G3; [reflexivity|].
  assert (HD : P0 + offset - gz_pos g <= GzSeekM.GZ_OFF_MAX).
  { apply andb_false_iff in G3. unfold GzSeekM.GZ_OFF_MAX in *. destruct G3 as [G3|G3]; zbools; lia. }
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)); [|reflexivity].
  unfold GzSeekM.GZ_OFF_MAX in HD, HPO.
  rewrite (s64_id (gz_pos g + gz_have g)) by lia.
  rewrite (s64_id (P0 + offset - (gz_pos g + gz_have g))) by lia. reflexivity.
Qed.
Lemma plan_z_facts : forall g offset whence p,
  - 2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g -> gz_pos g + gz_skip g <= 2 ^ 62 -> - 2 ^ 63 <= offset < 2 ^ 63 ->
  GzSeekM.gzseek64_plan_z g offset whence = p -> p <> GzSeekM.SkRefuse ->
  exists P0, (P0 = 0 \/ P0 = gz_pos g + gz_skip g \/ P0 = gz_pos g) /\ 0 <= P0 + offset <= GzSeekM.GZ_OFF_MAX
    /\ P0 + offset - gz_pos g <= GzSeekM.GZ_OFF_MAX
    /\ (p = GzSeekM.SkCopy (P0 + offset - (gz_pos g + gz_have g)) (P0 + offset) /\ gz_mode g = GZ_READ
        \/ p = GzSeekM.SkBack (P0 + offset) /\ P0 + offset < gz_pos g /\ gz_mode g = GZ_READ
        \/ p = GzSeekM.SkTail (P0 + offset) /\ gz_pos g <= P0 + offset).
Proof.
  intros g offset whence p Hp Hk Hpk Ho E NR. unfold GzSeekM.gzseek64_plan_z in E. cbv zeta in E.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [subst p; contradiction|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR))); [subst p; contradiction|].
  destruct (negb ((whence =? SysState.SEEK_SET) || (whence =? SysState.SEEK_CUR))); [subst p; contradiction|].
  set (P0 := if whence =? SysState.SEEK_SET then 0 else gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)) in E.
  assert (HP : P0 = 0 \/ P0 = gz_pos g + gz_skip g \/ P0 = gz_pos g).
  { unfold P0. destruct (whence =? SysState.SEEK_SET); [left; reflexivity|].
    destruct (gz_past g =? 0); [right; left; reflexivity | right; right; lia]. }
  assert (HP0 : - 2 ^ 32 <= P0 <= 2 ^ 62) by (destruct HP as [-> | [-> | ->]]; lia).
  exists P0. split; [exact HP|].
  destruct ((0 <? P0) && (GzSeekM.GZ_OFF_MAX - P0 <? offset)) eqn:G1; [subst p; contradiction|].
  destruct (offset <? - P0) eqn:G2; [subst p; contradiction|].
  destruct ((gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + gz_pos g <? P0 + offset)) eqn:G3; [subst p; contradiction|].
  assert (HPO : 0 <= P0 + offset <= GzSeekM.GZ_OFF_MAX).
  { zbools. apply andb_false_iff in G1. unfold GzSeekM.GZ_OFF_MAX in *. destruct G1 as [G1|G1]; zbools; lia. }
  assert (HD : P0 + offset - gz_pos g <= GzSeekM.GZ_OFF_MAX).
  { apply andb_false_iff in G3. unfold GzSeekM.GZ_OFF_MAX in *. destruct G3 as [G3|G3]; zbools; lia. }
  split; [exact HPO | split; [exact HD|]].
  destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:CC.
  { left. apply andb_true_iff in CC as (C1 & _). apply Z.eqb_eq in C1. split; [symmetry; exact E | exact C1]. }
  destruct (P0 + offset <? gz_pos g) eqn:LT.
  - destruct (gz_mode g =? GZ_READ) eqn:MR; [| subst p; contradiction].
    right; left. zbools. split; [symmetry; exact E | split; [exact LT | exact MR]].
  - right; right. zbools. split; [symmetry; exact E | exact LT].
Qed.
Lemma gzseek64_grow : GzGrowS.gzseek64_grow_stmt.
Proof.
  intros g offset whence gh a gh' EN B WH Ho E.
  destruct EN as (C & W). pose proof C as (_ & MD & _ & _).
  assert (HV : 0 <= gz_have g <= GzGrowS.GZ_B2).
  { destruct MD as [[RD RH] | [WR _]]; [exact (rhinv_have g RH) | rewrite (WH WR); unfold GzGrowS.GZ_B2; lia]. }
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  unfold GzGrowS.GZ_B2 in HV.
  assert (PE : GzSeekM.gzseek64_plan g offset whence = GzSeekM.gzseek64_plan_z g offset whence) by (apply plan_eq; lia).
  unfold GzGrowS.gzseek_bound. unfold GzSeekM.gzseek64_m in E. rewrite PE in E |- *.
  destruct (GzSeekM.gzseek64_plan_z g offset whence) as [|disp pos|pos|pos] eqn:PZ.
  { apply sret_inv in E as (-> & _). apply grow_refl. lia. }
  all: destruct (plan_z_facts g offset whence _ ltac:(lia) ltac:(lia) ltac:(lia) Ho PZ ltac:(discriminate))
         as (P0 & HP & HPO & HD & CS); unfold GzSeekM.GZ_OFF_MAX in HPO, HD.
  -  
    destruct CS as [(EQ & RD) | [(EQ & _) | (EQ & _)]]; try discriminate EQ. injection EQ as -> ->.
    apply sbind_inv in E as (r & s1 & _ & E2). destruct (r =? -1).
    + apply sret_inv in E2 as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia.
    + apply sbind_inv in E2 as (u & s2 & _ & E3). apply sret_inv in E3 as (-> & _). cbn [snd].
      intros _. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzSeekM.gz_seek_copy, GzGrowS.GZ_B2. cbn.
      destruct HP as [-> | [-> | ->]]; lia.
  -  
    destruct CS as [(EQ & _) | [(EQ & LT & RD) | (EQ & _)]]; try discriminate EQ. injection EQ as ->.
    apply sbind_inv in E as ([rr g1] & s1 & E1 & E2). cbv beta iota in E2.
    destruct (rr =? -1) eqn:RR.
    + apply sret_inv in E2 as (-> & _). cbn [snd]. intros L0.
      destruct (gzrewind_grow g gh (rr, g1) s1 (conj C W) E1 L0) as (L1 & S1). cbn [snd] in L1, S1.
      split; [exact L1 | unfold GzGrowS.GZ_B2; lia].
    + unfold GzSeekM.gzrewind_m in E1.
      assert (G1 : g1 = gz_reset_m g).
      { destruct (GzSeekM.gzrewind_ok g); [| apply sret_inv in E1 as (EQ & _); injection EQ as ER _; subst rr; discriminate RR].
        apply sbind_inv in E1 as (r & s0 & _ & E3). destruct (r =? -1).
        - apply sret_inv in E3 as (EQ & _). injection EQ as ER _. subst rr. discriminate RR.
        - apply sbind_inv in E3 as (u & s4 & _ & E4). apply sret_inv in E4 as (EQ & _). injection EQ as _ EG.
          exact EG. }
      subst g1. apply sret_inv in E2 as (-> & _).
      pose proof (GzSeekM.gz_reset_m_pos_have g) as (RP & RH0).
      rewrite (GzSeekM.gz_seek_tail_nowrap (gz_reset_m g) (P0 + offset)) by (unfold GzSeekM.GZ_OFF_MAX; lia).
      unfold GzSeekM.gz_seek_tail_z. intros _.
      destruct (gz_mode (gz_reset_m g) =? GZ_READ);
        unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzSeekM.gz_seek_skip, GzGrowS.GZ_B2; cbn [snd];
        cbn [gz_pos gz_skip gz_have gz_set_skip gz_set_pos gz_set_next gz_set_have]; rewrite ?RP, ?RH0;
        repeat dife; zbools; destruct HP as [-> | [-> | ->]]; lia.
  -  
    destruct CS as [(EQ & _) | [(EQ & _) | (EQ & GE)]]; try discriminate EQ. injection EQ as ->.
    apply sret_inv in E as (-> & _).
    rewrite (GzSeekM.gz_seek_tail_nowrap g (P0 + offset)) by (unfold GzSeekM.GZ_OFF_MAX; lia).
    unfold GzSeekM.gz_seek_tail_z. intros _.
    destruct (gz_mode g =? GZ_READ) eqn:MR.
    + unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzSeekM.gz_seek_skip, GzGrowS.GZ_B2; cbn [snd];
        cbn [gz_pos gz_skip gz_have gz_set_skip gz_set_pos gz_set_next gz_set_have].
      repeat dife; zbools; destruct HP as [-> | [-> | ->]]; lia.
    + assert (H0 : gz_have g = 0).
      { apply WH. destruct MD as [[RD _] | [WR _]]; [rewrite RD in MR; discriminate MR | exact WR]. }
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzSeekM.gz_seek_skip, GzGrowS.GZ_B2; cbn [snd];
        cbn [gz_pos gz_skip gz_have gz_set_skip gz_set_pos gz_set_next gz_set_have].
      destruct HP as [-> | [-> | ->]]; lia.
Qed.



Lemma runLd_res : forall {A} (n : A -> Z) j (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R gh a gh',
  GzRunFacts.gz_runLd n j ZHooksD.G0 m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh') /\ exists kept, R a kept.
Proof.
  intros A n j m own R gh a gh' H SW E.
  destruct (H gh SW) as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & SW0 & R0).
  rewrite E in E0. injection E0 as <- <-. split; [exact SW0 | exists (GzRunS.gz_kept own es); exact R0].
Qed.
Lemma params_step_frame : forall g lv st,
  gz_pos (GzSetparamsM.params_step g lv st) = gz_pos g /\ gz_skip (GzSetparamsM.params_step g lv st) = gz_skip g
  /\ gz_have (GzSetparamsM.params_step g lv st) = gz_have g.
Proof.
  intros g lv st. unfold GzSetparamsM.params_step.
  destruct (gz_strm g) as [|z d|z s]; [repeat split; reflexivity | | repeat split; reflexivity].
  destruct (DeflateGz.deflateParams_pm _ d _ lv st) as [d' zr]. cbn. repeat split; reflexivity.
Qed.
Lemma wokw_errOK : forall g, GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (gz_set_errmsg ZIface.Z_OK GzNoMsg g).
Proof. intros g [W (X1 & X2 & X3)]. split; [exact W|]. split; [intros _; reflexivity|]. split; [exact X2 | exact X3]. Qed.
Lemma gzsetparams_grow : GzGrowS.gzsetparams_grow_stmt.
Proof.
  intros g level strategy gh a gh' EN B WH SW E. unfold GzSetparamsM.gzsetparams_m in E.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? ZIface.Z_OK) && (gz_again g =? 0))
            || negb (gz_direct g =? 0)) eqn:RF.
  { apply sret_inv in E as (-> & _). apply grow_refl. lia. }
  apply orb_false_iff in RF as (RF & _). apply orb_false_iff in RF as (MW & _). apply negb_false_iff, Z.eqb_eq in MW.
  destruct EN as ((_ & [[RD _] | [_ WK]] & _ & _) & _); [rewrite RD in MW; discriminate MW|].
  pose proof (WH MW) as H0.
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  apply sbind_inv in E as (g0 & s0 & E1 & E2).
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys s0)) by exact (error_h_sys _ _ _ gh g0 s0 SW E1).
  assert (G0 : g0 = gz_set_errmsg ZIface.Z_OK GzNoMsg g).
  { unfold GzErrorS.gz_error_h in E1. apply sbind_inv in E1 as (u & s1 & _ & E3). apply sret_inv in E3 as (EQ & _).
    rewrite EQ. reflexivity. }
  subst g0.
  pose proof (wokw_errOK g WK) as WK0.
  set (g0 := gz_set_errmsg ZIface.Z_OK GzNoMsg g) in *.
  assert (P0 : gz_pos g0 = gz_pos g /\ gz_skip g0 = gz_skip g /\ gz_have g0 = gz_have g) by (repeat split; reflexivity).
  destruct P0 as (Q0 & S0 & HH0).
  intros _.
  destruct ((level =? gz_level g0) && (strategy =? gz_strategy g0)).
  { apply sret_inv in E2 as (-> & _). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. lia. }
  apply sbind_inv in E2 as ([r1 g1] & s1 & E3 & E4). cbv beta iota in E4.
  assert (K1 : GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= gz_pos g + gz_skip g + gz_have g
               /\ GzWriteRun.gz_wokw g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1)).
  { destruct (gz_skip g0 =? 0) eqn:SK.
    - apply sret_inv in E3 as (EQ & ->). injection EQ as _ ->.
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. split; [lia | split; [lia | split; [exact WK0 | exact SW0]]].
    - apply Z.eqb_neq in SK.
      assert (BU0 : GzBoundS.gz_bndU g0)
        by (unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND; lia).
      assert (U32 : gz_u32 (gz_have g0)) by (unfold gz_u32; lia).
      assert (SKP : 0 < gz_skip g0) by lia.
      destruct (runLd_res _ _ _ _ _ s0 _ s1 (GzCompRunPf.gz_zero_run_fine_b g0 WK0 SKP BU0 U32) SW0 E3)
        as (SW1 & kept & ((WK1 & _) & LW & SM)).
      cbn [snd] in WK1, LW, SM.
      assert (LW0 : GzBoundS.gz_lowU g0) by (unfold GzBoundS.gz_lowU; lia).
      split; [exact (LW LW0) | split; [unfold GzBoundS.gz_sum in SM |- *; lia | split; [exact WK1 | exact SW1]]]. }
  destruct K1 as (L1 & S1 & WK1 & SW1).
  destruct (r1 =? -1).
  { apply sret_inv in E4 as (-> & _). cbn [snd]. split; [exact L1 | unfold GzBoundS.gz_sum in *; lia]. }
  apply sbind_inv in E4 as ([r2 g2] & s2 & E5 & E6). cbv beta iota in E6.
  assert (K2 : GzBoundS.gz_lowU g2 /\ GzBoundS.gz_sum g2 <= gz_pos g + gz_skip g + gz_have g).
  { destruct (gz_size g1 =? 0).
    - apply sret_inv in E5 as (EQ & _). injection EQ as _ ->. split; [exact L1 | exact S1].
    - destruct (gz_avail_in g1 =? 0).
      + apply sret_inv in E5 as (EQ & _). injection EQ as _ ->.
        destruct (params_step_frame g1 level strategy) as (PP & PS & PH).
        unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite PP, PS, PH. split; [exact L1 | exact S1].
      + apply sbind_inv in E5 as ([r3 g3] & s3 & E7 & E8). cbv beta iota in E8.
        apply sret_inv in E8 as (EQ & _). injection EQ as _ EG.
        destruct (runL_res _ _ _ _ _ s1 _ s3
                    (GzCompRunPf.gz_comp_run_L_b g1 ZIface.Z_BLOCK WK1 ltac:(unfold ZIface.Z_BLOCK; lia)) SW1 E7)
          as (_ & kept & (_ & LW & SM)).
        cbn [snd] in LW, SM. pose proof (LW L1) as L3.
        destruct (r3 =? -1); subst g2.
        * split; [exact L3 | unfold GzBoundS.gz_sum in *; lia].
        * destruct (params_step_frame g3 level strategy) as (PP & PS & PH).
          unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite PP, PS, PH. split; [exact L3 | lia]. }
  destruct K2 as (L2 & S2).
  destruct (r2 =? -1); apply sret_inv in E6 as (-> & _); cbn [snd];
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *; cbn; lia.
Qed.



Lemma gzdirect_grow : GzGrowS.gzdirect_grow_stmt.
Proof.
  intros g gh r gh' EN B SW E. unfold GzqM.gzdirect_hm in E.
  apply sbind_inv in E as (g1 & s1 & E1 & E2). apply sret_inv in E2 as (-> & _). cbn [snd].
  destruct B as (L & BB). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in L, BB.
  destruct (GzqS.gzdirect_looks g) eqn:LK0.
  2: { apply sret_inv in E1 as (-> & _). apply grow_refl. unfold GzGrowS.GZ_B2. lia. }
  unfold GzqS.gzdirect_looks in LK0. apply andb_true_iff in LK0 as (LK0 & HZ). apply andb_true_iff in LK0 as (RD & _).
  apply Z.eqb_eq in RD, HZ.
  destruct (rdW_of_entry g RD EN) as [RE WD].
  assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
  apply sbind_inv in E1 as ([rc g0] & s0 & E3 & E4). apply sret_inv in E4 as (-> & _). cbn [snd].
  destruct (runL_res _ _ _ _ _ gh (rc, g0) s0 (GzReadRunPd.gz_look_runW g RI WD) SW E3) as (_ & kept & (RE0 & _ & _) & _).
  pose proof (look_FR _ _ g gh (rc, g0) s0 E3) as (Q0 & S0). cbn [snd] in RE0, Q0, S0.
  pose proof (rhinv_have g0 (proj1 RE0)) as HV0. pose proof (rhinv_parts g0 (proj1 RE0)) as (HA0 & _ & HS0).
  unfold GzReadM.gz_skip_have_m. cbv zeta.
  assert (EP : SysState.s64 (gz_pos g0 + Z.min (gz_have g0) (gz_skip g0)) = gz_pos g0 + Z.min (gz_have g0) (gz_skip g0))
    by (apply s64_id; unfold GzGrowS.GZ_B2 in HV0; lia).
  intros _. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum. cbn [GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next
    gz_set_have gz_pos gz_skip gz_have]. rewrite EP. unfold GzGrowS.GZ_B2 in *. lia.
Qed.
