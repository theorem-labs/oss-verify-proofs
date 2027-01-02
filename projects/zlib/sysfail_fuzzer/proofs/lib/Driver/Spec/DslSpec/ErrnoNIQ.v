(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzqS GzqM GzSeekM GzBufferS SysState StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpenM GzDopenM GzSetparamsM GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ErrnoNIR ErrnoNIW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 ZArmsGenS ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS ArmsGz4951S ArmsGzqS.
From Stdlib Require Import ZArith NArith List Bool.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation gnst := ErrnoNIPrim.gnst.

 
 
 
Local Ltac gsplit := repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c end
                                   | match goal with |- context [match ?x with _ => _ end] => destruct x end ]; cbn).

Lemma gnst_error_m : forall g e m a, gnst g -> gnst (gz_error_m g e m a).
Proof.
  intros g e m a N. unfold gz_error_m.
  destruct m as [s|]; [destruct (e =? Z_MEM_ERROR); [exact N | destruct a; exact N] | exact N].
Qed.

 
Lemma gnst_reset_m : forall g, gnst (gz_reset_m g).
Proof. intros g. unfold ErrnoNIPrim.gnst. intros _. reflexivity. Qed.

Lemma gnst_seek_copy : forall g pos, gnst g -> gnst (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos N. exact N. Qed.

Lemma gnst_seek_tail : forall g pos, gnst g -> gnst (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intros g pos N. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); exact N. Qed.

Lemma gnst_clearerr_eof : forall g, gnst g -> gnst (GzqS.gz_clearerr_eof g).
Proof. intros g N. unfold GzqS.gz_clearerr_eof. destruct (gz_mode g =? GZ_READ); exact N. Qed.

Lemma gnst_buffer : forall g sz, gnst g -> gnst (snd (GzBufferS.gzbuffer_m g sz)).
Proof. intros g sz N. unfold GzBufferS.gzbuffer_m. cbv zeta. destruct (_ =? 0); exact N. Qed.

Lemma gnst_skip_have : forall g, gz_again g = 0 -> gnst (GzReadM.gz_skip_have_m g).
Proof. intros g A. unfold ErrnoNIPrim.gnst, GzReadM.gz_skip_have_m. cbn. gsplit; intros _; exact A. Qed.

 
 
 
Local Ltac sret_ok := apply ErrnoNIKit.sm_rel2_ret;
  first [ exact (fun H => H) | intros [HP HN]; split; [exact HP | cbn; first [exact HN | auto]] ].

Section HookFacts.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).

  Lemma sq_free : forall (P : Prop) b,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_free hk b) (ZHooksS.gh_free hk b).
  Proof. intros P b. exact (ErrnoNIKit.sm_rel2_tramp_free P b). Qed.

  Lemma sq_lseek : forall (P : Prop) fd off wh,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_lseek hk fd off wh) (ZHooksS.gh_lseek hk fd off wh).
  Proof. intros P fd off wh. exact (ErrnoNIKit.sm_rel2_sys_step P _ (ErrnoNIKit.sys_blind_lseek fd off wh)). Qed.

  Lemma sq_open : forall (P : Prop) path fl md,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_open hk path fl md) (ZHooksS.gh_open hk path fl md).
  Proof. intros P path fl md. exact (ErrnoNIKit.sm_rel2_sys_step P _ (ErrnoNIKit.sys_blind_open fl)). Qed.

  Lemma sq_fcntl : forall (P : Prop) fd cmd arg,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (ZHooksS.gh_fcntl hk fd cmd arg) (ZHooksS.gh_fcntl hk fd cmd arg).
  Proof. intros P fd cmd arg. exact (ErrnoNIKit.sm_rel2_sys_step P _ (ErrnoNIKit.sys_blind_fcntl fd cmd arg)). Qed.

  Lemma sq_msg_free : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (GzErrorS.gz_msg_free_h hk g) (GzErrorS.gz_msg_free_h hk g).
  Proof.
    intros P g. unfold GzErrorS.gz_msg_free_h.
    destruct (gz_msg_freed g); [apply sq_free | apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)].
  Qed.

   
  Lemma sq_error_h : forall (P : Prop) g err msg,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun g' => P /\ gnst g')
      (GzErrorS.gz_error_h hk g err msg) (GzErrorS.gz_error_h hk g err msg).
  Proof.
    intros P g err msg. unfold GzErrorS.gz_error_h.
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => P /\ gnst g)); [apply sq_msg_free|].
    intros u. destruct msg as [s|].
    - destruct (err =? Z_MEM_ERROR).
      + apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_error_m _ _ _ _ HN)).
      + eapply ErrnoNIKit.sm_rel2_bind; [exact (ErrnoNIKit.sm_rel2_tramp_alloc garb _ _)|]. intros r.
        apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_error_m _ _ _ _ HN)).
    - apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_error_m _ _ _ _ HN)).
  Qed.

   
  Lemma sq_rewind : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r)) (GzSeekM.gzrewind_m hk g) (GzSeekM.gzrewind_m hk g).
  Proof.
    intros P g. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g); [|sret_ok].
    eapply ErrnoNIKit.sm_rel2_bind; [apply sq_lseek|]. intros r. destruct (r =? -1); [sret_ok|].
    eapply ErrnoNIKit.sm_rel2_bind; [apply sq_msg_free|]. intros u.
    apply ErrnoNIKit.sm_rel2_ret. intros [HP _]. exact (conj HP (gnst_reset_m _)).
  Qed.

   
  Lemma sq_seek : forall (P : Prop) g off wh,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r)) (GzSeekM.gzseek_m hk g off wh)
      (GzSeekM.gzseek_m hk g off wh).
  Proof.
    intros P g off wh. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
    destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
    - sret_ok.
    - eapply ErrnoNIKit.sm_rel2_bind; [apply sq_lseek|]. intros r. destruct (r =? -1); [sret_ok|].
      eapply ErrnoNIKit.sm_rel2_bind; [apply sq_msg_free|]. intros u.
      apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_seek_copy _ _ HN)).
    - eapply ErrnoNIKit.sm_rel2_bind; [apply sq_rewind|]. intros [rr g1]. cbv beta iota.
      destruct (rr =? -1); [sret_ok|].
      apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_seek_tail _ _ HN)).
    - apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP (gnst_seek_tail _ _ HN)).
  Qed.

   
  Lemma sq_offset : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 P (fun _ => P)
      (ZIface.sbind (ZHooksS.gh_lseek hk (gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
      (ZIface.sbind (ZHooksS.gh_lseek hk (gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o))).
  Proof.
    intros P g. eapply ErrnoNIKit.sm_rel2_bind; [apply sq_lseek|]. intros o.
    apply ErrnoNIKit.sm_rel2_ret. exact (fun H => H).
  Qed.

   
  Lemma sq_clearerr : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun g' => P /\ gnst g') (GzqM.gzclearerr_hm hk g) (GzqM.gzclearerr_hm hk g).
  Proof.
    intros P g. unfold GzqM.gzclearerr_hm. destruct (GzqS.gz_valid g); [|sret_ok].
    eapply ErrnoNIKit.sm_rel2_mono; [apply sq_error_h | | exact (fun _ H => H)].
    intros [HP HN]. exact (conj HP (gnst_clearerr_eof _ HN)).
  Qed.

   
  Lemma sq_direct : forall (P : Prop) g,
    ErrnoNIKit.sm_rel2 (P /\ gnst g) (fun r => P /\ gnst (snd r)) (GzqM.gzdirect_hm hk g) (GzqM.gzdirect_hm hk g).
  Proof.
    intros P g. unfold GzqM.gzdirect_hm.
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun g1 => P /\ gnst g1)).
    - destruct (GzqS.gzdirect_looks g) eqn:L; [|sret_ok].
      eapply ErrnoNIKit.sm_rel2_bind.
      + eapply ErrnoNIKit.sm_rel2_mono; [exact (ErrnoNIR.sr_look garb StrError.strerror_m P g)| |exact (fun _ H => H)].
        intros [HP HN]. split; [exact HP|]. unfold ErrnoNIR.ag0. apply HN.
        unfold GzqS.gzdirect_looks in L. apply andb_prop in L. destruct L as [L _]. apply andb_prop in L.
        destruct L as [L _]. apply Z.eqb_eq in L. exact L.
      + intros rg. apply ErrnoNIKit.sm_rel2_ret. intros [HP HA]. exact (conj HP (gnst_skip_have _ HA)).
    - intros g1. apply ErrnoNIKit.sm_rel2_ret. intros [HP HN]. exact (conj HP HN).
  Qed.
   
  Definition rok (r : option gzst) : Prop := forall g, r = Some g -> gnst g.

  Lemma gnst_opened : forall self pblk path gm fd st, gnst (gz_opened self pblk path gm fd st).
  Proof. intros. unfold ErrnoNIPrim.gnst. intros _. reflexivity. Qed.

  Local Ltac ostep := first
    [ apply ErrnoNIKit.sm_rel2_ret;
        first [ exact (fun H => H)
              | intros HP; split; [exact HP | intros g0 E0; first [discriminate E0 | injection E0 as <-; apply gnst_opened]] ]
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_malloc _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [exact (ErrnoNIKit.sm_rel2_tramp_alloc garb _ _) | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_free _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply sq_free | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_open _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply sq_open | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_lseek _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply sq_lseek | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_fcntl _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply sq_fcntl | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZIface.sret _) _) _ => progress cbn [ZIface.sbind ZIface.sret] end
    | match goal with |- context [if ?c then _ else _] => destruct c end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (match ?x with _ => _ end) _ => destruct x end
    | progress cbv beta iota zeta ].

  Lemma sq_fd_flags : forall (P : Prop) gm fd,
    ErrnoNIKit.sm_rel2 P (fun _ => P) (GzOpenM.gz_fd_flags hk gm fd) (GzOpenM.gz_fd_flags hk gm fd).
  Proof.
    intros P gm fd. unfold GzOpenM.gz_fd_flags.
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => P)); [repeat ostep | intros u; repeat ostep].
  Qed.

  Lemma sq_open_tail : forall (P : Prop) self pblk path gm fd,
    ErrnoNIKit.sm_rel2 P (fun r => P /\ rok r) (GzOpenM.gz_open_tail hk self pblk path gm fd)
      (GzOpenM.gz_open_tail hk self pblk path gm fd).
  Proof. intros P self pblk path gm fd. unfold GzOpenM.gz_open_tail. repeat ostep. Qed.

  Lemma sq_open_m : forall (P : Prop) path fd mode,
    ErrnoNIKit.sm_rel2 P (fun r => P /\ rok r) (GzOpenM.gz_open_m hk path fd mode) (GzOpenM.gz_open_m hk path fd mode).
  Proof.
    intros P path fd mode. unfold GzOpenM.gz_open_m.
    repeat first
      [ match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (GzOpenM.gz_fd_flags _ _ _) _) _ =>
          eapply ErrnoNIKit.sm_rel2_bind; [apply sq_fd_flags | intros ?] end
      | match goal with |- ErrnoNIKit.sm_rel2 _ _ (GzOpenM.gz_open_tail _ _ _ _ _ _) _ => apply sq_open_tail end
      | ostep ].
  Qed.

  Lemma sq_dopen : forall (P : Prop) fd mode,
    ErrnoNIKit.sm_rel2 P (fun r => P /\ rok r) (GzDopenM.gzdopen_m hk fd mode) (GzDopenM.gzdopen_m hk fd mode).
  Proof.
    intros P fd mode. unfold GzDopenM.gzdopen_m.
    repeat first
      [ match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (GzOpenM.gz_open_m _ _ _ _) _) _ =>
          eapply ErrnoNIKit.sm_rel2_bind; [apply sq_open_m | intros ?] end
      | ostep ].
  Qed.
End HookFacts.



Lemma gnst_params_step : forall g level strategy, gnst g -> gnst (GzSetparamsM.params_step g level strategy).
Proof.
  intros g level strategy N. unfold GzSetparamsM.params_step.
  destruct (gz_strm g); try exact N.
  match goal with |- context [DeflateGz.deflateParams_pm ?a ?b ?c ?d ?e] =>
    destruct (DeflateGz.deflateParams_pm a b c d e) end.
  exact N.
Qed.

Local Ltac dif := match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma sq_setparams : forall g level strategy,
  ErrnoNIKit.sm_rel2 (gnst g) (fun r => gnst (snd r))
    (GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (@GzErrorS.gz_error_h _ (ZHooksS.hooksS ZHooksD.G0))
       StrError.strerror_m g level strategy)
    (GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (@GzErrorS.gz_error_h _ (ZHooksS.hooksS ZHooksD.G0))
       StrError.strerror_m g level strategy).
Proof.
  intros g level strategy. unfold GzSetparamsM.gzsetparams_m.
  dif; [apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)|].
  eapply (ErrnoNIKit.sm_rel2_bind _ (fun g1 => gnst g1)).
  { eapply ErrnoNIKit.sm_rel2_mono;
      [eapply (sq_error_h ZHooksD.G0 True) | intros H; exact (conj I H) | intros ? [_ H]; exact H]. }
  intros g1. dif; [apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)|].
  eapply (ErrnoNIKit.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)|]. exact (ErrnoNIW.ew_zero _ g1 (fun H => H)). }
  intros [r1 g2]. cbv beta iota. dif; [apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)|].
  eapply (ErrnoNIKit.sm_rel2_bind _ (fun r => gnst (snd r))).
  { dif; [apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H)|].
    dif; [apply ErrnoNIKit.sm_rel2_ret; exact (gnst_params_step g2 level strategy)|].
    eapply (ErrnoNIKit.sm_rel2_bind _ (fun r => gnst (snd r))); [exact (ErrnoNIW.ew_comp_m _ g2 _ (fun H => H))|].
    intros [r2 g3]. cbv beta iota. apply ErrnoNIKit.sm_rel2_ret. intros H. cbn [snd] in H |- *.
    dif; [exact H | exact (gnst_params_step g3 level strategy H)]. }
  intros [r2 g4]. cbv beta iota. dif; apply ErrnoNIKit.sm_rel2_ret; exact (fun H => H).
Qed.

 
 
 
Local Ltac mret := apply ErrnoNIKit.md_rel2_ret;
  [ reflexivity | first [ exact (fun d H => H) | intros d [H _]; exact H | intros d [[H _] _]; exact H ] ].

Local Ltac mblind := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply ErrnoNIPrim.md_blind_rel2;
      [ first [ apply ErrnoNIPrim.md_blind_choice | apply ErrnoNIPrim.md_blind_u16 | apply ErrnoNIPrim.md_blind_znote
              | apply ErrnoNIPrim.md_blind_zreport | apply ErrnoNIPrim.md_blind_ret | apply ErrnoNIPrim.md_blind_hget_raw ]
      | first [ exact ErrnoNIKit.nst_slotp | apply ErrnoNIR.slotp_hl ] ]
  | intros ? ? <- ].

 
Local Ltac mhstore := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply ErrnoNIKit.md_rel2_mono;
      [ apply ErrnoNIPrim.md_rel2_hstore
      | let d := fresh "d" in let N := fresh "N" in let HG := fresh "HG" in let g0 := fresh "g0" in
        let E0 := fresh "E0" in
        intros d [[N _] HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

 
Local Ltac mlift L Post g e Ep := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply (ErrnoNIKit.zliftS_rel _ _ _ (gnst g) Post);
    [ apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)); cbv beta;
      eapply ErrnoNIKit.sm_rel2_mono;
        [ eapply L
        | let H := fresh "H" in intros H; exact (conj I H)
        | let H := fresh "H" in intros ? [_ H]; exact H ]
    | apply ErrnoNIR.slotp_hl
    | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (ErrnoNIPrim.nst_hlink d _ e g N (H _ e eq_refl) Ep) ]
  | intros rr ? <- ].

Local Ltac zsteps k := intros sc;
  unfold ErrnoNIKit.md_errno_ok, ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP;
  destruct (k <=? 26)%N eqn:E; [discriminate E|]; cbv beta iota.

 
Lemma md_gzq_handle :
  ErrnoNIKit.md_rel2 eq ErrnoNIKit.nst
    (fun h d => ErrnoNIKit.nst d /\ (forall slot n g, h = Some (slot, n, g) -> gnst g))
    (@ArmsGzqS.gzq_handle PState.PState ProgDeps.bptr) (@ArmsGzqS.gzq_handle PState.PState ProgDeps.bptr).
Proof.
  unfold ArmsGzqS.gzq_handle.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  destruct w as [[slot e]|]; cbv beta iota.
  - destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota.
    + destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota;
        apply ErrnoNIKit.md_rel2_ret; try reflexivity;
        intros d [N H]; (split; [exact N|]); intros s0 n0 g0 E0; try discriminate E0.
      injection E0 as <- <- <-. exact (ErrnoNIPrim.nst_hlink d slot e g N (H slot e eq_refl) Ep).
    + apply ErrnoNIKit.md_rel2_ret; [reflexivity|]. intros d [N _]. split; [exact N| intros ? ? ? E0; discriminate E0].
  - apply ErrnoNIKit.md_rel2_ret; [reflexivity|]. intros d [N _]. split; [exact N| intros ? ? ? E0; discriminate E0].
Qed.

 
Local Ltac mgzq := let h := fresh "h" in
  eapply ErrnoNIKit.md_rel2_bind; [exact md_gzq_handle | intros h ? <-];
  destruct h as [[[slot n] g]|]; cbv beta iota; [| mret];
  eapply ErrnoNIKit.md_rel2_mono with (P := fun d => ErrnoNIKit.nst d /\ gnst g);
  [ | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (conj N (H _ _ _ eq_refl)) | exact (fun _ _ H => H) | exact (fun _ _ H => H) ];
  apply ErrnoNIPrim.md_rel2_split; intros G.

Lemma ZSTEPS_errno_ok_52 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 52%N).
Proof. zsteps 52%N. unfold ArmsGzqS.op_gz_tell. mgzq. cbv zeta. mblind. mret. Qed.

Lemma ZSTEPS_errno_ok_54 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 54%N).
Proof. zsteps 54%N. unfold ArmsGzqS.op_gz_eof. mgzq. mblind. mret. Qed.

Lemma ZSTEPS_errno_ok_57 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 57%N).
Proof.
  zsteps 57%N. unfold ArmsGzqS.op_gz_error. mgzq. cbv zeta. mblind.
  destruct (GzqS.gz_msgstr g); mblind; mret.
Qed.

Lemma ZSTEPS_errno_ok_53 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 53%N).
Proof.
  zsteps 53%N. unfold ArmsGzqS.op_gz_offset. mgzq.
  eapply (ErrnoNIKit.md_rel2_bind eq eq ErrnoNIKit.nst (fun _ => ErrnoNIKit.nst)); [| intros ? ? <-].
  - destruct (GzqS.gz_valid g); [| mret].
    eapply ErrnoNIKit.md_rel2_mono;
      [ eapply (ErrnoNIKit.zliftS_rel _ _ _ True (fun _ => True)); [ | exact ErrnoNIKit.nst_slotp | exact (fun _ _ => I)]
      | exact (fun _ H => H) | exact (fun _ _ H => H) | intros ? ? [H _]; exact H ].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. apply sq_offset.
  - mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_56 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 56%N).
Proof.
  zsteps 56%N. unfold ArmsGzqS.op_gz_clearerr. mgzq.
  eapply ErrnoNIKit.md_rel2_bind.
  - eapply (ErrnoNIKit.zliftS_rel _ _ _ (gnst g) gnst); [ | exact ErrnoNIKit.nst_slotp | exact (fun _ _ => G)].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
    eapply ErrnoNIKit.sm_rel2_mono; [eapply (sq_clearerr _ True g) | intros H; exact (conj I H) | intros ? [_ H]; exact H].
  - intros g1 ? <-.
    eapply ErrnoNIKit.md_rel2_bind;
      [ eapply ErrnoNIKit.md_rel2_mono;
          [ apply ErrnoNIPrim.md_rel2_hstore
          | intros d [N HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
          | intros ? ? E0; exact E0 | intros ? ? H; exact H ]
      | intros ? ? <- ].
    mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_55 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 55%N).
Proof.
  zsteps 55%N. unfold ArmsGzqS.op_gz_direct. mgzq.
  eapply ErrnoNIKit.md_rel2_bind.
  - eapply (ErrnoNIKit.zliftS_rel _ _ _ (gnst g) (fun r => gnst (snd r)));
      [ | exact ErrnoNIKit.nst_slotp | exact (fun _ _ => G)].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
    eapply ErrnoNIKit.sm_rel2_mono; [eapply (sq_direct _ True g) | intros H; exact (conj I H) | intros ? [_ H]; exact H].
  - intros [r g1] ? <-. cbv beta iota.
    eapply ErrnoNIKit.md_rel2_bind;
      [ eapply ErrnoNIKit.md_rel2_mono;
          [ apply ErrnoNIPrim.md_rel2_hstore
          | intros d [N HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
          | intros ? ? E0; exact E0 | intros ? ? H; exact H ]
      | intros ? ? <- ].
    mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_51 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 51%N).
Proof.
  zsteps 51%N. unfold ArmsGz4951S.op_gz_rewind. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
  mlift sq_rewind (fun r : Z * gzst => gnst (snd r)) g e Ep.
  destruct rr as [r g1]. cbv beta iota.
  mhstore. mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_50 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 50%N).
Proof.
  zsteps 50%N. unfold ArmsGz4951S.op_gz_seek. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  do 3 mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
  mlift sq_seek (fun r : Z * gzst => gnst (snd r)) g e Ep.
  destruct rr as [r g1]. cbv beta iota.
  mhstore. mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_37 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 37%N).
Proof.
  zsteps 37%N. unfold GzCfgArmsS.op_gz_buffer. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
  match goal with |- context [GzBufferS.gzbuffer_m g ?sz] =>
    pose proof (fun N => gnst_buffer g sz N) as GB; destruct (GzBufferS.gzbuffer_m g sz) as [r g1] eqn:Eb end.
  cbv beta iota. cbn [snd] in GB.
  eapply ErrnoNIKit.md_rel2_bind.
  - eapply ErrnoNIKit.md_rel2_mono; [apply ErrnoNIPrim.md_rel2_seth | | exact (fun _ _ H => H) | exact (fun _ _ H => H)].
    intros d [N H]. split; [exact N|]. intros g0 E0. cbn in E0. injection E0 as <-.
    exact (GB (ErrnoNIPrim.nst_hlink d slot e g N (H slot e eq_refl) Ep)).
  - intros ? ? <-. mblind. mret.
Qed.

Lemma ZSTEPS_errno_ok_38 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 38%N).
Proof.
  zsteps 38%N. unfold GzCfgArmsS.op_gz_setparams. cbv beta zeta.
  eapply ErrnoNIKit.md_rel2_bind; [apply (ErrnoNIPrim.md_rel2_hget _ _ _ ErrnoNIKit.nst_slotp) | intros w ? <-].
  do 2 mblind.
  destruct w as [[slot e]|]; cbv beta iota; [|mret].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mret].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mret.
  eapply ErrnoNIKit.md_rel2_bind.
  - eapply (ErrnoNIKit.zliftS_rel _ _ _ (gnst g) (fun r : Z * gzst => gnst (snd r))).
    + apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. apply sq_setparams.
    + apply ErrnoNIR.slotp_hl.
    + intros d [N H]. exact (ErrnoNIPrim.nst_hlink d _ e g N (H _ e eq_refl) Ep).
  - intros [r g1] ? <-. cbv beta iota.
    eapply ErrnoNIKit.md_rel2_bind.
    + eapply ErrnoNIKit.md_rel2_mono; [apply ErrnoNIPrim.md_rel2_seth | | exact (fun _ _ H => H) | exact (fun _ _ H => H)].
      intros d [[N _] HG]. split; [exact N|]. intros g0 E0. cbn in E0. injection E0 as <-. exact HG.
    + intros ? ? <-. mblind. mret.
Qed.

 
 
 
 
Lemma md_blind_extras : forall k, ErrnoNIPrim.md_blind (@ZArmsD.gz_extrasD PState.PState ProgDeps.bptr k).
Proof.
  induction k as [|k IH]; cbn [ZArmsD.gz_extrasD]; [apply ErrnoNIPrim.md_blind_ret|].
  apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_choice|]. intros c.
  apply ErrnoNIPrim.md_blind_bind; [exact IH|]. intros t. apply ErrnoNIPrim.md_blind_ret.
Qed.

Lemma md_blind_modeD : ErrnoNIPrim.md_blind (@ZArmsD.gz_modeD PState.PState ProgDeps.bptr).
Proof.
  unfold ZArmsD.gz_modeD.
  apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_choice|]. intros b.
  apply ErrnoNIPrim.md_blind_bind; [apply ErrnoNIPrim.md_blind_choice|]. intros nx.
  apply ErrnoNIPrim.md_blind_bind; [apply md_blind_extras|]. intros xs. cbv zeta. apply ErrnoNIPrim.md_blind_ret.
Qed.

 
Lemma md_rel2_tget : forall {B : Type} (k : DslZlibS.zt -> DslMonad.MD PState.PState ProgDeps.bptr DslZlibS.zt DslZlibS.zobj B)
    (P : DState.dstate ProgDeps.bptr DslZlibS.zt DslZlibS.zobj -> Prop) (R : B -> DState.dstate ProgDeps.bptr DslZlibS.zt DslZlibS.zobj -> Prop),
  (forall t e, k (DslZlibS.zt_set_errno t e) = k t) -> (forall t, ErrnoNIKit.md_rel2 eq P R (k t) (k t)) ->
  ErrnoNIKit.md_rel2 eq P R (DslMonad.bindD (@DslPrimD.tget PState.PState ProgDeps.bptr DslZlibS.zt DslZlibS.zobj) k)
    (DslMonad.bindD (@DslPrimD.tget PState.PState ProgDeps.bptr DslZlibS.zt DslZlibS.zobj) k).
Proof.
  intros B k P R Hk Hr.
  change (ErrnoNIKit.md_rel2 eq P R (DslMonad.bindD DslMonad.getD (fun d => k (DState.d_t d)))
            (DslMonad.bindD DslMonad.getD (fun d => k (DState.d_t d)))).
  apply ErrnoNIKit.md_rel2_get_blind; [intros d e; exact (Hk (DState.d_t d) e)|]. intros d.
  eapply ErrnoNIKit.md_rel2_mono; [exact (Hr (DState.d_t d)) | intros d' [_ H]; exact H | auto | auto].
Qed.

 
Local Ltac mhput KOK R := eapply ErrnoNIKit.md_rel2_bind;
  [ eapply ErrnoNIKit.md_rel2_mono;
      [ apply (ErrnoNIPrim.md_rel2_hput _ _ _ _ _ KOK)
      | let d := fresh "d" in let N := fresh "N" in let g0 := fresh "g0" in let E0 := fresh "E0" in
        intros d N; split; [exact N | intros g0 E0; injection E0 as <-; exact (R _ eq_refl)]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

Section ZKill.
   
  Hypothesis ZKGZ : forall g, ErrnoNIKit.md_errno_ok (ZArmsD.zkillD_gzP g).

  Lemma ZSTEPS_errno_ok_35 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 35%N).
  Proof using ZKGZ.
    zsteps 35%N. unfold GzOpenArmS.op_gz_open. cbv beta zeta.
    eapply ErrnoNIKit.md_rel2_bind;
      [ eapply ErrnoNIPrim.md_blind_rel2; [apply ErrnoNIPrim.md_blind_cstr | exact ErrnoNIKit.nst_slotp] | intros pc ? <- ].
    destruct pc as [l|]; cbv beta iota zeta; [|mret].
    eapply ErrnoNIKit.md_rel2_bind;
      [ eapply ErrnoNIPrim.md_blind_rel2; [apply md_blind_modeD | exact ErrnoNIKit.nst_slotp] | intros [mode rw] ? <- ].
    cbv beta iota.
    eapply ErrnoNIKit.md_rel2_bind.
    - eapply (ErrnoNIKit.zliftS_rel _ _ _ True rok); [| exact ErrnoNIKit.nst_slotp | exact (fun _ _ => I)].
      apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. unfold GzOpenM.gzopen_m.
      eapply ErrnoNIKit.sm_rel2_mono; [eapply (sq_open_m _ True) | exact (fun H => H) | intros ? [_ H]; exact H].
    - intros r ? <-. apply ErrnoNIPrim.md_rel2_split. intros R.
      apply md_rel2_tget; [intros t e; reflexivity|]. intros t.
      mblind.
      destruct r as [g|]; cbv beta iota; [|mret].
      mhput (ErrnoNIPrim.md_errno_ok_killD ProgDeps.raw_malloc ProgDeps.raw_free ZKGZ) R.
      mret.
  Qed.

  Lemma ZSTEPS_errno_ok_36 : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 36%N).
  Proof using ZKGZ.
    zsteps 36%N. unfold GzCfgArmsS.op_gz_dopen. cbv beta zeta.
    mblind.
    eapply (ErrnoNIKit.md_rel2_bind eq eq ErrnoNIKit.nst (fun _ => ErrnoNIKit.nst)); [| intros fdo ? <-].
    - repeat first [ match goal with |- context [if ?c then _ else _] => destruct c end | mblind | mret
                   | progress cbv beta iota zeta ].
    - destruct fdo as [fd|]; cbv beta iota zeta; [|mret].
      eapply ErrnoNIKit.md_rel2_bind;
        [ eapply ErrnoNIPrim.md_blind_rel2; [apply md_blind_modeD | exact ErrnoNIKit.nst_slotp] | intros [mode rw] ? <- ].
      cbv beta iota.
      eapply ErrnoNIKit.md_rel2_bind.
      + eapply (ErrnoNIKit.zliftS_rel _ _ _ True rok); [| exact ErrnoNIKit.nst_slotp | exact (fun _ _ => I)].
        apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
        eapply ErrnoNIKit.sm_rel2_mono; [eapply (sq_dopen _ True) | exact (fun H => H) | intros ? [_ H]; exact H].
      + intros r ? <-. apply ErrnoNIPrim.md_rel2_split. intros R.
        mblind.
        destruct r as [g|]; cbv beta iota; [|mret].
        mhput (ErrnoNIPrim.md_errno_ok_killD ProgDeps.raw_malloc ProgDeps.raw_free ZKGZ) R.
        mret.
  Qed.
End ZKill.

 
Lemma ZSTEPS_errno_ok_35_c : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 35%N).
Proof. exact (ZSTEPS_errno_ok_35 ErrnoNIW.zkill_gz_errno_ok). Qed.

Lemma ZSTEPS_errno_ok_36_c : forall sc, ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS sc 36%N).
Proof. exact (ZSTEPS_errno_ok_36 ErrnoNIW.zkill_gz_errno_ok). Qed.
