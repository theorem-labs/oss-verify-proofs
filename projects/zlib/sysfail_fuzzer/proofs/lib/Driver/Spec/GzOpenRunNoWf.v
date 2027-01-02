(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzRunS GzRunFacts GzRunNoWf GzOpenM GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWriteRun GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition GZOPEN_TICKS : Z := 2.

 
 

 
Lemma gz_runL_malloc_nowf : forall garb size own R,
  (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b size)) ->
  R None own -> (forall t, R (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])) ->
  GzRunNoWf.gz_runL_nowf 1 1 garb (fun hk => ZHooksS.gh_malloc hk size) own R.
Proof.
  intros garb size own R RQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
    exact HN.
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) size]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor; [exact (RQ _) | constructor]|].
    split; [cbn; lia|]. exact (HS _).
Qed.

Lemma gz_runL_open_nowf : forall garb p fl md own (R : Z -> list N -> Prop), (forall r, R r own) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_open hk p fl md) own R.
Proof.
  intros garb p fl md own R HR gh.
  destruct (GzRunNoWf.gz_runL_sys_step_nowf garb (fun s e => SysState.sys_open s e fl) own R HR gh) as (a & gh' & es & E & Rest).
  exists a, gh', es. split; [exact E| exact Rest].
Qed.

Lemma gz_runL_lseek_nowf : forall garb fd off wh own (R : Z -> list N -> Prop), (forall r, R r own) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_lseek hk fd off wh) own R.
Proof.
  intros garb fd off wh own R HR gh.
  destruct (GzRunNoWf.gz_runL_sys_step_nowf garb (fun s e => SysState.sys_lseek s e fd off wh) own R HR gh) as (a & gh' & es & E & Rest).
  exists a, gh', es. split; [exact E| exact Rest].
Qed.

 
 

Definition gm_shape (g : gzmode) : Prop :=
  (gm_mode g = GZ_NONE \/ gm_mode g = GZ_READ \/ gm_mode g = GZ_WRITE \/ gm_mode g = GZ_APPEND)
  /\ (gm_direct g = -1 \/ gm_direct g = 0 \/ gm_direct g = 1).

Lemma gz_scan_shape : forall s g g', gm_shape g -> gz_scan s g = Some g' -> gm_shape g'.
Proof.
  induction s as [|c s IH]; intros g g' Hg E; cbn [gz_scan] in E.
  - injection E as <-. exact Hg.
  - destruct g as [m l st di ex ce nb]. unfold gm_shape in Hg. cbn [gm_mode gm_direct] in Hg.
    repeat (match type of E with (if ?b then _ else _) = _ => destruct b; cbv iota in E end).
    all: first [discriminate E | (eapply IH; [| exact E]); unfold gm_shape; cbn [gm_mode gm_direct];
                                 unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in *; lia].
Qed.

Lemma gz_mode_of_shape : forall s gm, gz_mode_of s = Some gm ->
  (gm_mode gm = GZ_READ \/ gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_APPEND)
  /\ (gm_mode gm <> GZ_READ -> gm_direct gm = 0 \/ gm_direct gm = 1).
Proof.
  intros s gm E. unfold gz_mode_of in E.
  destruct (gz_scan s gm_init) as [g|] eqn:Es; [| discriminate E].
  assert (H0 : gm_shape gm_init) by (unfold gm_shape, gm_init; cbn [gm_mode gm_direct]; unfold GZ_NONE; lia).
  destruct (gz_scan_shape s gm_init g H0 Es) as [Hm Hd].
  destruct (Z.eqb_spec (gm_mode g) GZ_NONE) as [N0|N0]; [discriminate E|].
  destruct (Z.eqb_spec (gm_mode g) GZ_READ) as [R0|R0].
  - destruct (Z.eqb_spec (gm_direct g) 1) as [D1|D1]; [discriminate E|].
    destruct (Z.eqb_spec (gm_direct g) 0) as [D0|D0]; injection E as <-; cbn [gm_mode gm_direct];
      [split; [left; reflexivity| intros C; exfalso; apply C; reflexivity]
      | split; [left; exact R0| intros C; exfalso; exact (C R0)]].
  - destruct (Z.eqb_spec (gm_direct g) (-1)) as [D1|D1]; [discriminate E|]. injection E as <-.
    split; [tauto| intros _; lia].
Qed.

 
 

 
Definition gz_open_ok (g : gzst) : Prop :=
  ((gz_mode g = GZ_READ /\ GzReadM.gz_rhinv g) \/ (gz_mode g = GZ_WRITE /\ GzWriteRun.gz_wokw g))
  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None)
  /\ (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg).

Lemma gzclose_ok_of_open : forall g, gz_open_ok g -> List.NoDup (gz_blks g) -> GzCloseRunS.gzclose_ok g.
Proof. intros g (A & B & C) D. split; [exact D| split; [exact A| split; [exact B| exact C]]]. Qed.

Local Ltac oc := first [ reflexivity | assumption | lia | (intros; exfalso; lia) | (intros; discriminate)
                       | (intros; reflexivity) | (intros; repeat split; reflexivity) | (left; reflexivity)
                       | (left; repeat split; reflexivity) ].

Lemma gz_opened_ok : forall mode gm self pblk path fd st, gz_mode_of mode = Some gm ->
  Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> gz_open_ok (gz_opened self pblk path gm fd st).
Proof.
  intros mode gm self pblk path fd st E HP.
  destruct (gz_mode_of_shape mode gm E) as [Hm Hd].
  unfold gz_open_ok, gz_opened. cbv zeta.
  destruct (Z.eqb_spec (gm_mode gm) GZ_READ) as [R0|R0]; cbn [gz_mode gz_size gz_in gz_out gz_err gz_msg].
  - split; [left; split; [reflexivity|]| split; [intros _; split; reflexivity| intros _; reflexivity]].
    unfold GzReadM.gz_rhinv, GzPathS.gz_path_ok.
    cbn [gz_mode gz_how gz_size gz_in gz_out gz_have gz_next gz_avail_in gz_next_in gz_skip gz_again gz_eof gz_past
         gz_strm gz_err gz_want gz_path In].
    unfold LOOK, COPY, GZIP, GZBUFSIZE.
    repeat match goal with |- _ /\ _ => split end; oc.
  - split; [right; split; [reflexivity|]| split; [intros _; split; reflexivity| intros _; reflexivity]].
    pose proof (Hd R0) as HD.
    unfold GzWriteRun.gz_wokw, gz_wok, GzWriteRun.gz_wokx, GzPathS.gz_path_ok.
    cbn [gz_mode gz_size gz_in gz_out gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_strm gz_avail_in
         gz_err gz_msg gz_path].
    unfold GZBUFSIZE.
    repeat match goal with |- _ /\ _ => split end; oc.
Qed.

 
 

Definition open_R (r : option gzst) (kept : list N) : Prop :=
  forall g, r = Some g -> kept = gz_blks g /\ gz_open_ok g.

Lemma req_ok_le : forall b r, 1 <= r <= 65536 -> ZLiftFacts.req_okT (ZHooksD.ZA b r).
Proof. intros b r H. cbn [ZLiftFacts.req_okT]. split; [lia|]. apply (Z.le_trans _ 65536); [lia| apply Z.leb_le; reflexivity]. Qed.

 
Lemma gzopen_free2 : forall garb self pblk,
  GzRunNoWf.gz_runL_nowf 0 0 garb
    (fun hk => ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)))
    [self; pblk] open_R.
Proof.
  intros garb self pblk.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => In self k)).
  { apply GzRunNoWf.gz_runL_free_nowf; [right; left; reflexivity|].
    cbn [GzRunS.gz_rem1]. destruct (N.eqb_spec self pblk) as [->|_]; left; reflexivity. }
  intros [] kept Hk.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ _ => True)).
  { apply GzRunNoWf.gz_runL_free_nowf; [exact Hk| exact I]. }
  intros [] k' _. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E].
Qed.

Lemma gzopen_free1 : forall garb self,
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)) [self] open_R.
Proof.
  intros garb self.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ _ => True)).
  { apply GzRunNoWf.gz_runL_free_nowf; [left; reflexivity| exact I]. }
  intros [] k' _. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E].
Qed.

Lemma gzopen_tail_runL : forall garb mode gm self pblk path fd, gz_mode_of mode = Some gm ->
  Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd) [self; pblk] open_R.
Proof.
  intros garb mode gm self pblk path fd E HP. unfold GzOpenM.gz_open_tail.
  assert (HR : forall st, open_R (Some (gz_opened self pblk path gm fd st)) [self; pblk]).
  { intros st g Eg. injection Eg as <-. split; [reflexivity| exact (gz_opened_ok mode gm self pblk path fd st E HP)]. }
  destruct (gm_mode gm =? GZ_APPEND).
  - apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = [self; pblk])).
    { apply gz_runL_lseek_nowf. intros _. reflexivity. }
    intros r k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
  - destruct (gm_mode gm =? GZ_READ).
    + apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = [self; pblk])).
      { apply gz_runL_lseek_nowf. intros _. reflexivity. }
      intros r k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
Qed.

Theorem gzopen_runL : forall garb path mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunNoWf.gz_runL_nowf GZOPEN_TICKS GZOPEN_TICKS garb (fun hk => GzOpenM.gzopen_m hk path mode) [] open_R.
Proof.
  intros garb path mode HP. unfold GzOpenM.gzopen_m, GzOpenM.gz_open_m, GZOPEN_TICKS.
  assert (HL : Z.of_nat (length path) <= 65535) by (unfold GzPathS.GZ_PATH_MAX in HP; lia).
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 1 1 2 2 garb _ _ []
            (fun r kept => match r with None => kept = [] | Some (b, _) => kept = [b] end)); [lia| lia| lia| |].
  { apply gz_runL_malloc_nowf; [intros b; apply req_ok_le; unfold GzOpenM.GZ_STATE_SIZE; lia| reflexivity| intros t; reflexivity]. }
  intros [[self f]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E]. }
  destruct (gz_mode_of mode) as [gm|] eqn:Em.
  2: { eapply GzRunNoWf.gz_runL_weaken_nowf; [| | intros a k H; exact H| exact (gzopen_free1 garb self)]; lia. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0 1 1 garb _ _ [self]
            (fun r kept => match r with None => kept = [self] | Some (b, _) => kept = [self; b] end)); [lia| lia| lia| |].
  { apply gz_runL_malloc_nowf; [intros b; apply req_ok_le; lia| reflexivity| intros t; reflexivity]. }
  intros [[pblk f2]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { exact (gzopen_free1 garb self). }
  rewrite Z.eqb_refl. cbv iota.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = [self; pblk])).
  { apply gz_runL_open_nowf. intros _. reflexivity. }
  intros fd' k ->. cbv beta.
  destruct (fd' =? -1).
  - exact (gzopen_free2 garb self pblk).
  - exact (gzopen_tail_runL garb mode gm self pblk path fd' Em HP).
Qed.

 
 



Definition open_Ro (own : list N) (r : option gzst) (kept : list N) : Prop :=
  (r = None -> Permutation kept own) /\ (forall g, r = Some g -> kept = own ++ gz_blks g /\ gz_open_ok g).

Lemma gz_rem1_app_last : forall b l, Permutation (GzRunS.gz_rem1 b (l ++ [b])) l.
Proof.
  intros b l.
  pose proof (GzRunFacts.gz_rem1_perm b (l ++ [b]) ltac:(apply in_or_app; right; left; reflexivity)) as P1.
  apply (Permutation_cons_inv (a := b)).
  eapply Permutation_trans; [apply Permutation_sym; exact P1|]. apply Permutation_sym. apply Permutation_cons_append.
Qed.

Lemma gz_runL_fcntl_nowf : forall garb fd cmd arg own (R : Z -> list N -> Prop), (forall r, R r own) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg) own R.
Proof.
  intros garb fd cmd arg own R HR gh.
  destruct (GzRunNoWf.gz_runL_sys_step_nowf garb (fun s e => SysState.sys_fcntl s e fd cmd arg) own R HR gh)
    as (a & gh' & es & E & Rest).
  exists a, gh', es. split; [exact E| exact Rest].
Qed.

 
Lemma gz_fd_flags_runL : forall garb gm fd own,
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzOpenM.gz_fd_flags hk gm fd) own (fun _ k => k = own).
Proof.
  intros garb gm fd own. unfold GzOpenM.gz_fd_flags.
  assert (P2 : forall c1 c2 (f : Z -> Z),
             GzRunNoWf.gz_runL_nowf 0 0 garb
               (fun hk => ZIface.sbind (ZHooksS.gh_fcntl hk fd c1 0)
                            (fun r => ZIface.sbind (ZHooksS.gh_fcntl hk fd c2 (f r)) (fun _ => ZIface.sret tt)))
               own (fun _ k => k = own)).
  { intros c1 c2 f.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own)); [apply gz_runL_fcntl_nowf; reflexivity|].
    intros r k ->. cbv beta.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own)); [apply gz_runL_fcntl_nowf; reflexivity|].
    intros _ k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| reflexivity]. }
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own)).
  - destruct (gm_nonblock gm); [exact (P2 _ _ (fun r => Z.lor r O_NONBLOCK))|].
    apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| reflexivity].
  - intros _ k ->. cbv beta. destruct (gm_cloexec gm); [exact (P2 _ _ (fun r => Z.lor r GzOpenM.FD_CLOEXEC))|].
    apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| reflexivity].
Qed.

Lemma gzopen_free2_own : forall garb own self pblk,
  GzRunNoWf.gz_runL_nowf 0 0 garb
    (fun hk => ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)))
    (own ++ [self; pblk]) (open_Ro own).
Proof.
  intros garb own self pblk.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => Permutation k (own ++ [self]))).
  { apply GzRunNoWf.gz_runL_free_nowf; [apply in_or_app; right; right; left; reflexivity|].
    replace (own ++ [self; pblk]) with ((own ++ [self]) ++ [pblk]) by (rewrite <- app_assoc; reflexivity).
    apply gz_rem1_app_last. }
  intros [] kept Hk.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => Permutation k own)).
  { apply GzRunNoWf.gz_runL_free_nowf.
    - eapply Permutation_in; [apply Permutation_sym; exact Hk| apply in_or_app; right; left; reflexivity].
    - eapply Permutation_trans; [apply GzRunFacts.gz_rem1_perm_cong; exact Hk| apply gz_rem1_app_last]. }
  intros [] k' Hk'. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
  split; [intros _; exact Hk'| intros g E; discriminate E].
Qed.

Lemma gzopen_free1_own : forall garb own self,
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
    (own ++ [self]) (open_Ro own).
Proof.
  intros garb own self.
  apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => Permutation k own)).
  { apply GzRunNoWf.gz_runL_free_nowf; [apply in_or_app; right; left; reflexivity| apply gz_rem1_app_last]. }
  intros [] k' Hk'. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
  split; [intros _; exact Hk'| intros g E; discriminate E].
Qed.

Lemma gzopen_tail_runL_own : forall garb mode gm own self pblk path fd, gz_mode_of mode = Some gm ->
  Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd) (own ++ [self; pblk]) (open_Ro own).
Proof.
  intros garb mode gm own self pblk path fd E HP. unfold GzOpenM.gz_open_tail.
  assert (HR : forall st, open_Ro own (Some (gz_opened self pblk path gm fd st)) (own ++ [self; pblk])).
  { intros st. split; [intros C; discriminate C|]. intros g Eg. injection Eg as <-.
    split; [reflexivity| exact (gz_opened_ok mode gm self pblk path fd st E HP)]. }
  destruct (gm_mode gm =? GZ_APPEND).
  - apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own ++ [self; pblk])).
    { apply gz_runL_lseek_nowf. intros _. reflexivity. }
    intros r k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
  - destruct (gm_mode gm =? GZ_READ).
    + apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own ++ [self; pblk])).
      { apply gz_runL_lseek_nowf. intros _. reflexivity. }
      intros r k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| apply HR].
Qed.



Theorem gz_open_runL : forall garb own path fd mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunNoWf.gz_runL_nowf GZOPEN_TICKS GZOPEN_TICKS garb (fun hk => GzOpenM.gz_open_m hk path fd mode) own (open_Ro own).
Proof.
  intros garb own path fd mode HP. unfold GzOpenM.gz_open_m, GZOPEN_TICKS.
  assert (HL : Z.of_nat (length path) <= 65535) by (unfold GzPathS.GZ_PATH_MAX in HP; lia).
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 1 1 2 2 garb _ _ own
            (fun r kept => match r with None => kept = own | Some (b, _) => kept = own ++ [b] end)); [lia| lia| lia| |].
  { apply gz_runL_malloc_nowf; [intros b; apply req_ok_le; unfold GzOpenM.GZ_STATE_SIZE; lia| reflexivity| intros t; reflexivity]. }
  intros [[self f]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. split; [intros _; apply Permutation_refl| intros g E; discriminate E]. }
  destruct (gz_mode_of mode) as [gm|] eqn:Em.
  2: { eapply GzRunNoWf.gz_runL_weaken_nowf; [| | intros a k H; exact H| exact (gzopen_free1_own garb own self)]; lia. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0 1 1 garb _ _ (own ++ [self])
            (fun r kept => match r with None => kept = own ++ [self] | Some (b, _) => kept = own ++ [self; b] end));
    [lia| lia| lia| |].
  { apply gz_runL_malloc_nowf; [intros b; apply req_ok_le; lia| reflexivity| intros t; rewrite <- app_assoc; reflexivity]. }
  intros [[pblk f2]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { exact (gzopen_free1_own garb own self). }
  destruct (Z.eqb_spec fd (-1)) as [->|Hfd]; cbv iota.      
  - apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own ++ [self; pblk])).
    { apply gz_runL_open_nowf. intros _. reflexivity. }
    intros fd' k ->. cbv beta.
    destruct (fd' =? -1).
    + exact (gzopen_free2_own garb own self pblk).
    + exact (gzopen_tail_runL_own garb mode gm own self pblk path fd' Em HP).
  - apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = own ++ [self; pblk])).
    { apply gz_fd_flags_runL. }
    intros [] k ->. exact (gzopen_tail_runL_own garb mode gm own self pblk path fd Em HP).
Qed.
