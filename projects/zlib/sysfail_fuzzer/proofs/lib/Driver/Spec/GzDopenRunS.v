(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzRunS GzRunFacts GzOpenM GzDopenM GzPathS
  GzOpenRunNoWf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 

Definition gz_sck {A : Type} (garb : Z -> Z -> Z) (m : GH -> SMG A) : Prop :=
  forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.

Lemma gz_sck_ret : forall {A} garb (a : A), gz_sck garb (fun _ => ZIface.sret a).
Proof using. intros A garb a gh a' gh' E. unfold ZIface.sret in E. inversion E; subst. split; reflexivity. Qed.

Lemma gz_sck_bind : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B),
  gz_sck garb m -> (forall a, gz_sck garb (k a)) -> gz_sck garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof using.
  intros A B garb m k Hm Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E;
    try discriminate.
  destruct (Hm _ _ _ E1) as [S1 C1]. destruct (Hk a _ _ _ E) as [S2 C2].
  split; [rewrite S2; exact S1| rewrite C2; exact C1].
Qed.

Lemma gz_sck_tramp_alloc : forall garb req, gz_sck garb (fun _ => ZHooksS.tramp_alloc req garb).
Proof using.
  intros garb req gh a gh' E. unfold ZHooksS.tramp_alloc in E.
  match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; split; reflexivity.
Qed.

Lemma gz_sck_sys_step : forall {A} garb (f : SysState.sysS -> Z -> A * Z * SysState.sysS),
  gz_sck garb (fun _ => ZHooksS.sys_step f).
Proof using.
  intros A garb f gh a gh' E. unfold ZHooksS.sys_step in E.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s']. inversion E; subst. split; reflexivity.
Qed.

Lemma gz_sck_malloc : forall garb n, gz_sck garb (fun hk => ZHooksS.gh_malloc hk n).
Proof using. intros garb n. exact (gz_sck_tramp_alloc garb n). Qed.

Lemma gz_sck_free : forall garb b, gz_sck garb (fun hk => ZHooksS.gh_free hk b).
Proof using.
  intros garb b gh a gh' E. cbn [ZHooksS.hooksS ZHooksS.gh_free] in E. unfold ZHooksS.tramp_free in E.
  inversion E; subst. split; reflexivity.
Qed.

Lemma gz_sck_open : forall garb path fl md, gz_sck garb (fun hk => ZHooksS.gh_open hk path fl md).
Proof using. intros garb path fl md. exact (gz_sck_sys_step garb (fun s e => SysState.sys_open s e fl)). Qed.

Lemma gz_sck_fcntl : forall garb fd cmd arg, gz_sck garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg).
Proof using. intros garb fd cmd arg. exact (gz_sck_sys_step garb (fun s e => SysState.sys_fcntl s e fd cmd arg)). Qed.

Lemma gz_sck_lseek : forall garb fd off wh, gz_sck garb (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof using. intros garb fd off wh. exact (gz_sck_sys_step garb (fun s e => SysState.sys_lseek s e fd off wh)). Qed.

 
Local Ltac sck_step :=
  cbv beta;
  first
  [ apply gz_sck_ret
  | apply gz_sck_malloc | apply gz_sck_free | apply gz_sck_open | apply gz_sck_fcntl | apply gz_sck_lseek
  | apply gz_sck_bind; [| intros ?]
  | match goal with |- context [if ?c then _ else _] => destruct c end
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

Local Ltac lfr_step :=
  cbv beta;
  first
  [ apply GzRunFacts.gz_lfr_ret
  | apply GzRunFacts.gz_lfr_malloc | apply GzRunFacts.gz_lfr_free | apply GzRunFacts.gz_lfr_open
  | apply GzRunFacts.gz_lfr_fcntl | apply GzRunFacts.gz_lfr_lseek
  | apply GzRunFacts.gz_lfr_bind; [| intros ?]
  | match goal with |- context [if ?c then _ else _] => destruct c end
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

 
 

Lemma gz_open_m_sck : forall garb path fd mode, gz_sck garb (fun hk => GzOpenM.gz_open_m hk path fd mode).
Proof using.
  intros garb path fd mode. unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags. repeat sck_step.
Qed.

Lemma gz_open_m_lfr : forall garb path fd mode, GzRunFacts.gz_lfr garb (fun hk => GzOpenM.gz_open_m hk path fd mode).
Proof using.
  intros garb path fd mode. unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags. repeat lfr_step.
Qed.

 
 

Lemma udigits_aux_len : forall v f, (length (DslBytes.udigits_aux v f) <= f)%nat.
Proof using.
  intros v f. revert v. induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux]; [cbn; lia|].
  destruct (v =? 0); [cbn; lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.

Lemma gzdopen_path_len : forall fd, (length (GzDopenM.gzdopen_path fd) <= 30)%nat.
Proof using.
  intros fd.
  assert (U : forall v : Z, (length (DslBytes.udecZ v) <= 24)%nat).
  { intros v. unfold DslBytes.udecZ. destruct (Z.eqb v 0); [cbn; lia| exact (udigits_aux_len v DslBytes.dec_fuel)]. }
  unfold GzDopenM.gzdopen_path, DslBytes.sdecZ.
  rewrite !length_app.
  destruct (fd <? 0); cbn [length DslBytes.s]; [specialize (U (- fd))| specialize (U fd)]; lia.
Qed.

Lemma gzdopen_path_max : forall fd, Z.of_nat (length (GzDopenM.gzdopen_path fd)) <= GzPathS.GZ_PATH_MAX.
Proof using.
  intros fd. pose proof (gzdopen_path_len fd). unfold GzPathS.GZ_PATH_MAX. lia.
Qed.

 
Lemma udigits_aux_bound : forall f v (j : nat), 0 <= v < 10 ^ Z.of_nat j -> (length (DslBytes.udigits_aux v f) <= j)%nat.
Proof using.
  induction f as [|f IH]; intros v j H; cbn [DslBytes.udigits_aux]; [cbn; lia|].
  destruct (Z.eqb_spec v 0) as [E|E]; [cbn; lia|].
  destruct j as [|j]; [cbn in H; lia|].
  rewrite length_app. cbn [length].
  assert (Hd : 0 <= v / 10 < 10 ^ Z.of_nat j).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (IH (v / 10) j Hd). lia.
Qed.

 
Lemma udigits_aux_range : forall f v, Forall (fun c => 48 <= c <= 57) (DslBytes.udigits_aux v f).
Proof using.
  induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux]; [constructor|].
  destruct (v =? 0); [constructor|]. apply Forall_app. split; [apply IH|].
  constructor; [pose proof (Z.mod_pos_bound v 10 ltac:(lia)); lia| constructor].
Qed.

Lemma udecZ_len10 : forall v, 0 <= v <= 2^31 -> (length (DslBytes.udecZ v) <= 10)%nat.
Proof using.
  intros v Hv. unfold DslBytes.udecZ. destruct (Z.eqb v 0); [cbn; lia|].
  apply udigits_aux_bound. change (10 ^ Z.of_nat 10) with 10000000000. lia.
Qed.

Lemma udecZ_range : forall v, Forall (fun c => 48 <= c <= 57) (DslBytes.udecZ v).
Proof using.
  intros v. unfold DslBytes.udecZ. destruct (Z.eqb v 0); [repeat constructor; lia| apply udigits_aux_range].
Qed.

 
Lemma gzdopen_path_len32 : forall fd, gz_s32 fd -> (length (GzDopenM.gzdopen_path fd) <= 16)%nat.
Proof using.
  intros fd Hfd. unfold gz_s32 in Hfd. unfold GzDopenM.gzdopen_path, DslBytes.sdecZ. rewrite !length_app.
  destruct (Z.ltb_spec fd 0); cbn [length DslBytes.s].
  - pose proof (udecZ_len10 (- fd) ltac:(lia)). lia.
  - pose proof (udecZ_len10 fd ltac:(lia)). lia.
Qed.

Lemma gzdopen_path_bytes : forall fd, Forall (fun c => 0 < c < 256) (GzDopenM.gzdopen_path fd).
Proof using.
  intros fd. unfold GzDopenM.gzdopen_path, DslBytes.sdecZ.
  assert (W : forall l, Forall (fun c => 48 <= c <= 57) l -> Forall (fun c => 0 < c < 256) l).
  { intros l H. eapply Forall_impl; [| exact H]. intros c Hc. cbv beta in *. lia. }
  apply Forall_app. split; [cbn; repeat constructor; lia|].
  apply Forall_app. split; [| cbn; repeat constructor; lia].
  destruct (fd <? 0); [constructor; [lia| apply W, udecZ_range]| apply W, udecZ_range].
Qed.

 
 

Definition gzd_k (fd : Z) (mode : list Z) (r : option (Prog.blk * (Z -> Z))) (hk : GH) : SMG (option gzst) :=
  match r with
  | None => ZIface.sret None
  | Some (pb, _) =>
      ZIface.sbind (GzOpenM.gz_open_m hk (GzDopenM.gzdopen_path fd) fd mode) (fun g =>
      ZIface.sbind (ZHooksS.gh_free hk pb) (fun _ => ZIface.sret g))
  end.

 
Lemma gzdopen_m_pos : forall (hk : GH) fd mode, 0 <= fd ->
  GzDopenM.gzdopen_m hk fd mode
  = ZIface.sbind (ZHooksS.gh_malloc hk GzDopenM.GZDOPEN_PATH_SIZE) (fun r => gzd_k fd mode r hk).
Proof using.
  intros hk fd mode H. unfold GzDopenM.gzdopen_m. destruct (fd <? 0) eqn:E; [apply Z.ltb_lt in E; lia|].
  reflexivity.
Qed.

Lemma gzdopen_m_neg : forall (hk : GH) fd mode, fd < 0 -> GzDopenM.gzdopen_m hk fd mode = ZIface.sret None.
Proof using.
  intros hk fd mode H. unfold GzDopenM.gzdopen_m. destruct (fd <? 0) eqn:E; [reflexivity| apply Z.ltb_ge in E; lia].
Qed.

Lemma gzd_k_sck : forall garb fd mode r, gz_sck garb (gzd_k fd mode r).
Proof using.
  intros garb fd mode r. unfold gzd_k. cbv beta. destruct r as [[pb f]|]; [| apply gz_sck_ret].
  apply gz_sck_bind; [apply gz_open_m_sck| intros g].
  apply gz_sck_bind; [apply gz_sck_free| intros u]. apply gz_sck_ret.
Qed.

Lemma gzd_k_lfr : forall garb fd mode r, GzRunFacts.gz_lfr garb (gzd_k fd mode r).
Proof using.
  intros garb fd mode r. unfold gzd_k. cbv beta. destruct r as [[pb f]|]; [| apply GzRunFacts.gz_lfr_ret].
  apply GzRunFacts.gz_lfr_bind; [apply gz_open_m_lfr| intros g].
  apply GzRunFacts.gz_lfr_bind; [apply GzRunFacts.gz_lfr_free| intros u]. apply GzRunFacts.gz_lfr_ret.
Qed.

 
Local Ltac tot_step :=
  cbv beta;
  first
  [ apply GzRunFacts.gz_totL_ret; exact I
  | apply GzRunFacts.gz_totL_free; exact I
  | apply GzRunFacts.gz_totL_open; intros; exact I
  | apply GzRunFacts.gz_totL_fcntl; intros; exact I
  | apply GzRunFacts.gz_totL_lseek; intros; exact I
  | apply GzRunFacts.gz_totL_malloc; [intros ?; apply GzOpenRunNoWf.req_ok_le; lia| exact I| intros ?; exact I]
  | apply (GzRunFacts.gz_totL_bind _ _ _ (fun _ => True)); [| intros ? _]
  | match goal with |- context [if ?c then _ else _] => destruct c end
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

Lemma gz_open_m_totL : forall garb path fd mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunFacts.gz_totL garb (fun hk => GzOpenM.gz_open_m hk path fd mode) (fun _ => True).
Proof using.
  intros garb path fd mode HP. unfold GzPathS.GZ_PATH_MAX in HP.
  unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags, GzOpenM.GZ_STATE_SIZE. repeat tot_step.
Qed.

Lemma gzd_k_tot : forall garb fd mode r, GzRunS.gz_totalS garb (gzd_k fd mode r).
Proof using.
  intros garb fd mode r. apply (GzRunFacts.gz_totalS_of_totL _ _ (fun _ => True)).
  unfold gzd_k. cbv beta. destruct r as [[pb f]|]; [| apply GzRunFacts.gz_totL_ret; exact I].
  apply (GzRunFacts.gz_totL_bind _ _ _ (fun _ => True)); [apply gz_open_m_totL; apply gzdopen_path_max| intros g _].
  apply (GzRunFacts.gz_totL_bind _ _ _ (fun _ => True)); [apply GzRunFacts.gz_totL_free; exact I| intros u _].
  apply GzRunFacts.gz_totL_ret; exact I.
Qed.

 
 

Definition gzd_t (pb : Prog.blk) (g : option gzst) (hk : GH) : SMG (option gzst) :=
  ZIface.sbind (ZHooksS.gh_free hk pb) (fun _ => ZIface.sret g).

 
Lemma gzd_k_some : forall fd mode pb f,
  gzd_k fd mode (Some (pb, f))
  = fun hk => ZIface.sbind (GzOpenM.gz_open_m hk (GzDopenM.gzdopen_path fd) fd mode) (fun g => gzd_t pb g hk).
Proof using. intros fd mode pb f. reflexivity. Qed.

Lemma gzd_t_sck : forall garb pb g, gz_sck garb (gzd_t pb g).
Proof using.
  intros garb pb g. unfold gzd_t. apply gz_sck_bind; [apply gz_sck_free| intros u; apply gz_sck_ret].
Qed.

Lemma gzd_t_lfr : forall garb pb g, GzRunFacts.gz_lfr garb (gzd_t pb g).
Proof using.
  intros garb pb g. unfold gzd_t.
  apply GzRunFacts.gz_lfr_bind; [apply GzRunFacts.gz_lfr_free| intros u; apply GzRunFacts.gz_lfr_ret].
Qed.

Lemma gzd_t_tot : forall garb pb g, GzRunS.gz_totalS garb (gzd_t pb g).
Proof using.
  intros garb pb g. apply (GzRunFacts.gz_totalS_of_totL _ _ (fun _ => True)). unfold gzd_t.
  apply (GzRunFacts.gz_totL_bind _ _ _ (fun _ => True)); [apply GzRunFacts.gz_totL_free; exact I| intros u _].
  apply GzRunFacts.gz_totL_ret; exact I.
Qed.



Lemma gz_open_m_blks : forall garb path fd mode (gh : ZHooksS.zgS) (g : gzst) (gh' : ZHooksS.zgS),
  GzOpenM.gz_open_m (ZHooksS.hooksS garb) path fd mode gh = Prog.MRet (Some g, gh') ->
  gz_blks g = [Z.to_N (ZHooksS.gs_tick gh); Z.to_N (DslBytes.m32 (ZHooksS.gs_tick gh + 1))].
Proof using.
  intros garb path fd mode gh g gh' E.
  unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags in E.
  cbn [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.gh_free ZHooksS.gh_open ZHooksS.gh_fcntl ZHooksS.gh_lseek] in E.
  unfold ZIface.sbind, ZIface.sret, ZHooksS.tramp_alloc, ZHooksS.tramp_free, ZHooksS.sys_step in E.
  repeat (cbn [Prog.mbind fst snd ZHooksS.gs_tick ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log
               ZHooksS.gs_sched32 ZHooksS.gs_cfg] in E;
          first [ discriminate E
                | match type of E with context [if ?c then _ else _] => destruct c end
                | match type of E with context [match ?x with _ => _ end] => destruct x end ]).
  all: inversion E; subst; reflexivity.
Qed.

 
Lemma gz_open_m_opened : forall garb path fd mode (gh : ZHooksS.zgS) (g : gzst) (gh' : ZHooksS.zgS),
  GzOpenM.gz_open_m (ZHooksS.hooksS garb) path fd mode gh = Prog.MRet (Some g, gh') ->
  exists gm fd' start,
    g = gz_opened (Z.to_N (ZHooksS.gs_tick gh)) (Z.to_N (DslBytes.m32 (ZHooksS.gs_tick gh + 1))) path gm fd' start.
Proof using.
  intros garb path fd mode gh g gh' E.
  unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags in E.
  cbn [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.gh_free ZHooksS.gh_open ZHooksS.gh_fcntl ZHooksS.gh_lseek] in E.
  unfold ZIface.sbind, ZIface.sret, ZHooksS.tramp_alloc, ZHooksS.tramp_free, ZHooksS.sys_step in E.
  repeat (cbn [Prog.mbind fst snd ZHooksS.gs_tick ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log
               ZHooksS.gs_sched32 ZHooksS.gs_cfg] in E;
          first [ discriminate E
                | match type of E with context [if ?c then _ else _] => destruct c end
                | match type of E with context [match ?x with _ => _ end] => destruct x end ]).
  all: inversion E; subst; do 3 eexists; reflexivity.
Qed.

 
Lemma gz_open_m_tick : forall garb path fd mode (gh : ZHooksS.zgS) (r : option gzst) (gh' : ZHooksS.zgS),
  GzOpenM.gz_open_m (ZHooksS.hooksS garb) path fd mode gh = Prog.MRet (r, gh') ->
  ZHooksS.gs_tick gh' = ZHooksS.gs_tick gh \/ ZHooksS.gs_tick gh' = DslBytes.m32 (ZHooksS.gs_tick gh + 1)
  \/ ZHooksS.gs_tick gh' = DslBytes.m32 (DslBytes.m32 (ZHooksS.gs_tick gh + 1) + 1).
Proof using.
  intros garb path fd mode gh r gh' E.
  unfold GzOpenM.gz_open_m, GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags in E.
  cbn [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.gh_free ZHooksS.gh_open ZHooksS.gh_fcntl ZHooksS.gh_lseek] in E.
  unfold ZIface.sbind, ZIface.sret, ZHooksS.tramp_alloc, ZHooksS.tramp_free, ZHooksS.sys_step in E.
  repeat (cbn [Prog.mbind fst snd ZHooksS.gs_tick ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log
               ZHooksS.gs_sched32 ZHooksS.gs_cfg] in E;
          first [ match type of E with context [if ?c then _ else _] => destruct c end
                | match type of E with context [match ?x with _ => _ end] => destruct x end ]).
  all: inversion E; subst; cbn [ZHooksS.gs_tick ZHooksS.gs_with];
    first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
Qed.

 
Lemma gzd_ticks_fresh : forall n, 0 <= n -> n + 3 < 2^31 ->
  Z.to_N (DslBytes.m32 (n + 1)) <> Z.to_N n /\ Z.to_N (DslBytes.m32 (DslBytes.m32 (n + 1) + 1)) <> Z.to_N n
  /\ DslBytes.m32 (n + 1) = n + 1 /\ DslBytes.m32 (DslBytes.m32 (n + 1) + 1) = n + 2.
Proof using.
  intros n H0 H1. rewrite !DslBytes.m32_mod. unfold DslBytes.two32.
  rewrite (Z.mod_small (n + 1)) by lia. rewrite (Z.mod_small (n + 1 + 1)) by lia.
  split; [intros E; apply (f_equal Z.of_N) in E; rewrite !Z2N.id in E by lia; lia|].
  split; [intros E; apply (f_equal Z.of_N) in E; rewrite !Z2N.id in E by lia; lia|].
  split; [reflexivity| lia].
Qed.

 
Lemma gzd_ticks_after : forall n t, 0 <= n -> n + 3 < 2^31 ->
  t = n + 1 \/ t = DslBytes.m32 (n + 1 + 1) \/ t = DslBytes.m32 (DslBytes.m32 (n + 1 + 1) + 1) ->
  n + 1 <= t <= n + 3.
Proof using.
  intros n t H0 H1 H. rewrite !DslBytes.m32_mod in H. unfold DslBytes.two32 in H.
  rewrite (Z.mod_small (n + 1 + 1)) in H by lia. rewrite (Z.mod_small (n + 1 + 1 + 1)) in H by lia. lia.
Qed.
