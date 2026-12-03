(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState Api14 DeflInitLib.
From Stdlib Require String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWriteRun GzPut_m GzRunFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzRunBig.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Definition gz_bigL {A : Type} (k : nat) (m : GH -> SMG A) (P : A -> Prop) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    exists es, ZHooksS.gs_log gh' = es ++ ZHooksS.gs_log gh /\ (gz_nbig es <= k)%nat /\ P a.

Lemma gz_nbig_app : forall es1 es2, gz_nbig (es1 ++ es2) = (gz_nbig es1 + gz_nbig es2)%nat.
Proof. intros es1 es2. unfold gz_nbig. rewrite filter_app, length_app. reflexivity. Qed.

Lemma mbind_ret_inv : forall {A B} (x : Prog.M A) (f : A -> Prog.M B) y,
  Prog.mbind x f = Prog.MRet y -> exists p, x = Prog.MRet p /\ f p = Prog.MRet y.
Proof. intros A B x f y H. destruct x as [p| | |]; cbn in H; try discriminate. exists p. split; [reflexivity | exact H]. Qed.

Lemma bigL_ret : forall {A} k (a : A) (P : A -> Prop), P a -> gz_bigL k (fun _ => ZIface.sret a) P.
Proof.
  intros A k a P HP garb gh a' gh' E. unfold ZIface.sret in E. inversion E; subst.
  exists []. split; [reflexivity|]. split; [cbn; lia | exact HP].
Qed.

Lemma bigL_weaken : forall {A} k k' (m : GH -> SMG A) (P P' : A -> Prop),
  (k <= k')%nat -> (forall a, P a -> P' a) -> gz_bigL k m P -> gz_bigL k' m P'.
Proof.
  intros A k k' m P P' Hk HP H garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & N & Pa).
  exists es. split; [exact L|]. split; [lia | exact (HP _ Pa)].
Qed.

Lemma bigL_bind : forall {A B} k1 k2 (m : GH -> SMG A) (k : A -> GH -> SMG B) (P1 : A -> Prop) (P : B -> Prop),
  gz_bigL k1 m P1 -> (forall a, P1 a -> gz_bigL k2 (k a) P) ->
  gz_bigL (k1 + k2) (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) P.
Proof.
  intros A B k1 k2 m k P1 P H1 H2 garb gh b gh2 E. unfold ZIface.sbind in E.
  destruct (mbind_ret_inv _ _ _ E) as ([a gh1] & E1 & E2). cbn [fst snd] in E2.
  destruct (H1 garb gh a gh1 E1) as (es1 & L1 & N1 & P1a).
  destruct (H2 a P1a garb gh1 b gh2 E2) as (es2 & L2 & N2 & Pb).
  exists (es2 ++ es1). split; [rewrite L2, L1, app_assoc; reflexivity|].
  split; [rewrite gz_nbig_app; lia | exact Pb].
Qed.

Lemma bigL_if : forall {A} k (c : bool) (m1 m2 : GH -> SMG A) (P : A -> Prop),
  (c = true -> gz_bigL k m1 P) -> (c = false -> gz_bigL k m2 P) ->
  gz_bigL k (fun hk => if c then m1 hk else m2 hk) P.
Proof. intros A k c m1 m2 P H1 H2. destruct c; [exact (H1 eq_refl) | exact (H2 eq_refl)]. Qed.

 
Definition bigc (r : Z) : nat := if Malloc.MMAP_THRESHOLD <=? r then 1%nat else 0%nat.

Lemma tramp_alloc_big : forall req garb (gh : ZHooksS.zgS) r gh',
  ZHooksS.tramp_alloc req garb gh = Prog.MRet (r, gh') ->
  exists es, ZHooksS.gs_log gh' = es ++ ZHooksS.gs_log gh /\ (gz_nbig es <= bigc req)%nat.
Proof.
  intros req garb gh r gh' E. unfold ZHooksS.tramp_alloc in E. cbv beta zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; clear E; cbn [ZHooksS.gs_log ZHooksS.gs_with].
  - exists [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|]. cbn. lia.
  - exists [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) req]. split; [reflexivity|]. unfold gz_nbig, bigc. cbn.
    destruct (Malloc.MMAP_THRESHOLD <=? req); cbn; lia.
Qed.

Lemma bigL_malloc : forall size k (P : option (Prog.blk * (Z -> Z)) -> Prop),
  (bigc size <= k)%nat -> (forall r, P r) -> gz_bigL k (fun hk => ZHooksS.gh_malloc hk size) P.
Proof.
  intros size k P Hk HP garb gh a gh' E. rewrite GzRunFacts.hooksS_malloc_eq in E.
  destruct (tramp_alloc_big _ _ _ _ _ E) as (es & L & N). exists es. split; [exact L|]. split; [lia | apply HP].
Qed.

Lemma bigL_zalloc : forall items size k (P : option (Prog.blk * (Z -> Z)) -> Prop),
  (bigc (ZHooksD.req_zc items size) <= k)%nat -> (forall r, P r) ->
  gz_bigL k (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) P.
Proof.
  intros items size k P Hk HP garb gh a gh' E. rewrite GzRunFacts.hooksS_zalloc_eq in E.
  destruct (tramp_alloc_big _ _ _ _ _ E) as (es & L & N). exists es. split; [exact L|]. split; [lia | apply HP].
Qed.

Lemma bigL_free : forall b k (P : unit -> Prop), P tt -> gz_bigL k (fun hk => ZHooksS.gh_free hk b) P.
Proof.
  intros b k P HP garb gh a gh' E. rewrite GzRunFacts.hooksS_free_eq in E. unfold ZHooksS.tramp_free in E.
  inversion E; subst. exists [ZHooksD.ZF b]. split; [reflexivity|]. split; [cbn; lia | exact HP].
Qed.

Lemma bigL_zfree : forall b k (P : unit -> Prop), P tt -> gz_bigL k (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b) P.
Proof.
  intros b k P HP garb gh a gh' E. rewrite GzRunFacts.hooksS_zfree_eq in E. unfold ZHooksS.tramp_free in E.
  inversion E; subst. exists [ZHooksD.ZF b]. split; [reflexivity|]. split; [cbn; lia | exact HP].
Qed.

Lemma bigL_errno : forall k (P : Z -> Prop), (forall e, P e) -> gz_bigL k (fun hk => ZHooksS.gh_errno hk) P.
Proof.
  intros k P HP garb gh a gh' E. rewrite GzRunFacts.hooksS_errno_eq in E. inversion E; subst.
  exists []. split; [reflexivity|]. split; [cbn; lia | apply HP].
Qed.

Lemma bigL_set_errno : forall v k (P : unit -> Prop), P tt -> gz_bigL k (fun hk => ZHooksS.gh_set_errno hk v) P.
Proof.
  intros v k P HP garb gh a gh' E. rewrite GzRunFacts.hooksS_set_errno_eq in E. inversion E; subst.
  exists []. split; [reflexivity|]. split; [cbn; lia | exact HP].
Qed.

Lemma bigL_write : forall fd bs k (P : Z -> Prop), (forall r, P r) -> gz_bigL k (fun hk => ZHooksS.gh_write hk fd bs) P.
Proof.
  intros fd bs k P HP garb gh a gh' E. rewrite GzRunFacts.hooksS_write_eq in E. unfold ZHooksS.sys_step in E.
  cbv beta zeta in E. destruct (_ : _ * _ * _) as [[? ?] ?] in E; inversion E; subst; cbn [ZHooksS.gs_log ZHooksS.gs_with].
  exists []. split; [reflexivity|]. split; [cbn; lia | apply HP].
Qed.

 
Lemma big_run_of_bigL : forall {A} (g : gzst) (m : GH -> SMG A) k P,
  (k <= if (gz_size g =? 0)%Z then 2 else 0)%nat -> gz_bigL k m P -> gz_big_run g m.
Proof.
  intros A g m k P Hk H garb gh a gh' L0 E. destruct (H garb gh a gh' E) as (es & L & N & _).
  unfold gz_bigok. rewrite L, L0, app_nil_r. lia.
Qed.

Lemma bigL_bind0 : forall {A B} (m : GH -> SMG A) (k : A -> GH -> SMG B) (P1 : A -> Prop) (P : B -> Prop),
  gz_bigL 0 m P1 -> (forall a, P1 a -> gz_bigL 0 (k a) P) ->
  gz_bigL 0 (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) P.
Proof. intros A B m k P1 P H1 H2. exact (bigL_bind 0 0 m k P1 P H1 H2). Qed.

 
 
 
Definition MSG_LEN_MAX : Z := 65513.

Lemma static_msgs_len :
  Z.of_nat (length MSG_OOM) <= MSG_LEN_MAX /\ Z.of_nat (length MSG_CORRUPT) <= MSG_LEN_MAX
  /\ Z.of_nat (length MSG_INTLEN) <= MSG_LEN_MAX.
Proof. vm_compute. repeat split; discriminate. Qed.

Lemma strerror_len : forall e, Z.of_nat (length (StrError.strerror_m e)) <= MSG_LEN_MAX.
Proof.
  intros e. unfold StrError.strerror_m.
  assert (H : forallb (fun s => Nat.leb (length (StrError.bytes_of_string s)) 65513) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [LT|GE].
  - pose proof (H _ (nth_In _ String.EmptyString LT)) as B. cbv beta in B. apply Nat.leb_le in B.
    unfold MSG_LEN_MAX. apply (Nat2Z.inj_le _ 65513) in B. exact B.
  - rewrite (nth_overflow _ _ GE). vm_compute. discriminate.
Qed.

 
Lemma msg_size_small : forall g s, Z.of_nat (length (gz_path g)) <= GzPathS.GZ_PATH_MAX ->
  Z.of_nat (length s) <= MSG_LEN_MAX -> bigc (gz_msg_size g s) = 0%nat.
Proof.
  intros g s P S. unfold bigc, gz_msg_size.
  destruct (Malloc.MMAP_THRESHOLD <=? _) eqn:E; [| reflexivity].
  apply Z.leb_le in E. unfold GzPathS.GZ_PATH_MAX, MSG_LEN_MAX, Malloc.MMAP_THRESHOLD in *. lia.
Qed.

 
 
 
Lemma bigL_gzerr : forall g err msg (P : gzst -> Prop),
  Z.of_nat (length (gz_path g)) <= GzPathS.GZ_PATH_MAX ->
  (forall s, msg = Some s -> Z.of_nat (length s) <= MSG_LEN_MAX) ->
  (forall alloc, P (gz_error_m g err msg alloc)) ->
  gz_bigL 0 (fun hk => GzErrorS.gz_error_h hk g err msg) P.
Proof.
  intros g err msg P PB MB HP. unfold GzErrorS.gz_error_h.
  apply (bigL_bind0 _ _ (fun _ => True)).
  { unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g).
    - apply bigL_free. exact I.
    - apply bigL_ret. exact I. }
  intros _ _. destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + apply bigL_ret. apply HP.
    + apply (bigL_bind0 _ _ (fun _ => True)).
      * apply bigL_malloc; [rewrite (msg_size_small g s PB (MB s eq_refl)); lia | intros; exact I].
      * intros r _. apply bigL_ret. apply HP.
  - apply bigL_ret. apply HP.
Qed.

 
 
 
Lemma bigL_try_free : forall o (P : unit -> Prop), P tt -> gz_bigL 0 (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o) P.
Proof. intros o P HP. unfold Deflate.try_free. destruct o; [apply bigL_zfree; exact HP | apply bigL_ret; exact HP]. Qed.

Lemma bigL_end_core : forall s (P : Z -> Prop), (forall r, P r) ->
  gz_bigL 0 (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s) P.
Proof.
  intros s P HP. unfold Deflate.deflateEnd_core.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_try_free; exact I| intros _ _].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_try_free; exact I| intros _ _].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_try_free; exact I| intros _ _].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_try_free; exact I| intros _ _].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zfree; exact I| intros _ _].
  apply bigL_ret. apply HP.
Qed.

Lemma bigL_dinit14 : forall zc level strategy (P : option DeflateState.deflate_state * ZRet -> Prop), (forall r, P r) ->
  gz_bigL 0 (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy) P.
Proof.
  intros zc level strategy P HP. unfold Api14.deflateInit2_14_m.
  match goal with |- context [if ?c then _ else _] => destruct c end; [apply bigL_ret; apply HP|].
  unfold Api14.dinit14_body.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zalloc; [vm_compute; lia | intros; exact I]|].
  intros r0 _. destruct r0 as [[b0 f0]|]; [| apply bigL_ret; apply HP].
  unfold Api14.dinit14_k1.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zalloc; [vm_compute; lia | intros; exact I]|].
  intros rw _. unfold Api14.dinit14_k2.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zalloc; [rewrite DeflInitLib.s_win_w_size; vm_compute; lia | intros; exact I]|].
  intros rp _. unfold Api14.dinit14_k3.
  apply (bigL_bind0 _ _ (fun _ => True));
    [apply bigL_zalloc; [rewrite DeflInitLib.s_prv_hash_size, DeflInitLib.s_win_hash_size; vm_compute; lia | intros; exact I]|].
  intros rh _. unfold Api14.dinit14_k4.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_zalloc; [rewrite DeflInitLib.s_lbs_lit_bufsize; vm_compute; lia | intros; exact I]|].
  intros rb _. unfold Api14.dinit14_k5.
  repeat match goal with
         | |- context [DeflateState.ds_window_blk ?s] => destruct (DeflateState.ds_window_blk s)
         | |- context [DeflateState.ds_prev_blk ?s] => destruct (DeflateState.ds_prev_blk s)
         | |- context [DeflateState.ds_head_blk ?s] => destruct (DeflateState.ds_head_blk s)
         | |- context [DeflateState.ds_pending_buf_blk ?s] => destruct (DeflateState.ds_pending_buf_blk s)
         end;
    try (destruct (Api14.deflateReset14 _); apply bigL_ret; apply HP);
    (apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_end_core; intros; exact I | intros _ _; apply bigL_ret; apply HP]).
Qed.

 
 
 
 
Definition gsame (g g' : gzst) : Prop := gz_path g' = gz_path g /\ gz_size g' = gz_size g /\ gz_want g' = gz_want g.
Lemma gsame_refl : forall g, gsame g g. Proof. intros g. split; [reflexivity | split; reflexivity]. Qed.
Lemma gsame_trans : forall g1 g2 g3, gsame g1 g2 -> gsame g2 g3 -> gsame g1 g3.
Proof. unfold gsame. intros g1 g2 g3 (A1 & B1 & C1) (A2 & B2 & C2). rewrite A2, B2, C2. auto. Qed.
Ltac gsr := first [apply gsame_refl | split; [reflexivity | split; reflexivity]].
Lemma gz_error_m_same : forall g err msg alloc, gsame g (gz_error_m g err msg alloc).
Proof. intros g err msg alloc. unfold gz_error_m. destruct msg; [destruct (err =? Z_MEM_ERROR); [|destruct alloc]|]; gsr. Qed.
Lemma in_adv_same : forall g ext k, gsame g (fst (in_adv g ext k)). Proof. intros. gsr. Qed.
Lemma defl_step_same : forall g ext flush, gsame g (fst (fst (fst (defl_step g ext flush)))).
Proof.
  intros g ext flush. unfold defl_step, in_adv. destruct (gz_strm g); try gsr.
  match goal with |- context [let '(_, _) := ?x in _] => destruct x end. cbn. gsr.
Qed.
Lemma reset_strm_same : forall g, gsame g (reset_strm g).
Proof.
  intros g. unfold reset_strm. destruct (gz_strm g); try gsr.
  match goal with |- context [let '(_, _) := ?x in _] => destruct x end. gsr.
Qed.
Definition pbound (g : gzst) : Prop := Z.of_nat (length (gz_path g)) <= GzPathS.GZ_PATH_MAX.
Lemma pbound_same : forall g g', gsame g g' -> pbound g -> pbound g'.
Proof. unfold gsame, pbound. intros g g' (A & _) P. rewrite A. exact P. Qed.

Lemma big_write0 : forall g bs, gz_bigL 0 (fun hk => write0 hk g bs) (fun r => gsame g (snd r)).
Proof.
  intros g bs. unfold write0.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_set_errno; exact I| intros _ _].
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_write; intros; exact I| intros r _].
  apply bigL_ret. cbn [snd]. gsr.
Qed.

Lemma big_wr_direct : forall fuel g ext, gz_bigL 0 (fun hk => wr_direct hk fuel g ext) (fun r => gsame g (snd (fst r))).
Proof.
  induction fuel as [|f IH]; intros g ext; cbn [wr_direct]; [apply bigL_ret; apply gsame_refl|].
  destruct (gz_avail_in g =? 0); [apply bigL_ret; apply gsame_refl|].
  apply (bigL_bind0 _ _ (fun r => gsame g (snd r))); [apply big_write0|].
  intros [r g1] S1. cbn [snd] in S1. destruct (r <? 0); [apply bigL_ret; exact S1|].
  pose proof (in_adv_same g1 ext r) as S2. destruct (in_adv g1 ext r) as [g2 e2]. cbn [fst] in S2.
  eapply bigL_weaken; [| | apply IH]; [lia| intros a Sa; eapply gsame_trans; [exact S1| eapply gsame_trans; [exact S2| exact Sa]]].
Qed.

Lemma big_wr_out : forall fuel g, gz_bigL 0 (fun hk => wr_out hk fuel g) (fun r => gsame g (snd r)).
Proof.
  induction fuel as [|f IH]; intros g; cbn [wr_out]; [apply bigL_ret; apply gsame_refl|].
  destruct (gz_next g <? ptr_off (gz_next_out g)); [| apply bigL_ret; apply gsame_refl].
  apply (bigL_bind0 _ _ (fun r => gsame g (snd r))); [apply big_write0|].
  intros [r g1] S1. cbn [snd] in S1. destruct (r <? 0); [apply bigL_ret; exact S1|].
  eapply bigL_weaken; [| | apply IH]; [lia| intros a Sa; eapply gsame_trans; [exact S1| eapply gsame_trans; [| exact Sa]]]. gsr.
Qed.

Lemma big_dloop : forall fuel g ext flush ret,
  gz_bigL 0 (fun hk => dloop hk fuel g ext flush ret) (fun r => gsame g (snd (fst r))).
Proof.
  induction fuel as [|f IH]; intros g ext flush ret; cbn [dloop]; [apply bigL_ret; apply gsame_refl|].
  apply (bigL_bind0 _ _ (fun og => gsame g (snd og))).
  { destruct (_ || _); [apply big_wr_out | apply bigL_ret; apply gsame_refl]. }
  intros [ok g1] S1. cbn [snd] in S1. destruct (negb ok); [apply bigL_ret; exact S1|].
  match goal with |- context [defl_step ?gg ext flush] => set (g2 := gg) end.
  assert (S2 : gsame g1 g2) by (unfold g2; destruct (gz_avail_out g1 =? 0); gsr).
  pose proof (defl_step_same g2 ext flush) as S3. destruct (defl_step g2 ext flush) as [[[g3 e3] rc] made].
  cbn [fst] in S3.
  destruct (rc =? ZW_STREAM_ERROR); [apply bigL_ret; cbn; eapply gsame_trans; [exact S1| eapply gsame_trans; eassumption]|].
  destruct (made =? 0); [apply bigL_ret; cbn; eapply gsame_trans; [exact S1| eapply gsame_trans; eassumption]|].
  eapply bigL_weaken; [| | apply IH]; [lia|].
  intros a Sa. eapply gsame_trans; [exact S1| eapply gsame_trans; [exact S2| eapply gsame_trans; [exact S3| exact Sa]]].
Qed.

Lemma big_werr : forall g, pbound g ->
  gz_bigL 0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (fun g' => gsame g g').
Proof.
  intros g PB. unfold werr.
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_errno; intros; exact I| intros e _].
  set (g1 := if e =? EAGAIN_W then gz_set_again 1 g else g).
  assert (S1 : gsame g g1) by (unfold g1; destruct (e =? EAGAIN_W); gsr).
  apply bigL_gzerr; [exact (pbound_same _ _ S1 PB)| intros s E; inversion E; apply strerror_len|].
  intros alloc. eapply gsame_trans; [exact S1| apply gz_error_m_same].
Qed.

 
Definition init_post (g : gzst) (r : Z * gzst) : Prop :=
  gz_path (snd r) = gz_path g /\ gz_want (snd r) = gz_want g /\ (fst r = -1 \/ gz_size (snd r) <> 0).

Lemma big_init : forall g, 2 <= gz_want g -> pbound g ->
  gz_bigL 2 (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (init_post g).
Proof.
  intros g W2 PB. unfold gz_init_m. cbv zeta.
  assert (EP : forall g1, gsame g g1 -> init_post g (-1, g1)) by (intros g1 (A & _ & C); split; [exact A| split; [exact C| left; reflexivity]]).
  assert (ER : forall msg, msg = Some MSG_OOM -> gz_bigL 0 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_MEM_ERROR msg)
                 (fun g1 => ZIface.sret (-1, g1))) (init_post g)).
  { intros msg ->. apply (bigL_bind0 _ _ (fun g1 => gsame g g1)).
    - apply bigL_gzerr; [exact PB| intros s E; inversion E; apply static_msgs_len| apply gz_error_m_same].
    - intros g1 S1. apply bigL_ret. apply EP. exact S1. }
  apply (bigL_bind 1 1 _ _ (fun _ => True)); [apply bigL_malloc; [unfold bigc; destruct (_ <=? _); lia| intros; exact I]|].
  intros ri _. destruct ri as [[bi fi]|]; [| eapply bigL_weaken; [| | apply ER; reflexivity]; [lia| auto]].
  destruct (negb (gz_direct g =? 0)).
  { apply bigL_ret. split; [reflexivity| split; [reflexivity| right; cbn; lia]]. }
  apply (bigL_bind 1 0 _ _ (fun _ => True)); [apply bigL_malloc; [unfold bigc; destruct (_ <=? _); lia| intros; exact I]|].
  intros ro _. destruct ro as [[bo fo]|].
  2:{ apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I| intros _ _]. apply ER; reflexivity. }
  apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_dinit14; intros; exact I|].
  intros [od zr] _. destruct od as [ds|].
  - destruct (zr_rc zr =? Z_OK).
    + apply bigL_ret. split; [reflexivity| split; [reflexivity| right; cbn; lia]].
    + apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I| intros _ _].
      apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I| intros _ _]. apply ER; reflexivity.
  - apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I| intros _ _].
    apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_free; exact I| intros _ _]. apply ER; reflexivity.
Qed.

Lemma big_comp_tail : forall g ext flush, pbound g ->
  gz_bigL 0 (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (fun r => gsame g (snd (fst r))).
Proof.
  intros g ext flush PB. unfold gz_comp_tail.
  destruct (_ && _ && _); [apply bigL_ret; apply gsame_refl|].
  set (g1 := if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)).
  assert (S1 : gsame g g1) by (unfold g1; destruct (gz_reset g =? 0); [gsr| eapply gsame_trans; [apply reset_strm_same| gsr]]).
  apply (bigL_bind0 _ _ (fun cg => gsame g1 (snd (fst cg)))); [apply big_dloop|].
  intros [[co g2] e2] S2. cbn [fst snd] in S2. assert (S12 : gsame g g2) by (eapply gsame_trans; eassumption).
  destruct co as [|ret|].
  - apply bigL_ret. cbn. destruct (flush =? ZW_FINISH); [eapply gsame_trans; [exact S12| gsr]| exact S12].
  - apply (bigL_bind0 _ _ (fun _ => True)); [apply bigL_errno; intros; exact I| intros e _].
    match goal with |- context [GzErrorS.gz_error_h _ ?gg ZW_ERRNO] => set (g3 := gg) end.
    assert (S3 : gsame g2 g3) by (unfold g3; destruct (e =? EAGAIN_W), (flush =? ZW_FINISH); try destruct (ret =? ZW_STREAM_END); gsr).
    apply (bigL_bind0 _ _ (fun g4 => gsame g3 g4)).
    + apply bigL_gzerr; [exact (pbound_same _ _ (gsame_trans _ _ _ S12 S3) PB)| intros s E; inversion E; apply strerror_len| apply gz_error_m_same].
    + intros g4 S4. apply bigL_ret. cbn. eapply gsame_trans; [exact S12| eapply gsame_trans; eassumption].
  - apply (bigL_bind0 _ _ (fun g4 => gsame g2 g4)).
    + apply bigL_gzerr; [exact (pbound_same _ _ S12 PB)| intros s E; inversion E; apply static_msgs_len| apply gz_error_m_same].
    + intros g4 S4. apply bigL_ret. cbn. eapply gsame_trans; eassumption.
Qed.

 
Definition comp_post (g g' : gzst) (code : Z) : Prop :=
  gz_path g' = gz_path g /\ gz_want g' = gz_want g
  /\ (gz_size g <> 0 -> gz_size g' = gz_size g) /\ (gz_size g = 0 -> code = -1 \/ gz_size g' <> 0).
Definition kb (g : gzst) : nat := if (gz_size g =? 0)%Z then 2%nat else 0%nat.

Lemma init_if_big : forall g, 2 <= gz_want g -> pbound g ->
  gz_bigL (kb g) (fun hk => if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
    (fun rg => comp_post g (snd rg) (fst rg)).
Proof.
  intros g W2 PB. unfold kb. destruct (gz_size g =? 0) eqn:E.
  - apply Z.eqb_eq in E. eapply bigL_weaken; [| | apply big_init; assumption]; [lia|].
    intros [r g1] (A & B & C). split; [exact A| split; [exact B| split; [intros N; congruence| intros _; exact C]]].
  - apply Z.eqb_neq in E. apply bigL_ret. split; [reflexivity| split; [reflexivity| split; [reflexivity| intros N; congruence]]].
Qed.

Lemma comp_post_go : forall g g1 g', comp_post g g1 0 -> gsame g1 g' -> comp_post g g' 0 /\ gz_size g1 <> 0.
Proof.
  unfold comp_post, gsame. intros g g1 g' (A & B & C & D) (A' & B' & C').
  assert (N : gz_size g1 <> 0) by (destruct (Z.eq_dec (gz_size g) 0) as [Z0|Z0]; [destruct (D Z0); [discriminate| assumption]| rewrite (C Z0); exact Z0]).
  split; [| exact N]. rewrite A', B', C'. split; [exact A| split; [exact B| split; [exact C| intros Z0; right; exact N]]].
Qed.
Lemma comp_post_any : forall g g1 g' c, comp_post g g1 0 -> gsame g1 g' -> comp_post g g' c.
Proof. intros g g1 g' c H S. destruct (comp_post_go _ _ _ H S) as ((A & B & C & D) & N). split; [exact A| split; [exact B| split; [exact C| intros Z0; right; destruct (D Z0) as [X|X]; [discriminate| exact X]]]]. Qed.
Lemma comp_post_fail : forall g g1, comp_post g g1 (-1) -> comp_post g g1 (-1).
Proof. auto. Qed.

Lemma comp_post_same : forall g g' c, gz_size g <> 0 -> comp_post g g' c -> gsame g g'.
Proof. intros g g' c N (A & B & C & _). split; [exact A| split; [exact (C N)| exact B]]. Qed.
Lemma kb_nz : forall g, gz_size g <> 0 -> kb g = 0%nat.
Proof. intros g N. unfold kb. destruct (gz_size g =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction| reflexivity]. Qed.
Lemma comp_post_ok : forall g g1 r0, comp_post g g1 r0 -> r0 <> -1 -> comp_post g g1 0 /\ gz_size g1 <> 0.
Proof.
  intros g g1 r0 (A & B & C & D) NE.
  assert (N : gz_size g1 <> 0) by (destruct (Z.eq_dec (gz_size g) 0) as [Z0|Z0];
    [destruct (D Z0); [contradiction| assumption]| rewrite (C Z0); exact Z0]).
  split; [split; [exact A| split; [exact B| split; [exact C| intros _; right; exact N]]]| exact N].
Qed.
Lemma comp_post_trans : forall g g1 g2 c, comp_post g g1 0 -> gz_size g1 <> 0 -> gsame g1 g2 -> comp_post g g2 c.
Proof. intros g g1 g2 c H _ S. exact (comp_post_any _ _ _ _ H S). Qed.

Lemma big_comp_x : forall g ext flush, 2 <= gz_want g -> pbound g ->
  gz_bigL (kb g) (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush)
    (fun r => comp_post g (snd (fst r)) (fst (fst r))).
Proof.
  intros g ext flush W2 PB. unfold gz_comp_x. rewrite <- (Nat.add_0_r (kb g)).
  apply (bigL_bind (kb g) 0 _ _ (fun rg => comp_post g (snd rg) (fst rg))); [apply init_if_big; assumption|].
  intros [r0 g1] P1. cbn [fst snd] in P1. cbv zeta.
  destruct (r0 =? -1) eqn:E0; [apply bigL_ret; cbn; apply Z.eqb_eq in E0; subst r0; exact P1|].
  apply Z.eqb_neq in E0. destruct (comp_post_ok _ _ _ P1 E0) as [P1' N1].
  assert (PB1 : pbound g1) by (unfold pbound; destruct P1 as (A & _); rewrite A; exact PB).
  destruct (negb (gz_direct g1 =? 0)).
  - apply (bigL_bind0 _ _ (fun og => gsame g1 (snd (fst og)))); [apply big_wr_direct|].
    intros [[ok g2] e2] S2. cbn [fst snd] in S2. destruct ok.
    + apply bigL_ret. cbn. exact (comp_post_any _ _ _ _ P1' S2).
    + apply (bigL_bind0 _ _ (fun g3 => gsame g2 g3)); [apply big_werr; exact (pbound_same _ _ S2 PB1)|].
      intros g3 S3. apply bigL_ret. cbn. exact (comp_post_any _ _ _ _ P1' (gsame_trans _ _ _ S2 S3)).
  - destruct (gz_finish g1 =? 0).
    + eapply bigL_weaken; [| | apply big_comp_tail; exact PB1]; [lia| intros r S; exact (comp_post_any _ _ _ _ P1' S)].
    + assert (S2 : gsame g1 (gz_set_finish 0 g1)) by gsr.
      destruct (_ && _).
      * eapply bigL_weaken; [| | apply big_comp_tail; exact (pbound_same _ _ S2 PB1)]; [lia|].
        intros r S. exact (comp_post_any _ _ _ _ P1' (gsame_trans _ _ _ S2 S)).
      * assert (S2' : gsame g1 (gz_set_avail_in 0 (gz_set_finish 0 g1))) by gsr.
        apply (bigL_bind0 _ _ (fun rf => gsame (gz_set_avail_in 0 (gz_set_finish 0 g1)) (snd (fst rf))));
          [apply big_comp_tail; exact (pbound_same _ _ S2' PB1)|].
        intros [[r1 g3] e3] S3. cbn [fst snd] in S3.
        assert (S4 : gsame g1 (gz_set_avail_in (gz_avail_in (gz_set_finish 0 g1)) g3))
          by (eapply gsame_trans; [exact S2'| eapply gsame_trans; [exact S3| gsr]]).
        destruct (r1 =? -1).
        -- apply bigL_ret. cbn. exact (comp_post_any _ _ _ _ P1' S4).
        -- eapply bigL_weaken; [| | apply big_comp_tail; exact (pbound_same _ _ S4 PB1)]; [lia|].
           intros r S. exact (comp_post_any _ _ _ _ P1' (gsame_trans _ _ _ S4 S)).
Qed.

Lemma big_comp_m : forall g flush, 2 <= gz_want g -> pbound g ->
  gz_bigL (kb g) (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (fun r => comp_post g (snd r) (fst r)).
Proof.
  intros g flush W2 PB. unfold gz_comp_m. rewrite <- (Nat.add_0_r (kb g)).
  apply (bigL_bind (kb g) 0 _ _ (fun r => comp_post g (snd (fst r)) (fst (fst r)))); [apply big_comp_x; assumption|].
  intros [[r g1] e] P. apply bigL_ret. exact P.
Qed.

 
Lemma big_comp_m0 : forall g flush, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (fun r => gsame g (snd r)).
Proof.
  intros g flush W2 PB N. rewrite <- (kb_nz g N). eapply bigL_weaken; [| | apply big_comp_m; assumption]; [lia|].
  intros r P. exact (comp_post_same _ _ _ N P).
Qed.
Lemma big_comp_x0 : forall g ext flush, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (fun r => gsame g (snd (fst r))).
Proof.
  intros g ext flush W2 PB N. rewrite <- (kb_nz g N). eapply bigL_weaken; [| | apply big_comp_x; assumption]; [lia|].
  intros r P. exact (comp_post_same _ _ _ N P).
Qed.
Lemma wpg : forall g g', gsame g g' -> 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  2 <= gz_want g' /\ pbound g' /\ gz_size g' <> 0.
Proof. intros g g' S W P N. destruct S as (A & B & C). split; [rewrite C; exact W| split; [unfold pbound; rewrite A; exact P| rewrite B; exact N]]. Qed.

Lemma big_zero_loop : forall fuel first g, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g) (fun r => gsame g (snd r)).
Proof.
  induction fuel as [|f IH]; intros first g W2 PB N; cbn [zero_loop]; [apply bigL_ret; apply gsame_refl|]. cbv zeta.
  match goal with |- context [gz_comp_m _ _ _ ?gg ZW_NO_FLUSH] => set (g1 := gg) end.
  assert (S1 : gsame g g1) by (unfold g1; destruct first; gsr).
  destruct (wpg _ _ S1 W2 PB N) as (W1 & P1 & N1).
  apply (bigL_bind0 _ _ (fun rg => gsame g1 (snd rg))); [apply big_comp_m0; assumption|].
  intros [r g2] S2. cbn [snd] in S2.
  match goal with |- context [if r =? -1 then _ else if gz_skip ?gg =? 0 then _ else _] => set (g3 := gg) end.
  assert (S3 : gsame g g3) by (unfold g3; eapply gsame_trans; [exact S1| eapply gsame_trans; [exact S2| gsr]]).
  destruct (r =? -1); [apply bigL_ret; cbn; eapply gsame_trans; [exact S3| gsr]|].
  destruct (gz_skip g3 =? 0); [apply bigL_ret; exact S3|].
  destruct (wpg _ _ S3 W2 PB N) as (W3 & P3 & N3).
  eapply bigL_weaken; [| | apply IH; assumption]; [lia| intros a Sa; exact (gsame_trans _ _ _ S3 Sa)].
Qed.

Lemma big_zero : forall g, 2 <= gz_want g -> pbound g ->
  gz_bigL (kb g) (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (fun r => comp_post g (snd r) (fst r)).
Proof.
  intros g W2 PB. unfold gz_zero_m. rewrite <- (Nat.add_0_r (kb g)).
  apply (bigL_bind (kb g) 0 _ _ (fun rg => comp_post g (snd rg) (fst rg))); [apply init_if_big; assumption|].
  intros [r0 g1] P1. cbn [fst snd] in P1.
  destruct (r0 =? -1) eqn:E0; [apply bigL_ret; cbn; apply Z.eqb_eq in E0; subst r0; exact P1|].
  apply Z.eqb_neq in E0. destruct (comp_post_ok _ _ _ P1 E0) as [P1' N1].
  assert (W1 : 2 <= gz_want g1) by (destruct P1 as (_ & B & _); rewrite B; exact W2).
  assert (PB1 : pbound g1) by (unfold pbound; destruct P1 as (A & _); rewrite A; exact PB).
  apply (bigL_bind0 _ _ (fun rg => gsame g1 (snd rg))).
  { destruct (gz_avail_in g1 =? 0); [apply bigL_ret; apply gsame_refl| apply big_comp_m0; assumption]. }
  intros [r1 g2] S2. cbn [snd] in S2.
  destruct (r1 =? -1); [apply bigL_ret; cbn; exact (comp_post_any _ _ _ _ P1' S2)|].
  destruct (wpg _ _ S2 W1 PB1 N1) as (W2' & P2 & N2).
  eapply bigL_weaken; [| | apply big_zero_loop; assumption]; [lia|].
  intros r S. exact (comp_post_any _ _ _ _ P1' (gsame_trans _ _ _ S2 S)).
Qed.

Lemma big_wbuf_loop : forall fuel g src len put, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) (fun _ => True).
Proof.
  induction fuel as [|f IH]; intros g src len put W2 PB N; cbn [wbuf_loop]; [apply bigL_ret; exact I|]. cbv zeta.
  destruct (_ =? 0); [apply bigL_ret; exact I|].
  match goal with |- context [gz_comp_m _ _ _ ?gg ZW_NO_FLUSH] => set (g1 := gg) end.
  assert (S1 : gsame g g1) by (unfold g1; destruct (gz_avail_in g =? 0); gsr).
  destruct (wpg _ _ S1 W2 PB N) as (W1 & P1 & N1).
  apply (bigL_bind0 _ _ (fun rg => gsame g1 (snd rg))); [apply big_comp_m0; assumption|].
  intros [r g2] S2. cbn [snd] in S2. destruct (r =? -1); [apply bigL_ret; exact I|].
  destruct (wpg _ _ (gsame_trans _ _ _ S1 S2) W2 PB N) as (W3 & P3 & N3).
  apply IH; assumption.
Qed.

Lemma big_wdir_loop : forall fuel g src len put, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put) (fun _ => True).
Proof.
  induction fuel as [|f IH]; intros g src len put W2 PB N; cbn [wdir_loop]; [apply bigL_ret; exact I|]. cbv zeta.
  assert (S1 : gsame g (gz_set_avail_in (Z.min UINT_MAX len) g)) by gsr.
  destruct (wpg _ _ S1 W2 PB N) as (W1 & P1 & N1).
  apply (bigL_bind0 _ _ (fun rg => gsame (gz_set_avail_in (Z.min UINT_MAX len) g) (snd (fst rg)))); [apply big_comp_x0; assumption|].
  intros [[r g2] s2] S2. cbn [fst snd] in S2.
  destruct (r =? -1); [apply bigL_ret; exact I|].
  destruct (_ =? 0); [apply bigL_ret; exact I|].
  assert (S3 : gsame g (gz_set_pos (SysState.s64 (gz_pos g2 + (Z.min UINT_MAX len - gz_avail_in g2))) g2))
    by (eapply gsame_trans; [exact S1| eapply gsame_trans; [exact S2| gsr]]).
  destruct (wpg _ _ S3 W2 PB N) as (W3 & P3 & N3). apply IH; assumption.
Qed.

Lemma big_write : forall g a src len, 2 <= gz_want g -> pbound g ->
  gz_bigL (kb g) (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (fun _ => True).
Proof.
  intros g a src len W2 PB. unfold gz_write_m.
  destruct (len =? 0); [apply bigL_ret; exact I|]. rewrite <- (Nat.add_0_r (kb g)).
  apply (bigL_bind (kb g) 0 _ _ (fun rg => comp_post g (snd rg) (fst rg))); [apply init_if_big; assumption|].
  intros [r0 g1] P1. cbn [fst snd] in P1.
  destruct (r0 =? -1) eqn:E0; [apply bigL_ret; exact I|].
  apply Z.eqb_neq in E0. destruct (comp_post_ok _ _ _ P1 E0) as [P1' N1].
  assert (W1 : 2 <= gz_want g1) by (destruct P1 as (_ & B & _); rewrite B; exact W2).
  assert (PB1 : pbound g1) by (unfold pbound; destruct P1 as (A & _); rewrite A; exact PB).
  apply (bigL_bind0 _ _ (fun rg => gsame g1 (snd rg))).
  { destruct (gz_skip g1 =? 0); [apply bigL_ret; apply gsame_refl|].
    rewrite <- (kb_nz g1 N1). eapply bigL_weaken; [| | apply big_zero; assumption]; [lia| intros r P; exact (comp_post_same _ _ _ N1 P)]. }
  intros [r1 g2] S2. cbn [snd] in S2. destruct (r1 =? -1); [apply bigL_ret; exact I|].
  destruct (wpg _ _ S2 W1 PB1 N1) as (W2' & P2 & N2).
  destruct (len <? gz_size g2); [apply big_wbuf_loop; assumption|].
  apply (bigL_bind0 _ _ (fun rg => gsame g2 (snd rg))).
  { destruct (gz_avail_in g2 =? 0); [apply bigL_ret; apply gsame_refl| apply big_comp_m0; assumption]. }
  intros [r2 g3] S3. cbn [snd] in S3. destruct (r2 =? -1); [apply bigL_ret; exact I|].
  assert (S4 : gsame g2 (gz_set_next_in (GpAt a) g3)) by (eapply gsame_trans; [exact S3| gsr]).
  destruct (wpg _ _ S4 W2' P2 N2) as (W4 & P4 & N4). apply big_wdir_loop; assumption.
Qed.

Lemma wokw_facts : forall g, GzWriteRun.gz_wokw g -> 2 <= gz_want g /\ pbound g.
Proof. intros g ((_ & W & _) & (_ & _ & P)). split; [lia| exact P]. Qed.

Lemma gzerr_ok_none : forall g, pbound g ->
  gz_bigL 0 (fun hk => GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => gsame g g1).
Proof. intros g PB. apply bigL_gzerr; [exact PB| intros s E; discriminate| apply gz_error_m_same]. Qed.

Lemma put_msgs_len : Z.of_nat (length GzPut_m.MSG_SIZET) <= MSG_LEN_MAX /\ Z.of_nat (length GzPut_m.MSG_STRINT) <= MSG_LEN_MAX.
Proof. vm_compute. split; discriminate. Qed.

Lemma big_err_ret : forall {A} g err s (v : A) (P : A * gzst -> Prop), pbound g -> Z.of_nat (length s) <= MSG_LEN_MAX ->
  (forall g1, P (v, g1)) ->
  gz_bigL 0 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (v, g1))) P.
Proof.
  intros A g err s v P PB L HP. apply (bigL_bind0 _ _ (fun _ => True)).
  - apply bigL_gzerr; [exact PB| intros s' E; inversion E; subst; exact L| intros; exact I].
  - intros g1 _. apply bigL_ret. apply HP.
Qed.

 
 
 
Theorem gz_init_big : gz_init_big_stmt.
Proof.
  intros g WK S0. destruct (wokw_facts g WK) as [W2 PB].
  apply (big_run_of_bigL g _ 2 (init_post g)); [rewrite S0; cbn; lia| apply big_init; assumption].
Qed.

Theorem gz_comp_big : gz_comp_big_stmt.
Proof.
  intros g flush WK _. destruct (wokw_facts g WK) as [W2 PB].
  apply (big_run_of_bigL g _ (kb g) (fun r => comp_post g (snd r) (fst r))); [unfold kb; lia| apply big_comp_m; assumption].
Qed.

Theorem gz_zero_big : gz_zero_big_stmt.
Proof.
  intros g WK _. destruct (wokw_facts g WK) as [W2 PB].
  apply (big_run_of_bigL g _ (kb g) (fun r => comp_post g (snd r) (fst r))); [unfold kb; lia| apply big_zero; assumption].
Qed.

Theorem gz_write_big : gz_write_big_stmt.
Proof.
  intros g a src len WK _ _ _. destruct (wokw_facts g WK) as [W2 PB].
  apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; lia| apply big_write; assumption].
Qed.

Theorem gzwrite_big : gzwrite_big_stmt.
Proof.
  intros g a src len WK _ _. apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; lia|].
  unfold gzwrite_m. destruct (_ || _) eqn:EG; [apply bigL_ret; exact I|].
  assert (MW : gz_mode g = GZ_WRITE) by (destruct (gz_mode g =? GZ_WRITE) eqn:E; [apply Z.eqb_eq; exact E| cbn in EG; discriminate]).
  destruct (wokw_facts g (WK MW)) as [W2 PB]. rewrite <- (Nat.add_0_l (kb g)).
  apply (bigL_bind 0 (kb g) _ _ (fun g1 => gsame g g1)); [apply gzerr_ok_none; exact PB|].
  intros g1 S1. destruct (2147483648 <=? len).
  - eapply bigL_weaken with (k := 0%nat) (P := fun _ => True); [lia| auto| apply (big_err_ret g1 _ _ _ (fun _ => True)); [exact (pbound_same _ _ S1 PB)| apply static_msgs_len| intros; exact I]].
  - assert (KB : kb g1 = kb g) by (unfold kb; destruct S1 as (_ & B & _); rewrite B; reflexivity). rewrite <- KB.
    apply big_write; [destruct S1 as (_ & _ & C); rewrite C; exact W2| exact (pbound_same _ _ S1 PB)].
Qed.

Lemma guard_mode : forall g, GzPut_m.gz_guard_w g = true -> gz_mode g = GZ_WRITE.
Proof. intros g H. unfold GzPut_m.gz_guard_w in H. apply andb_prop in H. destruct H as [H _]. apply Z.eqb_eq. exact H. Qed.

Theorem gzfwrite_big : gzfwrite_big_stmt.
Proof.
  intros g a src size nitems WK _ _ _ _. apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; lia|].
  unfold GzPut_m.gzfwrite_m. destruct (GzPut_m.gz_guard_w g) eqn:EG; [| apply bigL_ret; exact I]. cbn [negb].
  destruct (wokw_facts g (WK (guard_mode g EG))) as [W2 PB]. rewrite <- (Nat.add_0_l (kb g)).
  apply (bigL_bind 0 (kb g) _ _ (fun g1 => gsame g g1)); [apply gzerr_ok_none; exact PB|].
  intros g1 S1. destruct (_ && _).
  - eapply bigL_weaken with (k := 0%nat) (P := fun _ => True); [lia| auto| apply (big_err_ret g1 _ _ _ (fun _ => True)); [exact (pbound_same _ _ S1 PB)| apply put_msgs_len| intros; exact I]].
  - cbv zeta. destruct (size * nitems =? 0); [apply bigL_ret; exact I|]. rewrite <- (Nat.add_0_r (kb g)).
    assert (KB : kb g1 = kb g) by (unfold kb; destruct S1 as (_ & B & _); rewrite B; reflexivity). rewrite <- KB.
    apply (bigL_bind (kb g1) 0 _ _ (fun _ => True)).
    + apply big_write; [destruct S1 as (_ & _ & C); rewrite C; exact W2| exact (pbound_same _ _ S1 PB)].
    + intros [p g2] _. apply bigL_ret. exact I.
Qed.

Theorem gzputs_big : gzputs_big_stmt.
Proof.
  intros g a str WK _. apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; lia|].
  unfold GzPut_m.gzputs_m. destruct (GzPut_m.gz_guard_w g) eqn:EG; [| apply bigL_ret; exact I]. cbn [negb].
  destruct (wokw_facts g (WK (guard_mode g EG))) as [W2 PB]. rewrite <- (Nat.add_0_l (kb g)).
  apply (bigL_bind 0 (kb g) _ _ (fun g1 => gsame g g1)); [apply gzerr_ok_none; exact PB|].
  intros g1 S1. cbv zeta. destruct (2147483648 <=? zlen str).
  - eapply bigL_weaken with (k := 0%nat) (P := fun _ => True); [lia| auto| apply (big_err_ret g1 _ _ _ (fun _ => True)); [exact (pbound_same _ _ S1 PB)| apply put_msgs_len| intros; exact I]].
  - rewrite <- (Nat.add_0_r (kb g)).
    assert (KB : kb g1 = kb g) by (unfold kb; destruct S1 as (_ & B & _); rewrite B; reflexivity). rewrite <- KB.
    apply (bigL_bind (kb g1) 0 _ _ (fun _ => True)).
    + apply big_write; [destruct S1 as (_ & _ & C); rewrite C; exact W2| exact (pbound_same _ _ S1 PB)].
    + intros [p g2] _. apply bigL_ret. exact I.
Qed.

Theorem gzputc_big : gzputc_big_stmt.
Proof.
  intros g a c WK. apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; lia|].
  unfold GzPut_m.gzputc_m. destruct (GzPut_m.gz_guard_w g) eqn:EG; [| apply bigL_ret; exact I]. cbn [negb].
  destruct (wokw_facts g (WK (guard_mode g EG))) as [W2 PB]. rewrite <- (Nat.add_0_l (kb g)).
  apply (bigL_bind 0 (kb g) _ _ (fun g1 => gsame g g1)); [apply gzerr_ok_none; exact PB|].
  intros g1 S1.
  assert (KB : kb g1 = kb g) by (unfold kb; destruct S1 as (_ & B & _); rewrite B; reflexivity). rewrite <- KB.
  assert (W1 : 2 <= gz_want g1) by (destruct S1 as (_ & _ & C); rewrite C; exact W2).
  assert (PB1 : pbound g1) by exact (pbound_same _ _ S1 PB).
  destruct (gz_skip g1 =? 0).
  - rewrite <- (Nat.add_0_l (kb g1)).
    apply (bigL_bind 0 (kb g1) _ _ (fun rg => rg = (0, g1))); [apply bigL_ret; reflexivity|].
    intros rg E; subst rg. cbv beta iota. replace (0 =? -1) with false by reflexivity.
    rewrite <- (Nat.add_0_r (kb g1)).
    apply (bigL_bind (kb g1) 0 _ _ (fun _ => True)); [apply big_write; assumption| intros [p g3] _; apply bigL_ret; exact I].
  - rewrite <- (Nat.add_0_r (kb g1)).
    apply (bigL_bind (kb g1) 0 _ _ (fun rg => comp_post g1 (snd rg) (fst rg))); [apply big_zero; assumption|].
    intros [z g2] P2. cbn [fst snd] in P2. destruct (z =? -1) eqn:EZ; [apply bigL_ret; exact I|].
    apply Z.eqb_neq in EZ. destruct (comp_post_ok _ _ _ P2 EZ) as [P2' N2].
    assert (W3 : 2 <= gz_want g2) by (destruct P2 as (_ & B & _); rewrite B; exact W1).
    assert (PB3 : pbound g2) by (unfold pbound; destruct P2 as (A & _); rewrite A; exact PB1).
    eapply bigL_weaken with (k := (kb g2 + 0)%nat) (P := fun _ => True); [rewrite (kb_nz g2 N2); lia| intros; exact I|].
    apply (bigL_bind (kb g2) 0 _ _ (fun _ => True)); [apply big_write; assumption| intros [p g3] _; apply bigL_ret; exact I].
Qed.
