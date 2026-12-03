(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysReach GzOpenM GzDopenM GzSeekM GzqS GzqM GzErrorS
     StrError GzWrite_m GzPut_m GzFlushM GzSetparamsM GzPrintf_m GzBufferS GzSysKeep GzSysKeepW GzParamsKeepS GzEAKeepLoad DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Definition gz_EA (g : gzst) : Prop := OIdef.GzEA g.

 
Definition gz_EA_local (g : gzst) : Prop :=
  GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0.
Check (eq_refl : gz_EA_local = OIdef.GzEA).
Lemma gz_EA_local_GzEA : gz_EA_local = OIdef.GzEA.
Proof. reflexivity. Qed.

Definition gz_EA_R (g : gzst) : Prop := gz_mode g = GZ_READ -> gz_EA g.

 
Lemma gz_EA_R_OI_EA : forall g, gz_EA_R g <-> OIdef.OI_EA (DslZlibS.ZO_gz g).
Proof. intros g. reflexivity. Qed.

Definition gz_eakeep {A} (g : gzst) (out : A -> gzst) (m : GH -> SMG A) : Prop :=
  gz_EA_R g -> forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> gz_EA_R (out a).

 
Definition gz_eaf (g : gzst) : Z * Z * Z * Z * Z := (gz_mode g, gz_how g, gz_eof g, gz_again g, gz_avail_in g).

Lemma gz_EA_again0 : forall g, gz_again g = 0 -> gz_EA g.
Proof. intros g H _ _. left. exact H. Qed.

Lemma gz_EA_eof0 : forall g, gz_eof g = 0 -> gz_EA g.
Proof. intros g H _ E. contradiction. Qed.

Lemma gz_EA_R_of_EA : forall g, gz_EA g -> gz_EA_R g.
Proof. intros g H _. exact H. Qed.

Lemma gz_EA_R_eaf : forall g g', gz_eaf g' = gz_eaf g -> gz_EA_R g -> gz_EA_R g'.
Proof.
  intros g g' E H M. unfold gz_eaf in E. injection E as Em Eh Ee Ea Ei.
  unfold gz_EA, OIdef.GzEA. rewrite Eh, Ee, Ea, Ei. rewrite Em in M. exact (H M).
Qed.

Lemma gz_opened_EA : forall self pblk path gm fd start, gz_EA (gz_opened self pblk path gm fd start).
Proof. intros. apply gz_EA_again0. reflexivity. Qed.

Lemma gz_reset_m_EA : forall g, gz_EA (gz_reset_m g).
Proof. intros g. apply gz_EA_again0. reflexivity. Qed.

Lemma gz_error_m_eaf : forall g e m a, gz_eaf (gz_error_m g e m a) = gz_eaf g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [| destruct a]|]; reflexivity. Qed.

 
 
 
Definition gz_res {A} (Q : A -> Prop) (m : GH -> SMG A) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> Q a.

Lemma gz_res_T : forall {A} (m : GH -> SMG A), gz_res (fun _ => True) m.
Proof. intros A m garb gh a gh' _. exact I. Qed.

Lemma gz_res_ret : forall {A} (Q : A -> Prop) (a : A), Q a -> gz_res Q (fun _ => ZIface.sret a).
Proof. intros A Q a H garb gh a' gh' E. unfold ZIface.sret in E. inversion E; subst. exact H. Qed.

Lemma gz_res_bind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (m : GH -> SMG A) (k : A -> GH -> SMG B),
  gz_res Q1 m -> (forall a, Q1 a -> gz_res Q (k a)) -> gz_res Q (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B Q1 Q m k Hm Hk garb gh b gh2 E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]| | |] eqn:E1; cbn in E; try discriminate.
  exact (Hk a (Hm garb gh a gh1 E1) garb gh1 b gh2 E).
Qed.

Lemma gz_res_impl : forall {A} (Q1 Q : A -> Prop) (m : GH -> SMG A), gz_res Q1 m -> (forall a, Q1 a -> Q a) -> gz_res Q m.
Proof. intros A Q1 Q m H I garb gh a gh' E. exact (I a (H garb gh a gh' E)). Qed.

Lemma gz_eakeep_of_res : forall {A} g (out : A -> gzst) (m : GH -> SMG A),
  (gz_EA_R g -> gz_res (fun a => gz_EA_R (out a)) m) -> gz_eakeep g out m.
Proof. intros A g out m H EA. exact (H EA). Qed.

#[local] Ltac bindT := apply (gz_res_bind (fun _ => True)); [apply gz_res_T| intros ? _].

 
Lemma gz_error_h_eaf : forall g e m, gz_res (fun g' => gz_eaf g' = gz_eaf g) (fun hk => GzErrorS.gz_error_h hk g e m).
Proof.
  intros g e m. unfold GzErrorS.gz_error_h. bindT.
  destruct m as [s|]; cbv beta iota.
  - destruct (e =? Z_MEM_ERROR); cbv beta iota; [apply gz_res_ret; apply gz_error_m_eaf|].
    bindT. apply gz_res_ret. apply gz_error_m_eaf.
  - apply gz_res_ret. apply gz_error_m_eaf.
Qed.

 
 
 
#[local] Abbreviation OPQ := (fun r : option gzst => forall g', r = Some g' -> gz_EA g').

Lemma gz_open_tail_EA : forall self pblk path gm fd, gz_res OPQ (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd).
Proof.
  intros self pblk path gm fd. unfold GzOpenM.gz_open_tail.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { bindT. apply gz_res_ret. intros g' E. injection E as <-. apply gz_opened_EA. }
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { bindT. apply gz_res_ret. intros g' E. injection E as <-. apply gz_opened_EA. }
  apply gz_res_ret. intros g' E. injection E as <-. apply gz_opened_EA.
Qed.

Lemma gz_open_m_EA : forall path fd mode, gz_res OPQ (fun hk => GzOpenM.gz_open_m hk path fd mode).
Proof.
  intros path fd mode. unfold GzOpenM.gz_open_m. bindT.
  lazymatch goal with |- gz_res _ (fun hk => match ?r with _ => _ end) => destruct r as [[self x]|] end; cbv beta iota;
    [| apply gz_res_ret; intros g' E; discriminate E].
  destruct (gz_mode_of mode) as [gm|]; cbv beta iota.
  2: { bindT. apply gz_res_ret. intros g' E; discriminate E. }
  bindT.
  lazymatch goal with |- gz_res _ (fun hk => match ?r with _ => _ end) => destruct r as [[pblk y]|] end; cbv beta iota.
  2: { bindT. apply gz_res_ret. intros g' E; discriminate E. }
  destruct (fd =? -1); cbv beta iota.
  - bindT. lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
    + bindT. bindT. apply gz_res_ret. intros g' E; discriminate E.
    + apply gz_open_tail_EA.
  - bindT. apply gz_open_tail_EA.
Qed.

Lemma gzopen_m_EA : forall path mode, gz_res OPQ (fun hk => GzOpenM.gzopen_m hk path mode).
Proof. intros path mode. exact (gz_open_m_EA path (-1) mode). Qed.

Lemma gzdopen_m_EA : forall fd mode, gz_res OPQ (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof.
  intros fd mode. unfold GzDopenM.gzdopen_m.
  destruct (fd <? 0); cbv beta iota; [apply gz_res_ret; intros g' E; discriminate E|].
  bindT.
  lazymatch goal with |- gz_res _ (fun hk => match ?r with _ => _ end) => destruct r as [[pb x]|] end; cbv beta iota;
    [| apply gz_res_ret; intros g' E; discriminate E].
  apply (gz_res_bind OPQ); [apply gz_open_m_EA| intros r Hr]. bindT. apply gz_res_ret. exact Hr.
Qed.

 
 
 
Lemma gzrewind_m_eakeep : forall g, gz_eakeep g snd (fun hk => GzSeekM.gzrewind_m hk g).
Proof.
  intros g. apply gz_eakeep_of_res. intros H. unfold GzSeekM.gzrewind_m.
  destruct (GzSeekM.gzrewind_ok g); cbv beta iota; [| apply gz_res_ret; exact H].
  bindT. lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota;
    [apply gz_res_ret; exact H|].
  bindT. apply gz_res_ret. apply gz_EA_R_of_EA. apply gz_reset_m_EA.
Qed.

Lemma gz_seek_tail_eaf : forall g pos, gz_eaf (snd (GzSeekM.gz_seek_tail g pos)) = gz_eaf g.
Proof. intros g pos. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); reflexivity. Qed.

Lemma gzseek_m_eakeep : forall g offset whence, gz_eakeep g snd (fun hk => GzSeekM.gzseek_m hk g offset whence).
Proof.
  intros g offset whence. apply gz_eakeep_of_res. intros H. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [|disp pos|pos|pos]; cbv beta iota.
  - apply gz_res_ret. exact H.
  - bindT. lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota;
      [apply gz_res_ret; exact H|].
    bindT. apply gz_res_ret. apply gz_EA_R_of_EA. apply gz_EA_eof0. reflexivity.
  - apply (gz_res_bind (fun p : Z * gzst => gz_EA_R (snd p))); [exact (gzrewind_m_eakeep g H)|].
    intros [rr g1] H1. cbv beta iota. cbn [snd] in H1.
    destruct (rr =? -1); cbv beta iota; [apply gz_res_ret; exact H1|].
    apply gz_res_ret. exact (gz_EA_R_eaf g1 _ (gz_seek_tail_eaf g1 pos) H1).
  - apply gz_res_ret. exact (gz_EA_R_eaf g _ (gz_seek_tail_eaf g pos) H).
Qed.

Lemma gz_clearerr_eof_EA_R : forall g, gz_EA_R g -> gz_EA_R (GzqS.gz_clearerr_eof g).
Proof.
  intros g H. unfold GzqS.gz_clearerr_eof.
  destruct (gz_mode g =? GZ_READ); [apply gz_EA_R_of_EA; apply gz_EA_eof0; reflexivity| exact H].
Qed.

Lemma gzclearerr_hm_eakeep : forall g, gz_eakeep g (fun g' => g') (fun hk => GzqM.gzclearerr_hm hk g).
Proof.
  intros g. apply gz_eakeep_of_res. intros H. unfold GzqM.gzclearerr_hm.
  destruct (GzqS.gz_valid g); cbv beta iota; [| apply gz_res_ret; exact H].
  apply (gz_res_impl _ _ _ (gz_error_h_eaf (GzqS.gz_clearerr_eof g) Z_OK None)).
  intros g' E. exact (gz_EA_R_eaf _ g' E (gz_clearerr_eof_EA_R g H)).
Qed.

 
 
 
Lemma gzdirect_looks_not_copy : forall g, GzqS.gzdirect_looks g = true -> gz_how g <> COPY.
Proof.
  intros g L. unfold GzqS.gzdirect_looks in L.
  apply andb_prop in L as [L _]. apply andb_prop in L as [_ L]. apply Z.eqb_eq in L.
  rewrite L. unfold LOOK, COPY. discriminate.
Qed.

Lemma gzdirect_hm_eakeep : forall g, gz_eakeep g snd (fun hk => GzqM.gzdirect_hm hk g).
Proof.
  intros g. apply gz_eakeep_of_res. intros H. unfold GzqM.gzdirect_hm.
  apply (gz_res_bind gz_EA_R); [| intros g1 H1; apply gz_res_ret; exact H1].
  destruct (GzqS.gzdirect_looks g) eqn:L; cbv beta iota; [| apply gz_res_ret; exact H].
  apply (gz_res_bind (fun rg : Z * gzst => gz_EA_R (snd rg))).
  - intros garb gh r gh' E.
    exact (GzEAKeepLoad.rd_look_ear GZ_READ StrError.strerror_m (ZHooksS.hooksS garb) g gh r gh'
             (gzdirect_looks_not_copy g L) H E).
  - intros rg Hrg. apply gz_res_ret. exact (GzEAKeepLoad.skip_have_ear GZ_READ (snd rg) Hrg).
Qed.

 
 
 
 
Lemma eakeep_write : forall {X} g (m : GH -> SMG (X * gzst)),
  SysReach.gz_runkeep (gz_mode g) snd m ->
  (gz_mode g = GZ_READ -> forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> snd a = g) ->
  gz_eakeep g snd m.
Proof.
  intros X g m RK G H garb gh a gh' E M.
  pose proof (proj2 (RK garb gh a gh' E)) as Mo. rewrite Mo in M.
  rewrite (G M garb gh a gh' E). exact (H M).
Qed.

 
Lemma not_write_of_read : forall g, gz_mode g = GZ_READ -> (gz_mode g =? GZ_WRITE) = false.
Proof. intros g M. rewrite M. reflexivity. Qed.

#[local] Ltac guard_ret M :=
  let E := fresh "Erun" in
  intros ? ? ? ? E; cbv beta in E;
  repeat match type of E with context [gz_mode ?g =? GZ_WRITE] => rewrite (not_write_of_read g M) in E end;
  cbn [negb orb andb] in E; unfold ZIface.sret in E; inversion E; reflexivity.

Lemma gzwrite_m_eakeep : forall g a src len,
  gz_eakeep g snd (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof.
  intros g a src len. apply eakeep_write; [exact (GzSysKeep.gz_runkeep_gzwrite_m StrError.strerror_m g a src len)|].
  intros M. unfold GzWrite_m.gzwrite_m. guard_ret M.
Qed.

Lemma gzfwrite_m_eakeep : forall g a src size nitems,
  gz_eakeep g snd (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
Proof.
  intros g a src size nitems. apply eakeep_write; [exact (GzSysKeepW.gz_runkeep_gzfwrite_m g a src size nitems)|].
  intros M. unfold GzPut_m.gzfwrite_m, GzPut_m.gz_guard_w. guard_ret M.
Qed.

Lemma gzputc_m_eakeep : forall g a c, gz_eakeep g snd (fun hk => GzPut_m.gzputc_m hk g a c).
Proof.
  intros g a c. apply eakeep_write; [exact (GzSysKeepW.gz_runkeep_gzputc_m g a c)|].
  intros M. unfold GzPut_m.gzputc_m, GzPut_m.gz_guard_w. guard_ret M.
Qed.

Lemma gzputs_m_eakeep : forall g a str, gz_eakeep g snd (fun hk => GzPut_m.gzputs_m hk g a str).
Proof.
  intros g a str. apply eakeep_write; [exact (GzSysKeepW.gz_runkeep_gzputs_m g a str)|].
  intros M. unfold GzPut_m.gzputs_m, GzPut_m.gz_guard_w. guard_ret M.
Qed.

Lemma gzflush_m_eakeep : forall g flush, gz_eakeep g snd (fun hk => GzFlushM.gzflush_m hk g flush).
Proof.
  intros g flush. apply eakeep_write; [exact (GzSysKeepW.gz_runkeep_gzflush_m g flush)|].
  intros M. unfold GzFlushM.gzflush_m. guard_ret M.
Qed.

Lemma gzsetparams_m_eakeep : forall g level strategy,
  gz_eakeep g snd (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy).
Proof.
  intros g level strategy. apply eakeep_write.
  - exact (GzParamsKeepS.gzsetparams_m_runkeep_of (fun g0 => GzSysKeep.gz_runkeep_gz_zero_m StrError.strerror_m g0)
             (fun g0 fl => GzSysKeep.gz_runkeep_gz_comp_m StrError.strerror_m g0 fl) g level strategy).
  - intros M. unfold GzSetparamsM.gzsetparams_m. guard_ret M.
Qed.

Lemma gzprintf_x_eakeep : forall g fmt args, gz_eakeep g snd (fun hk => GzPrintf_m.gzprintf_x hk g fmt args).
Proof.
  intros g fmt args. apply eakeep_write; [exact (GzSysKeepW.gz_runkeep_gzprintf_x g fmt args)|].
  intros M. unfold GzPrintf_m.gzprintf_x.
  lazymatch goal with |- context [match ?x with _ => _ end] => destruct x as [[ps r]|] end;
    unfold GzPrintf_m.gzvprintf_x; guard_ret M.
Qed.

 
 
 
Lemma gzbuffer_m_eaf : forall g sz, gz_eaf (snd (GzBufferS.gzbuffer_m g sz)) = gz_eaf g.
Proof.
  intros g sz. unfold GzBufferS.gzbuffer_m.
  repeat (lazymatch goal with |- context [if ?c then _ else _] => destruct c end); reflexivity.
Qed.

Lemma gzbuffer_m_EA_R : forall g sz, gz_EA_R g -> gz_EA_R (snd (GzBufferS.gzbuffer_m g sz)).
Proof. intros g sz H. exact (gz_EA_R_eaf g _ (gzbuffer_m_eaf g sz) H). Qed.
