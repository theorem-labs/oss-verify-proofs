(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA GzStateBlkA GzReadRun GzRunS GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_model GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzKeepTransAU
  GzDpostMonoAU GzDpostSeqAU GzPostFoldAU GzFpKeepSAU GzRclientInstSAU
  GzCallInstFkSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetcIdleAU GzipGetcCallerAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module F := GzipGetsNativeFetchAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation block := (AsanCtrl.aptr*Z*Z)%type.
Local Notation state := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation window d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io n a).
Section Caller.
Context {rc:runConstT}.
Lemma kept_owned D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h :
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> GzStateBlkA.gz_in_heapA (table d lib) g lib ->
  lbl_relA (DState.d_blocks dx) libx -> GzStateBlkA.gz_in_heapA (table dx libx) h libx ->
  gz_self h=gz_self g -> F.fresh_blocks d dx -> F.kept_blocks d dx g ->
  GzCallAU.gz_bkeepA d dx lib (fp d lib p g).
Proof.
  intros [base extra] hand end_rel (_ & member & _) self new old x e named.
  pose proof base as (ah & relation & _). pose proof extra as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ids & _) & _).
  destruct (old x e named) as [same|owned];[now left|].
  destruct (N.eq_dec x (gz_self g)) as [is_self|other].
  - left. assert (found:In x (gz_blks h)) by (rewrite is_self,<-self;now left).
    destruct (member x found) as (k & key & _). pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ end_rel key) as latest.
    destruct (new x _ latest) as [eqn|recent];[congruence|].
    pose proof ((proj1 (Forall_forall _ _) ids) (x,e) (GzLiftSeqP.gzl_lookup_in _ _ _ named)) as earlier;cbn [fst] in earlier;lia.
  - right. intros k listed ptr a inside. right.
    destruct ((proj1 (proj2 hand)) x owned) as (j & key & included).
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation key) as entry.
    assert (shared:fst (fst j)=fst (fst k)) by (rewrite named in entry;injection entry as ->;symmetry;exact ptr).
    assert (j=k).
    { eapply (C.gzc_aheap_id_eqA AI L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m);[exact ah| | |exact shared];
        apply in_or_app;left;apply in_map,in_or_app;now right. }
    subst j. exists x,k. exact (conj owned (conj other (conj key inside))).
Qed.

Lemma kept D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h :
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  lbl_relA (DState.d_blocks dx) libx -> GzStateBlkA.gz_in_heapA (table dx libx) h libx ->
  gz_self h=gz_self g -> F.fresh_blocks d dx -> F.kept_blocks d dx g ->
  GzCallAU.gz_bkeepA d dx lib (fp d lib p g).
Proof.
  intros before hand;exact (kept_owned D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h before (proj2 hand)).
Qed.

Context (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
  (lb:list block) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
  (lo B p n:Z) (ra sp tp:word) (resv:list (Z*Z))
  (T0:Z) (R0:footprint) (m0:word->option byte) (st0:ModelA.PStateA) (d0:state) (lib0:list block) (g0:gzst) (fc0:bv 32).
Hypothesis original : pre resv D T0 L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis depth : 0<=D.
Local Notation X := (window d0 lib0 p g0 n).
Definition tracked R m st d lib g :=
  (exists fc,post D sp tp L R0 lb lib0 fk X lo m0 st d m lib fc B R) /\
  GzCallAU.gz_bkeepA d0 d lib0 X /\ GzCallAU.gz_lkeepA d0 d lib0 lib /\
  gz_self g=gz_self g0 /\ (forall b,In b (gz_blks g) -> In b (gz_blks g0) \/ DState.d_alloc_n d0<=Z.of_N b) /\
  DState.d_alloc_n d0<=DState.d_alloc_n d.

Lemma at_fcsr R m st d lib g fc :
  tracked R m st d lib g -> GzCallAU.gz_xpostA fc ->
  post D sp tp L R0 lb lib0 fk X lo m0 st d m lib fc B R.
Proof. intros ((old & base & _ & ids) & _) status. exact (conj base (conj status ids)). Qed.
Lemma start R m fc :
  post D sp tp L R0 lb lib0 fk X lo m0 st0 d0 m lib0 fc B R -> tracked R m st0 d0 lib0 g0.
Proof.
  intros first. split;[now exists fc|]. split;[intros x e known;now left|].
  split;[intros x e k _ _ known;eapply bmapA_In;exact known|]. split;[reflexivity|]. split;[intros b known;now left|lia].
Qed.

Local Lemma within R m st d lib g : tracked R m st d lib g ->
  forall a,fp d lib p g a -> X a \/ ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib0 fk) (bv_unsigned sp) a.
Proof.
  intros ((fc & first) & bk & _ & self & new & _).
  pose proof original as [(hp0 & order0 & nodups0 & _ & _ & sys0 & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof first as [(_ & _ & _ & _ & hp & order & _ & _ & _ & _ & members & _) (_ & nodups & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space).
  eapply (GzPostFoldAU.gz_win_premiseA heap (C.gzc_aclientA AI)
    (GzFpKeepSAU.fpk_a_of heap (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
    (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI)
    (C.gzc_aheap_below_lawA AI) L L R0 R (ModelA.psa_m st0) (ModelA.psa_m st)
    d0 d lb lib0 lib fk m0 m p g0 g X X (bv_unsigned sp));try eassumption;[intros;now left|trivial|].
  unfold GzCallAU.GZA_PAGE in floor. lia.
Qed.

Lemma add R m st d lib g Rx mx sx dx libx h fc (Y:Z->Prop) :
  tracked R m st d lib g ->
  post D sp tp L R lb lib fk Y lo m sx dx mx libx fc B Rx ->
  GzCallAU.gz_bkeepA d dx lib Y -> GzCallAU.gz_lkeepA d dx lib libx -> F.fresh_blocks d dx ->
  gz_self h=gz_self g -> (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> (forall a,Y a -> window d lib p g n a) ->
  tracked Rx mx sx dx libx h.
Proof.
  intros sofar current bk2 lk2 new self next tick region. pose proof (within _ _ _ _ _ _ sofar) as safe.
  destruct sofar as ((old_fc & old_post) & bk1 & lk1 & self1 & next1 & tick1).
  pose proof old_post as [(_ & _ & _ & _ & hp & order & _ & _ & _ & _ & members & _) _].
  pose proof original as [(_ & order0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ids & _) & _)].
  assert (folded:forall a,Y a -> X a \/ ~C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib0 fk) (bv_unsigned sp) a).
  { intros a hit. destruct (region a hit) as [owned|buf];[apply safe;exact owned|left;now right]. }
  split.
  - exists fc. eapply GzPostFoldAU.gz_call_post_foldA;[apply GzRclientInstSAU.gzc_apres_nonclientA|apply C.gzc_aclient_heapA| |exact folded].
    eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact old_post|exact current].
  - split.
    + eapply GzPostFoldAU.gz_bkeep_foldA;[apply C.gzc_aclient_heapA| |exact folded].
      eapply GzKeepTransAU.gz_bkeep_transA;[exact bk1|exact bk2|exact members|intros;now left|intros;now right].
    + split.
      * eapply (GzKeepTransAU.gz_lkeep_transA heap (C.gzc_aheap_id_eqA AI) d0 d dx lib0 lib libx lb fk L R (ModelA.psa_m st) m);
          try eassumption. intros x e first last. destruct (new x e last) as [same|recent];[exact same|].
        pose proof ((proj1 (Forall_forall _ _) ids) (x,e) (GzLiftSeqP.gzl_lookup_in _ _ _ first)) as old;cbn [fst] in old;lia.
      * split;[congruence|]. split;[|lia]. intros b now_. destruct (next b now_) as [older|latest];[now apply next1|right;lia].
Qed.

Lemma after_growth R m st d lib g Rx mx sx dx libx h fc :
  tracked R m st d lib g -> post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> GzipDecompGrowth.grew d dx g h ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> tracked Rx mx sx dx libx h.
Proof.
  intros before effects lists (old & fresh & self & owners) tick.
  eapply (add R m st d lib g Rx mx sx dx libx h fc (fp d lib p g));try assumption.
  - intros id e hit;left;now apply old.
  - intros;now left.
Qed.

Lemma after_read T R m st d lib g link fc Rx mx sx dx libx h fcx :
  tracked R m st d lib g -> pre resv D T L R m st d lb lib fk link sp tp fc lo B ->
  GzStateBlkA.gz_in_heapA (table d lib) g lib -> GzStateBlkA.gz_in_heapA (table dx libx) h libx ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> F.fresh_blocks d dx -> F.kept_blocks d dx g ->
  gz_self h=gz_self g -> (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> tracked Rx mx sx dx libx h.
Proof.
  intros before entry owned live effects lists fresh old self members tick.
  eapply (add R m st d lib g Rx mx sx dx libx h fcx (fp d lib p g));try assumption.
  - pose proof effects as [(_ & _ & _ & _ & _ & tables & _) _].
    exact (kept_owned D T R L m st d lb lib fk link sp tp fc lo B resv p g dx libx h entry owned tables live self fresh old).
  - intros;now left.
Qed.

Lemma fetched T R m st d lib g fc Rx mx sx dx libx h fcx code es :
  tracked R m st d lib g -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
  GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> F.fresh_blocks d dx -> F.kept_blocks d dx g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> DState.d_cfg dx=DState.d_cfg d ->
  GzCallAU.gz_lkeepA d dx lib libx ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx -> handle mx dx libx p h ->
  tracked Rx mx sx dx libx h.
Proof.
  intros sofar before hand facts events new old owned tick config lk current active.
  pose proof facts as (((_ & order & self) & _) & _). cbn [snd] in self.
  pose proof current as [(_ & _ & _ & _ & _ & tables & _) _].
  eapply (add R m st d lib g Rx mx sx dx libx h fcx (fp d lib p g));try eassumption.
  - exact (kept D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h before hand tables (proj2 active) self new old).
  - lia.
  - intros;now left.
Qed.

Lemma stored T R m st d lib g fc final next :
  tracked R m st d lib g -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_self next=gz_self g -> gz_blks next=gz_blks g ->
  post D sp tp L R lb lib fk (window d lib p g n) lo m st d final lib fc B R -> tracked R final st d lib next.
Proof.
  intros sofar before hand self ids current. eapply (add R m st d lib g R final st d lib next fc (window d lib p g n));try eassumption.
  - intros x e known;now left.
  - intros x e k _ _ known;eapply bmapA_In;exact known.
  - intros x e known;now left.
  - intros b inside;rewrite ids in inside;now left.
  - lia.
  - trivial.
Qed.
End Caller.
