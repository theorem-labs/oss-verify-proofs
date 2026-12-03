(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA GzStateBlkA GzipDecompGrowth DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU GzCallAU GzCallInstSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipUserFetchFrameAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipGetcCallerAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipGetcIdleAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipUserPinnedBudgetAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipRuntimePinAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipDecompDiagnosticCallAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipUserFetchFrameAU. Module C:=GzCallInstSAU. Module Blocks:=F.F.
Module HeapBase:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Zone:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipLookCopyPostAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipDecompJunkAU.
Module Junk:=GzipDecompJunkAU.
Module ErrorCall:=GzipDecompDiagnosticCallAU.
Local Notation pre:=GzipGetcCallerAU.pre. Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation owned d lib g:=(GzStateBlkA.gz_in_heapA (table d lib) g lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.

Section Loop.
Context {rc:runConstT} (D:Z) (L:HeapBase.alayout) (lb:list block) (fk:list HeapBase.ablock)
  (lo B p dest cap:Z) (sp tp:word) (R0:footprint) (m0:word->option byte) (d0:DS) (lib0:list block) (g0:gzst).
Local Notation tracked:=(F.tracked D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0).
Local Notation X:=(fun a=>fp d0 lib0 p g0 a \/ GzReadP.in_buf dest cap a).
Definition chain R m st d lib fc g :=
  tracked R m st d lib g /\ Blocks.fresh_blocks d0 d /\
  DState.d_sched32 d=DState.d_sched32 d0 /\ DState.d_cfg d=DState.d_cfg d0 /\ GzCallAU.gz_xpostA fc.

Lemma effects R m st d lib fc g : chain R m st d lib fc g ->
  post D sp tp L R0 lb lib0 fk X lo m0 st d m lib fc B R.
Proof. intros (trace & _ & _ & _ & status);exact (F.at_fcsr D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 R m st d lib g fc trace status). Qed.

Lemma extend R m st d lib fc g Rx mx sx dx libx fcx h :
  chain R m st d lib fc g -> tracked Rx mx sx dx libx h ->
  Blocks.fresh_blocks d dx -> DState.d_sched32 dx=DState.d_sched32 d ->
  DState.d_cfg dx=DState.d_cfg d -> GzCallAU.gz_xpostA fcx -> chain Rx mx sx dx libx fcx h.
Proof.
  intros (trace & earlier & sch & cfg & _) composed fresh sched config status.
  destruct trace as (_ & _ & _ & _ & _ & tick).
  split;[exact composed|]. split.
  - intros id e last. destruct (fresh id e last) as [prior|new];[now apply earlier|right;lia].
  - repeat split;congruence.
Qed.

Context (ra:word) (resv:list (Z*Z)) (T0:Z) (st0:ModelA.PStateA) (fc0:bv 32).
Hypothesis parent:pre resv D T0 L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis depth:0<D.
Lemma start : chain R0 m0 st0 d0 lib0 fc0 g0.
Proof.
  pose proof parent as [(heap & rel & unique & aux & _ & sys & err & schedule & _ & valid & rt & glob & zero & wr & _)
    (_ & _ & _ & csr & _ & _ & _ & _ & _ & _ & ids & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & stack & _).
  assert (initial:post D sp tp L R0 lb lib0 fk X lo m0 st0 d0 m0 lib0 fc0 B R0).
  { split;[|exact (conj csr (conj unique ids))]. split;[apply Zone.fpk_refl|].
    do 5 (split;[assumption|]). split;[intros a band client off;split;[reflexivity|trivial]|].
    split;[exact system|]. split;[eapply C.gzc_errno_cell_lawA;exact err|]. split;[exact schedule|].
    split;[intros k present;now left|]. exact (conj rt (conj glob (conj zero wr))). }
  split;[exact (F.start D L lb fk lo B p dest cap sp tp R0 m0 st0 d0 lib0 g0 R0 m0 fc0 initial)|].
  split;[intros id e known;now left|]. exact (conj eq_refl (conj eq_refl (proj1 (proj2 initial)))).
Qed.

Lemma pre_at R m st d lib fc g T link : chain R m st d lib fc g -> handle m0 d0 lib0 p g0 ->
  pin m0 tp -> GzipDecompStaticOutputAU.inside dest cap -> bv_unsigned link mod 2=0 -> DState.d_alloc_n d+T<2^31 ->
  pre resv D T L R m st d lb lib fk link sp tp fc lo B /\ pin m tp.
Proof.
  intros sofar hand pinned region even budget. pose proof (effects _ _ _ _ _ _ _ sofar) as after.
  destruct sofar as [(_ & _ & _ & _ & _ & ticks) (_ & sched & config & _)].
  pose proof (proj1 (proj2 parent)) as thread. rewrite thread in *.
  eapply (GzipUserPinnedBudgetAU.next_budget resv D T0 T L R0 R m0 m st0 st d0 d lb lib0 lib fk ra sp fc0 fc lo B p g0 dest cap link);
    first [eassumption|lia].
Qed.

Lemma mapped R m st d lib fc g : chain R m st d lib fc g -> owned d0 lib0 g0 -> owned d lib g ->
  GzReadSAUW2.blk_mkeepA g0 g (table d0 lib0) (table d lib).
Proof.
  intros sofar (_ & origin & _) (_ & current & _) id old live.
  pose proof (effects _ _ _ _ _ _ _ sofar) as [(_ & _ & _ & _ & heap & rel & _) _].
  destruct sofar as [(_ & _ & keep & _ & _ & _) (fresh & _)].
  pose proof parent as [(_ & rel0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ids & _) & _)].
  destruct (origin id old) as (b0 & hit0 & _). destruct (current id live) as (b & hit & member).
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ rel0 hit0) as first.
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ rel hit) as last.
  assert (same:ZHooksD.blk_lookup id (DState.d_blocks d0)=Some (fst (fst b),ab3_size b)).
  { destruct (fresh id _ last) as [prior|recent];[exact prior|].
    pose proof ((proj1 (Forall_forall _ _) ids) _ (GzLiftSeqP.gzl_lookup_in _ _ _ first)) as earlier;cbn [fst] in earlier;lia. }
  assert (keys:fst (fst b0)=fst (fst b)) by congruence.
  assert (kept:In b0 lib) by (eapply keep;[exact same|exact last|exact hit0]).
  assert (b=b0).
  { eapply (C.gzc_aheap_id_eqA AInstanceFSAU.AI_SA L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m);
      [exact heap| | |symmetry;exact keys];apply in_or_app;left;apply in_map,in_or_app;now right. }
  congruence.
Qed.

Lemma inflate R m st d lib fc g Rx mx sx dx libx fcx h :
  chain R m st d lib fc g -> post D sp tp L R lb lib fk (fun a=> fp d lib p g a \/ GzReadP.in_buf dest cap a) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> GzipDecompGrowth.grew d dx g h ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_sched32 dx=DState.d_sched32 d ->
  DState.d_cfg dx=DState.d_cfg d -> chain Rx mx sx dx libx fcx h.
Proof.
  intros before call keep growth count sched cfg.
  eapply (extend R m st d lib fc g);[exact before| |exact (proj1 (proj2 growth))|exact sched|exact cfg|exact (proj1 (proj2 call))].
  eapply (F.after_growth D L lb fk lo B p dest cap ra sp tp resv T0 R0 m0 st0 d0 lib0 g0 fc0 parent ltac:(lia));
    [exact (proj1 before)|exact call|exact keep|exact growth|exact count].
Qed.

Lemma refill R m st d lib fc g Rx mx sx dx libx fcx h link T :
  chain R m st d lib fc g -> pre resv D T L R m st d lb lib fk link sp tp fc lo B ->
  owned d lib g -> owned dx libx h -> post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> Blocks.fresh_blocks d dx -> Blocks.kept_blocks d dx g ->
  gz_self h=gz_self g -> (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_sched32 dx=DState.d_sched32 d ->
  DState.d_cfg dx=DState.d_cfg d -> chain Rx mx sx dx libx fcx h.
Proof.
  intros before entry old live call keep fresh remain self owners tick sch cfg.
  eapply (extend R m st d lib fc g);[exact before| |exact fresh|exact sch|exact cfg|exact (proj1 (proj2 call))].
  eapply (F.after_read D L lb fk lo B p dest cap ra sp tp resv T0 R0 m0 st0 d0 lib0 g0 fc0 parent ltac:(lia));
    first [exact (proj1 before)|eassumption].
Qed.

Lemma diagnostic R m st d lib fc g Rx mx sx dx libx fcx h :
  let Y:=GzOpenSAU.gz_error_xA (table d lib) p g in
  chain R m st d lib fc g -> owned d lib g -> post D sp tp L R lb lib fk Y lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib Y -> GzCallAU.gz_lkeepA d dx lib libx ->
  ErrorCall.history d dx g h -> DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  chain Rx mx sx dx libx fcx h.
Proof.
  intros Y before live call bk lk (fresh & tick & (e & message & shape) & owners) sch cfg.
  eapply (extend R m st d lib fc g);[exact before| |exact fresh|exact sch|exact cfg|exact (proj1 (proj2 call))].
  eapply (F.add D L lb fk lo B p dest cap ra sp tp resv T0 R0 m0 st0 d0 lib0 g0 fc0 parent ltac:(lia)
    R m st d lib g Rx mx sx dx libx h fcx Y);try assumption.
  - exact (proj1 before).
  - now rewrite shape.
  - intros a hit;left;exact (ErrorCall.E.Frame.w0_errx_fpA _ p g a (proj1 live) hit).
Qed.

Lemma trailing R m st d lib fc g mx :
  chain R m st d lib fc g -> GzStateBlkA.blk_isA (table d lib) (gz_self g) p 248 ->
  munch (Junk.changes p) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx lo (bv_unsigned sp) ->
  chain R mx st d lib fc (Junk.stopped g).
Proof.
  intros before (obj & mapped & addr & size) writes mono valid stack.
  pose proof (effects _ _ _ _ _ _ _ before) as accumulated.
  destruct before as [((old_fc & old_post) & bk & lk & self & members & count) history].
  pose proof parent as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & space).
  assert (inside:forall lower upper, p<=lower -> upper<=p+248 ->
     (exists k,In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\
       ab3_addr k<=lower /\ upper<=ab3_addr k+ab3_size k) /\
     (forall a,lower<=a<upper -> X a)).
  { intros lower upper low high. split.
    - exists obj. split;[apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact mapped|lia].
    - intros a band;left;left;lia. }
  assert (updated:post D sp tp L R0 lb lib0 fk X lo m0 st d mx lib fc B R).
  { eapply (GzipLookCopyPostAU.advance resv D T0 L R0 R m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B st d m lib fc mx lo X (Junk.changes p));
      try assumption;[lia|].
    unfold Junk.changes. repeat (apply Forall_cons;[right;apply inside;cbn;lia|]);apply Forall_nil. }
  split;[|exact history]. split;[now exists fc|]. exact (conj bk (conj lk (conj self (conj members count)))).
Qed.

End Loop.
