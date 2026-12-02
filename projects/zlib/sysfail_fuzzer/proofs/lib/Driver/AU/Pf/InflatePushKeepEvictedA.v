(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepArenaA InflatePushKeepVacantA InflatePushKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA SpillFrameAU ArmFrameKitSA AFpZoneSAU DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import ListNotations. Local Open Scope Z_scope.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepA.
Module Arena := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepArenaA.
Module Vacant := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepVacantA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Import K.

Definition evicted {rc:runConstT} F R d s m c pv := exists la lbl err ha b,
  Inv.MemInvAo LR HP AI F R d s m c la lbl err /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl /\
  In b (Inv.lib_arenaA la) /\ pv=ab3_addr b+16 /\ 128<=ab3_size b /\ pv mod 8=0 /\
  Arena.vacant d (pws c) pv /\
  forall a,pv<=a<pv+112 -> ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) la ha a.

Lemma clear {rc:runConstT} F FB R d s c m pv sv lo mid :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> evicted (arm_ctxA F FB) R d s m c pv -> dframeA F FB lo mid sv m ->
  Access.ready R m pv /\ pv+112<=ac_lo F /\
  MemInvAc LR HP AI (arm_ctxA F FB) R d s (cleared pv m) c /\ dframeA F FB lo mid sv (cleared pv m) /\
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m (cleared pv m).
Proof.
  intros ctx top fake length (la & lbl & err & ha & b & opened & library & arena & base & extent & aligned & vacant & tables) frame.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  destruct (Arena.ready (arm_ctxA F FB) R d s m c la lbl err b pv opened arena base extent aligned) as [access floor].
  assert (below:pv+112<=ac_lo F) by (pose proof ctx as (_ & limit & _);lia).
  split;[exact access|]. split;[exact below|]. pose proof access as (_ & _ & _ & (ni & ai & no & ao & inw & inc & outw & outc) & _).
  assert (closed:MemInvAc LR HP AI (arm_ctxA F FB) R d s m c) by now exists la,lbl,err.
  assert (writable:Forall (Frame.writable m) (Frame.cursor_fields pv 0 0 0 0)).
  { unfold Frame.cursor_fields. repeat (constructor;[split;[exact I|first [exact (proj2 inw)|exact (proj2 inc)|exact (proj2 outw)|exact (proj2 outc)]]|]).
    constructor. }
  destruct (Frame.execute _ _ writable (C.minvc_meminv23 LR HP AI _ _ _ _ _ _ closed)) as [trace good].
  destruct (Frame.four_stores _ _ _ _ _ _ _ _ (Permutation.Permutation_refl _) trace) as (writes & mono & in_zero & out_zero).

  destruct (Vacant.restore (arm_ctxA F FB) R d s m (cleared pv m) c la lbl err ha b pv
    site opened library arena base extent vacant tables writes mono good) as [current kept].
  split;[now exists la,lbl,err|]. split;[|exact kept].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact length|exact frame|exact writes|exact mono|].
  pose proof ctx as (_ & _ & room & _). unfold Frame.writes;cbn [disjoint_from].
  unfold ARM_STACK_A in room. unfold SAU_DS_FRAME in *;intuition lia.
Qed.

Section Driver.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv)
  (R0 R:footprint) (d0 d:DS) (m0 m:mem) (s:PStateA) (c:vmc) (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let code:=zr_rc zr. Let s4_other:=wz FB.
Let raw_post:=kept F FB sv R d m lo mid pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other.
Theorem finish k dx sx Rx mx :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m ->
  dfkA FB m -> spills F pv m -> -2^31<=code<2^31 -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  raw_post (tt,dx) sx Rx mx -> (exists cx,evicted G Rx dx sx (ms_mem mx) cx pv) ->
  evtFA psegsAUS Rx (K.driver_post F FB sv R0 d0 m0 (result code,dx) sx Rx) mx.
Proof.
  intros context fp closed frame dfk saved signed bound before growth prior post live.
  pose proof context as (ctx & top & fake & length & reserve).
  destruct post as (grown & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & fc & buf & _ & -> & round & _ & real & preserved & progress & valid).
  destruct live as (cx & live). change (evicted G Rx dx sx buf cx pv) in live.
  assert (inv:MemInvAc LR HP AI G Rx dx sx buf cx) by (destruct live as (la & lbl & err & ha & b & closed_here & _);now exists la,lbl,err).
  destruct (clear F FB Rx dx sx cx buf pv sv lo mid ctx top fake length live real)
    as (ready & below & final_inv & final_frame & final_pres).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R Rx R d s m c site closed grown fp) as fpx.
  pose proof fpx as (stack & _). pose proof ctx as (_ & floor & depth & height & ceiling & _ & _ & layout & _).
  assert (lower:ATOP<=sp /\ ac_lo F<=sp /\ sp+120<2^47 /\ sp+120<=ac_sp F) by
    (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  rewrite MState.ret_pc_even by (vm_compute;easy).
  change (evtFA psegsAUS Rx (K.driver_post F FB sv R0 d0 m0 (result code,dx) sx Rx) (at_return F FB buf pv fl zr ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc)).
  apply clear_and_exit;[exact ready|lia|lia|lia|exact (C.minvc_meminv23 LR HP AI G Rx dx sx buf cx inv)|
    eapply ExecF.rng_sub;[exact stack|change (ac_lo F<=ac_s1 F);lia|change (ac_s1 F+120<=ac_lo F+(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)-ac_lo F));unfold SAU_DS_FRAME in top;lia]|exact (saved_spills F FB lo mid sv m buf pv length frame real saved)|exact signed|].
  intros x0 x2 x3 x4. apply ExecF.evtF_done.
  unfold driver_post. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|].
  assert (kept_all:presFA AI G (winVA G) m (cleared pv buf)) by
    (eapply C.presFA_trans23;[exact preserved|exact final_pres]).
  destruct closed as (la & lbl & err & opened).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB m (cleared pv buf)
    (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl err ctx opened))
    (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))) dfk kept_all) as final_fk.
  unfold exit_state. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_exitSA.
  - exact round.
  - unfold result,DslState.DSL_OK,DslState.DSL_LIBERR;destruct ((_ =? _) || (_ =? _))%bool;lia.
  - exists cx;exact final_inv.
  - exact final_frame.
  - exact final_fk.
  - eapply C.presFA_trans23;[exact prior|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept_all]. intros a hit;now right.
  - eapply C.mf_arm_frame23 with (k:=k+15);[eapply mf_transA;[exact before|exact progress|lia|lia]|lia].
Qed.
End Driver.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepTrackerA.
Module Track := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepTrackerA.
Lemma classify {rc:runConstT} F R d s m c pv :
  MemInvAc (Track.filed pv) HP AI F R d s m c ->
  MemInvAc LR HP AI F R d s m c /\ (K.selected d c pv \/ evicted F R d s m c pv).
Proof.
  intros (la & lbl & err & cells & rel & wf & chain & scratch & heap & (ha & representation & tracked) & tail).
  assert (opened:Inv.MemInvAo LR HP AI F R d s m c la lbl err).
  { do 6 (split;[assumption|]). split;[now exists ha|exact tail]. }
  split;[now exists la,lbl,err|].
  destruct tracked as (owner & aligned & tables & names).
  destruct (Track.find_address d (pws c) pv names) as [(j & small & word & z & ist & object)|none].
  - left. destruct representation as (_ & [_ slots] & _). destruct (slots j small) as [kind _].
    rewrite object in kind. exists (N.of_nat j),(h_n (nth j (d_h d) h_empty)),z,ist.
    rewrite !nthN_nth,!Nat2N.id. split;[lia|]. split;[|exact word].
    destruct (nth j (d_h d) h_empty);cbn in object,kind|-*;subst;reflexivity.
  - right. destruct owner as (b & owned & base & extent). exists la,lbl,err,ha,b.
    split;[exact opened|]. split;[exact representation|]. split;[now apply Track.Rep.pay_arenaA_sub|].
    exact (conj base (conj extent (conj aligned (conj none tables)))).
Qed.
