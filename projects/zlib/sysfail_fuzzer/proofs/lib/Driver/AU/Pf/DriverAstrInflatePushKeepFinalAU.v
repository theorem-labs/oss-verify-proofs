(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepA DriverAstrInflatePushKeepCallAU
  DriverAstrInflatePushKeepOutcomeAU InflatePushKeepEvictedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Import ListNotations. Local Open Scope Z_scope.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepA.
Module Raw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepCallAU.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.
Module Eviction := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepEvictedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrRetainedOutcomeAU DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Module Held := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepSupportAU.
Module Retained := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRetainedOutcomeAU.
Import K.
Section Call.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z))
    (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet) (s0 s2 s3 s4_other:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Definition kept_strong r sx Rx mx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
  Retained.preserved F FB d m lo mid sv (wz return_address) s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) r sx Rx mx.

Definition joined (r:unit*DS) sx Rx mx := kept_strong r sx Rx mx /\
  exists cx,MemInvAc (Held.filed pv) HP AI G Rx (snd r) sx (ms_mem mx) cx.
Lemma call ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc Q :
  K.selected d c pv -> C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> used<=16384 ->
  bytes_at psegsAUS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) -> frm0 fc ->
  (forall dx sx Rx mx,joined (tt,dx) sx Rx mx -> evtFA psegsAUS Rx (Q (result code,dx) sx Rx) mx) ->
  implMDA R (after_header resv zr d) s Q (K.at_header F m pv fl zr s0 s2 s3 s4_other ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros current_slot (ctx & top & fake & length & reserve) fp closed valid prog ticks frame kit located size bytes typed rounding next.
  destruct current_slot as (slot & hn & z & ist & small & stream & ptr).
  assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite stream.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed)) as ordinary.
  pose proof (Access.stream G R d s m c slot ist z pv ordinary small obj ptr) as (_ & aligned & _).
  assert (active:O.active pv d (pws c)).
  { split;[exact aligned|]. exists (N.to_nat slot),z,ist. rewrite <-!nthN_nth. split;[lia|exact (conj ptr obj)]. }
  pose proof located as (positive & cell). pose proof fp as (_ & _ & image & _).
  change (rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)]) in cell.
  assert (range:rng R AddrAUS.d_sc_out 8) by (eapply ExecF.rng_sub;[exact image|vm_compute;easy|vm_compute;easy]).
  eapply C.implMDA_bindD23 with (Q1:=joined).
  - apply C.implMDA_prefix23. unfold at_header,Header.header_return,Guard.output_base.
    do 5 zstep. apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (Raw.run_from pv (Source.Output outp) resv F FB R s d m c DslZlib.K_RAW (zr_output zr) lo mid sv
      (wz return_address) t0 t1 t2 s0 (wz sp) (wz used) a4 a5 a6 a7 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6 fr fc native);
      first [eassumption|left;reflexivity|vm_compute;reflexivity].
    + intros r sx Rx mx (grown & kept & tracked). exact (conj (conj grown kept) tracked).
  - intros [] dx sx Rx mx post. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    exact (next dx sx Rx mx post).
Qed.
End Call.
Section Driver.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv)
  (R0 R:footprint) (d0 d:DS) (m0 m:mem) (s:PStateA) (c:vmc) (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let code:=zr_rc zr. Let s4_other:=wz FB.
Let raw_post:=kept_strong F FB sv R d m lo mid pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other.
Definition driver_post r sx Rx mx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\
  arm_postSAU LR HP AI F FB 20%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx mx.
Lemma finish k dx sx Rx mx :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m ->
  dfkA FB m -> spills F pv m -> -2^31<=code<2^31 -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  raw_post (tt,dx) sx Rx mx -> (exists cx,MemInvAc (Held.filed pv) HP AI G Rx dx sx (ms_mem mx) cx) ->
  evtFA psegsAUS Rx (driver_post (result code,dx) sx Rx) mx.
Proof.
  intros context fp closed frame dfk saved signed bound before growth prior post live.
  pose proof context as (ctx & top & fake & length & reserve).
  destruct post as (grown & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & fc & buf & _ & -> & round & _ & real & preserved & progress & valid).
  destruct live as (cx & held). change (MemInvAc (Held.filed pv) HP AI G Rx dx sx buf cx) in held.
  destruct (Held.opened pv G Rx dx sx buf cx held) as [classified string].
  destruct (Eviction.classify G Rx dx sx buf cx pv classified) as [ordinary cases].
  assert (inv:MemInvAc LR HP AI G Rx dx sx buf cx)
    by (apply DriverAstrRepAU.cells;exact (conj ordinary string)).
  assert (returned:Access.ready Rx buf pv /\ pv+112<=ac_lo F /\
    MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G Rx dx sx (cleared pv buf) cx /\
    dframeA F FB lo mid sv (cleared pv buf) /\ presFA AI G (winVA G) buf (cleared pv buf)).
  { destruct cases as [selected|vacant].
    - exact (K.clear_selected F FB Rx dx sx cx buf pv sv lo mid ctx top fake length ordinary valid selected real).
    - exact (Eviction.clear F FB Rx dx sx cx buf pv sv lo mid ctx top fake length vacant real). }
  destruct returned as (ready & below & cleared_inv & final_frame & final_pres).
  assert (final_inv:MemInvAc LR HP AI G Rx dx sx (cleared pv buf) cx).
  { apply DriverAstrRepAU.cells;split;[exact cleared_inv|]. eapply Held.clear_string;[exact ready| |exact string].
    exact (C.minvc_meminv23 LR HP AI G Rx dx sx buf cx inv). }
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R Rx R d s m c site closed grown fp) as fpx.
  pose proof fpx as (stack & _). pose proof ctx as (_ & floor & depth & height & ceiling & _ & _ & layout & _).
  assert (lower:ATOP<=sp /\ ac_lo F<=sp /\ sp+120<2^47 /\ sp+120<=ac_sp F) by
    (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  rewrite MState.ret_pc_even by (vm_compute;easy).
  change (evtFA psegsAUS Rx (driver_post (result code,dx) sx Rx) (at_return F FB buf pv fl zr ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc)).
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
Theorem run k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m -> dfkA FB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> zlength (zr_output zr)<=16384 ->
  bytes_at psegsAUS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) ->
  spills F pv m -> -2^31<=code<2^31 -> frm0 fc -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  K.selected d c pv ->
  implMDA R (after_header resv zr d) s driver_post
    (at_header F m pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other ra t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros context fp closed valid prog ticks frame fake kit located size bytes typed saved signed round bound before growth prior current_slot.
  eapply call;[exact native|exact current_slot|exact context|exact fp|exact closed|exact valid|exact prog|exact ticks|exact frame|exact kit|exact located|
    exact size|exact bytes|exact typed|exact round|].
  intros dx sx Rx mx (post & cx & tracked).
  apply (finish k dx sx Rx mx context fp closed frame fake saved signed bound before growth prior post).
  now exists cx.
Qed.
End Driver.
