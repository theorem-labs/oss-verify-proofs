(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePushKeepA InflatePushKeepCallA
  InflatePushKeepTrackerA InflatePushKeepOutcomeA InflatePushKeepEvictedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Import ListNotations. Local Open Scope Z_scope.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepA.
Module Raw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepCallA.
Module T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepTrackerA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepOutcomeA.
Module Eviction := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepEvictedA.
Import K.
Section Call.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z))
    (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverCloseSiteA.close_spec resv) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet) (s0 s2 s3 s4_other:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Let kept_here:=K.kept F FB sv R d m lo mid pv fl zr s0 s2 s3 .
Definition joined (r:unit*DS) sx Rx mx := kept_here r sx Rx mx /\
  exists cx,MemInvAc (T.filed pv) HP AI G Rx (snd r) sx (ms_mem mx) cx.
Lemma call ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc Q :
  K.selected d c pv -> C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> used<=16384 ->
  bytes_at psegsAS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) -> frm0 fc ->
  (forall dx sx Rx mx,joined (tt,dx) sx Rx mx -> evtFA psegsAS Rx (Q (result code,dx) sx Rx) mx) ->
  implMDA R (after_header resv zr d) s Q (K.at_header F m pv fl zr s0 s2 s3  ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros current_slot (ctx & top & fake & length & reserve) fp closed valid prog ticks frame kit located size bytes typed rounding next.
  destruct current_slot as (slot & hn & z & ist & small & stream & ptr).
  assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite stream.
  pose proof (Access.stream G R d s m c slot ist z pv closed small obj ptr) as (_ & aligned & _).
  assert (active:O.active pv d (pws c)).
  { split;[exact aligned|]. exists (N.to_nat slot),z,ist. rewrite <-!nthN_nth. split;[lia|exact (conj ptr obj)]. }
  pose proof located as (positive & cell). pose proof fp as (_ & _ & image & _).
  change (rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz outp)]) in cell.
  assert (range:rng R AddrAS.d_sc_out 8) by (eapply ExecF.rng_sub;[exact image|vm_compute;easy|vm_compute;easy]).
  eapply C.implMDA_bindD23 with (Q1:=joined).
  - apply C.implMDA_prefix23. unfold at_header,Header.header_return,Guard.output_base.
    do 5 zstep. apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    + eapply (Raw.run_from pv (Source.Output outp) resv F FB R s d m c DslZlib.K_RAW (zr_output zr) lo mid sv
      (wz return_address) t0 t1 t2 s0 (wz sp) (wz used) a4 a5 a6 a7 s2 s3 (wz vm) (wz Guard.output_base) (wz pv) (wz (pv+32)) (wz flush) (wz used) (wz code) s11_other t3 t4 t5 t6 fr fc native);
      first [eassumption|left;reflexivity|vm_compute;reflexivity].
    + intros r sx Rx mx (grown & ordinary & tracked). exact (conj (conj grown ordinary) tracked).
  - intros [] dx sx Rx mx post. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
    exact (next dx sx Rx mx post).
Qed.
End Call.
Section Driver.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverCloseSiteA.close_spec resv)
  (R0 R:footprint) (d0 d:DS) (m0 m:mem) (s:PStateA) (c:vmc) (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let code:=zr_rc zr. Let s4_other:=wz FB.
Theorem run k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m -> dfkA FB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> zlength (zr_output zr)<=16384 ->
  bytes_at psegsAS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) ->
  spills F pv m -> -2^31<=code<2^31 -> frm0 fc -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSA F FB) m0 m ->
  K.selected d c pv ->
  implMDA R (after_header resv zr d) s (K.driver_post F FB sv R0 d0 m0)
    (at_header F m pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB))  ra t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros context fp closed valid prog ticks frame fake kit located size bytes typed saved signed round bound before growth prior current_slot.
  eapply call;[exact native|exact current_slot|exact context|exact fp|exact closed|exact valid|exact prog|exact ticks|exact frame|exact kit|exact located|
    exact size|exact bytes|exact typed|exact round|].
  intros dx sx Rx mx (post & cx & tracked).
  destruct (Eviction.classify G Rx dx sx (ms_mem mx) cx pv tracked) as [current [live|vacant]].
  - eapply K.finish_selected;first [exact context|exact fp|exact closed|exact frame|exact fake|exact saved|exact signed|exact bound|exact before|exact growth|exact prior|exact post|idtac].
    exists cx;exact (conj current live).
  - eapply Eviction.finish;first [exact context|exact fp|exact closed|exact frame|exact fake|exact saved|exact signed|exact bound|exact before|exact growth|exact prior|exact post|idtac].
    now exists cx.
Qed.
End Driver.
