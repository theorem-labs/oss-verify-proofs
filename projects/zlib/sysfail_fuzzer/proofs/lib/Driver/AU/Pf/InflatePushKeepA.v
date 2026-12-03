(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderReportA InflatePushGuardA
  InflateCopyBodyA BufferKeepAU BufferSourceAU BufferOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import ListNotations. Local Open Scope Z_scope.
Module Header := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReportA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepAU.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
Module Outcome := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.
Definition return_address:Z := (addr! (AddrAUS.f_dsl_step+0x1aac+40)).
Definition result (code:Z) := if ((code=?Z_OK)||(code=?Z_STREAM_END))%bool then DslState.DSL_OK else DslState.DSL_LIBERR.
Definition after_header {rc:runConstT} resv (zr:ZRet) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let b := eval unfold InflatePushModel.after_note in (InflatePushModel.after_note resv zr) in
        let b := eval cbv zeta in b in
        lazymatch b with bindD _ (fun _ => bindD _ (fun _ => bindD _ (fun _ => bindD _ (fun _ => ?tail)))) => exact tail end).
Section Call.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z))
    (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet) (s0 s2 s3 s4_other:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Definition at_header ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp)
    a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6)
    fr Header.header_return fc None m (seg_rom psegsAUS).
Definition kept r sx Rx mx := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
  Outcome.preserved F FB d m lo mid sv (wz return_address) s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) r sx Rx mx.
Theorem run ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc Q :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> used<=16384 ->
  bytes_at psegsAUS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) -> frm0 fc ->
  (forall dx sx Rx mx,kept (tt,dx) sx Rx mx -> evtFA psegsAUS Rx (Q (result code,dx) sx Rx) mx) ->
  implMDA R (after_header resv zr d) s Q (at_header ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros (ctx & top & fake & length & reserve) fp closed valid prog ticks frame kit located size bytes typed rounding next.
  pose proof located as (positive & cell). pose proof fp as (_ & _ & image & _).
  change (rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)]) in cell.
  assert (range:rng R AddrAUS.d_sc_out 8) by (eapply ExecF.rng_sub;[exact image|vm_compute;easy|vm_compute;easy]).
  eapply C.implMDA_bindD23 with (Q1:=kept).
  - apply C.implMDA_prefix23. unfold at_header,Header.header_return,Guard.output_base.
    do 5 zstep. apply ExecF.evtF_done. unfold kept.
    eapply (Keep.run_from (Source.Output outp) resv F FB R s d m c DslZlib.K_RAW (zr_output zr) lo mid sv
      (wz return_address) t0 t1 t2 s0 (wz sp) (wz used) a4 a5 a6 a7 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6 fr fc native);
      first [eassumption|left;reflexivity|vm_compute;reflexivity].
  - intros [] dx sx Rx mx post. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    exact (next dx sx Rx mx post).
Qed.
End Call.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorAccessA InflatePushCursorFrameA.
Module Access := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorAccessA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.
Definition cleared pv m := Frame.write_fields (Frame.cursor_fields pv 0 0 0 0) m.
Definition spills F pv m :=
  let slot off p:=rw_cells psegsAUS m (ac_s1 F+off) [C8 (wz p)] in
  slot 40 (shadow_of pv) /\ slot 72 (shadow_of (pv+8)) /\ slot 32 (shadow_of (pv+24)) /\ slot 64 (shadow_of (pv+32)) /\ slot 56 (pv+8) /\ slot 48 (pv+24).
Lemma machine_result code : -2^31<=code<2^31 ->
  Z.lxor (if bv_unsigned (wz code) <? 2 then 1 else 0) 1 = result code.
Proof.
  intro signed. unfold result,Z_OK,Z_STREAM_END,DslState.DSL_OK,DslState.DSL_LIBERR.
  destruct (Z.eq_dec code 0) as [->|];[reflexivity|]. destruct (Z.eq_dec code 1) as [->|];[reflexivity|].
  rewrite (proj2 (Z.eqb_neq _ _) n),(proj2 (Z.eqb_neq _ _) n0).
  assert (two:2<=bv_unsigned (wz code)).
  { destruct (Z_lt_ge_dec code 0).
    - rewrite MState.unsigned_lit_wrap. replace (code mod 2^64) with (code+2^64) by (apply Z.mod_unique with (-1);lia).
      lia.
    - rewrite MState.unsigned_lit by lia;lia. }
  rewrite (proj2 (Z.ltb_ge _ _) two);reflexivity.
Qed.
Local Ltac take_clear_branch :=
  lazymatch goal with |- context [if ?b then wz _ else wz _] =>
    let E:=fresh in assert (E:b=true) by (vm_compute;reflexivity);rewrite E
  end.
Section Return.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (m:mem) (pv:Z) (fl:N) (zr:ZRet).
Let sp:=ac_s1 F. Let vm:=V_A F. Let s4_other:=wz FB. Let s11_other:=wz SHB.
Let flush:=ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Definition at_return ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz sp) a0 a1 a2 a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6)
    fr (wz return_address) fc None m (seg_rom psegsAUS).
Definition exit_state ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  MS (arm_regsSAU F FB (wz (result code)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) t3 t4 t5 t6)
    fr (wz SAU_DEPI) fc None (cleared pv m) (seg_rom psegsAUS).
Theorem clear_and_exit ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc Q :
  Access.ready R m pv -> ATOP<=sp -> pv+112<=sp -> sp+120<2^47 -> mem_inv psegsAUS m ->
  rng R sp 120 -> spills F pv m -> -2^31<=code<2^31 ->
  (forall x0 x2 x3 x4,evtFA psegsAUS R Q
    (exit_state ra t0 t1 t2 x0 a1 x2 x3 x4 a5 a6 a7 t3 t4 t5 t6 fr fc)) ->
  evtFA psegsAUS R Q (at_return ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros (region & aligned & access & (ni & ai & no & ao & in_word & in_count & out_word & out_count) & shadow)
    top limit high valid stack saved signed next.
  unfold spills in saved;cbn zeta in saved;fold sp in saved;destruct saved as (v0 & v8 & v24 & v32 & p8 & p24).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ region) as (_ & positive & _ & upper).
  pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
  destruct (shadow 0 ltac:(lia) eq_refl) as [r0 c0];rewrite Z.add_0_r in r0,c0.
  destruct (shadow 8 ltac:(lia) eq_refl) as [r8 c8].
  destruct (shadow 24 ltac:(lia) eq_refl) as [r24 c24].
  destruct (shadow 32 ltac:(lia) eq_refl) as [r32 c32]. clear shadow.
  assert (apart:shadow_of (pv+32)+1<=pv \/ pv+112<=shadow_of pv) by
    (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_disj_band _ _ region);
     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,shadow_of,SHB in *;rewrite !Z.shiftr_div_pow2 in * by lia;Z.div_mod_to_equations;lia).
  assert (ordered:forall k,0<=k<=32 -> shadow_of pv<=shadow_of (pv+k)<=shadow_of (pv+32)) by
    (intros k bound;unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (ordered 8 ltac:(lia));pose proof (ordered 24 ltac:(lia));clear ordered.
  unfold at_return,return_address,exit_state,arm_regsSAU,SAU_DEPI,cleared,Frame.cursor_fields in *.
  cbn [Frame.write_fields] in next.
  replace (wa (pv)) with (wa ((pv)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+8)) with (wa ((pv+8)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+24)) with (wa ((pv+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+32)) with (wa ((pv+32)+0)) in next by now rewrite Z.add_0_r.
  do 3 zstep. take_clear_branch. do 6 zstep. take_clear_branch.
  do 3 zstep. take_clear_branch. do 5 zstep. take_clear_branch. do 4 zstep.
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite <- (MState.unsigned_lit_wrap code).
  change (Z.b2z (bv_unsigned (wz code) <? 2)) with (if bv_unsigned (wz code) <? 2 then 1 else 0).
  rewrite (machine_result code signed). eapply next.
Qed.
End Return.

Local Lemma saved_word F FB lo mid sv ma mb off w :
  length sv=13%nat -> dframeA F FB lo mid sv ma -> dframeA F FB lo mid sv mb ->
  0<=off<=112 -> rw_cells psegsAUS ma (ac_s1 F+off) [C8 w] ->
  rw_cells psegsAUS mb (ac_s1 F+off) [C8 w].
Proof.
  intros len [[wf [_ [_ before]]] _] [[_ [_ [_ after]]] wr] bound [[word [low [high src]]] _].
  pose proof (cells_bytes_length _ wf) as extent.
  change (length (cells_bytes (Outcome.frame FB lo mid sv))=cells_size (Outcome.frame FB lo mid sv)) in extent.
  rewrite (Outcome.frame_size FB lo mid sv len) in extent.
  split;[split;[exact word|split;[exact low|split;[exact high|]]]|].
  - intros i inside. change (i<8)%nat in inside.
    assert (index:(Z.to_nat off+i<length (cells_bytes (Outcome.frame FB lo mid sv)))%nat) by lia.
    specialize (before _ index). specialize (after _ index). specialize (src i inside).
    replace (ac_s1 F+Z.of_nat (Z.to_nat off+i)) with (ac_s1 F+off+Z.of_nat i) in before,after by lia.
    now rewrite <-before in after;rewrite after.
  - eapply InitMem.wr_at_sub;[exact wr|lia|]. change (ac_s1 F+off+8<=ac_s1 F+Z.of_nat (cells_size (Outcome.frame FB lo mid sv))).
    rewrite (Outcome.frame_size FB lo mid sv len);lia.
Qed.
Lemma saved_spills F FB lo mid sv ma mb pv :
  length sv=13%nat -> dframeA F FB lo mid sv ma -> dframeA F FB lo mid sv mb ->
  spills F pv ma -> spills F pv mb.
Proof.
  intros len before after (p0 & p8 & p24 & p32 & s8 & s24). unfold spills;cbn zeta.
  repeat (split;[eapply saved_word;[exact len|exact before|exact after|lia|eassumption]|]).
  eapply saved_word;[exact len|exact before|exact after|lia|eassumption].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Definition selected (d:DS) (c:vmc) pv := exists slot hn z ist,(slot<16)%N /\
  nthN slot (d_h d) h_empty = {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} /\ nthN slot (pws c) 0=pv.

Lemma clear_selected {rc:runConstT} F FB R d s c m pv sv lo mid :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c -> dinv d ->
  selected d c pv -> dframeA F FB lo mid sv m ->
  Access.ready R m pv /\ pv+112<=ac_lo F /\
  MemInvAc LR HP AI (arm_ctxA F FB) R d s (cleared pv m) c /\ dframeA F FB lo mid sv (cleared pv m) /\
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m (cleared pv m).
Proof.
  intros ctx top fake length closed valid (slot & hn & z & ist & small & entry & word) frame.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite entry.
  pose proof (Access.stream (arm_ctxA F FB) R d s m c slot ist z pv closed small obj word) as access.
  split;[exact access|]. pose proof access as (_ & _ & _ & (ni & ai & no & ao & inw & inc & outw & outc) & _).
  assert (writable:Forall (Frame.writable m) (Frame.cursor_fields pv 0 0 0 0)).
  { unfold Frame.cursor_fields. repeat (constructor;[split;[exact I|first [exact (proj2 inw)|exact (proj2 inc)|exact (proj2 outw)|exact (proj2 outc)]]|]).
    constructor. }
  destruct (Frame.execute _ _ writable (C.minvc_meminv23 LR HP AI _ _ _ _ _ _ closed)) as [trace good].
  destruct (Frame.four_stores _ _ _ _ _ _ _ _ (Permutation.Permutation_refl _) trace) as (writes & mono & in_zero & out_zero).
  destruct closed as (la & lbl & err & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & (ha & library) & _).
  pose proof library as (_ & [_ slots] & _). specialize (slots (N.to_nat slot) ltac:(lia)).
  rewrite <-!nthN_nth,entry,word in slots.
  destruct slots as (_ & _ & (b & owned & base & extent) & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ b heap
    ltac:(apply in_or_app;right;apply in_or_app;left;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub;exact owned)) as (_ & _ & ceiling).
  assert (below:pv+112<=ac_lo F) by (change (pv=ab3_addr b+16) in base;change (128<=ab3_size b) in extent;
    pose proof ctx as (_ & floor & _);lia).
  split;[exact below|].
  destruct scratch as (_ & _ & _ & _ & tail & p1 & p2 & p3 & p4 & i & o & p & q & j1 & j2 & j3 & _ &
    in_cell & out_cell & _ & _ & [_ [low [high _]]] & _).
  change (i+16+8192<=2^64) in high.
  destruct (Frame.restore_with (arm_ctxA F FB) R d s m (cleared pv m) c la lbl err ha slot z ist hn pv
    (i+16) (o+16) [] 0 0 0 0 site opened valid library small entry word ltac:(lia) ltac:(unfold zlength;cbn;lia)
    in_cell out_cell ltac:(split;[lia|split;[cbn;lia|intros;cbn in *;lia]]) writes mono good in_zero out_zero)
    as (current & _ & kept & _).
  split;[now exists la,lbl,err|]. split;[|exact kept].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact length|exact frame|exact writes|exact mono|].
  pose proof ctx as (_ & _ & room & _). unfold Frame.writes;cbn [disjoint_from].
  unfold ARM_STACK_A in room. unfold SAU_DS_FRAME in *;intuition lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SpillFrameAU AFpZoneSAU LocalCursorA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU BufferKeepWalkAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Section Driver.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv)
  (R0 R:footprint) (d0 d:DS) (m0 m:mem) (s:PStateA) (c:vmc) (lo mid:list BvBase.byte) (pv outp:Z) (fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let code:=zr_rc zr. Let s4_other:=wz FB.
Let raw_post:=kept F FB sv R d m lo mid pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other.
Definition driver_post r sx Rx mx :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\
  arm_postSAU LR HP AI F FB 20%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx mx.

Theorem finish_selected k dx sx Rx mx :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m ->
  dfkA FB m -> spills F pv m -> -2^31<=code<2^31 -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  raw_post (tt,dx) sx Rx mx -> (exists cx,MemInvAc LR HP AI G Rx dx sx (ms_mem mx) cx /\ selected dx cx pv) ->
  evtFA psegsAUS Rx (driver_post (result code,dx) sx Rx) mx.
Proof.
  intros context fp closed frame dfk saved signed bound before growth prior post live.
  pose proof context as (ctx & top & fake & length & reserve).
  destruct post as (grown & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & fc & buf & _ & -> & round & _ & real & preserved & progress & valid).
  destruct live as (cx & inv & live). change (MemInvAc LR HP AI G Rx dx sx buf cx) in inv.
  destruct (clear_selected F FB Rx dx sx cx buf pv sv lo mid ctx top fake length inv valid live real)
    as (ready & below & final_inv & final_frame & final_pres).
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
Theorem run_selected k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  0<zlength (d_prog d) -> d_alloc_n d+15<2^31 -> dframeA F FB lo mid sv m -> dfkA FB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> Source.located (Source.Output outp) m -> zlength (zr_output zr)<=16384 ->
  bytes_at psegsAUS m outp (to_bytes (zr_output zr)) -> Forall (fun b=>0<=b<256) (zr_output zr) ->
  spills F pv m -> -2^31<=code<2^31 -> frm0 fc -> 0<=k<=49 -> mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  (forall dx sx Rx mx,raw_post (tt,dx) sx Rx mx ->
    exists cx,MemInvAc LR HP AI G Rx dx sx (ms_mem mx) cx /\ selected dx cx pv) ->
  implMDA R (after_header resv zr d) s driver_post
    (at_header F m pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other ra t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros context fp closed valid prog ticks frame fake kit located size bytes typed saved signed round bound before growth prior live.
  eapply run;[exact native|exact context|exact fp|exact closed|exact valid|exact prog|exact ticks|exact frame|exact kit|exact located|
    exact size|exact bytes|exact typed|exact round|].
  intros dx sx Rx mx post. apply (finish_selected k dx sx Rx mx context fp closed frame fake saved signed bound before growth prior post).
  exact (live dx sx Rx mx post).
Qed.
Theorem run_empty k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  dframeA F FB lo mid sv m -> dfkA FB m -> selected d c pv -> spills F pv m ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] -> zr_output zr=[] -> -2^31<=code<2^31 -> frm0 fc ->
  0<=k<=49 -> mfSA k d0 d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI G (winArmSAU F FB) m0 m ->
  implMDA R (after_header resv zr d) s driver_post
    (at_header F m pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) s4_other ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros context fp closed valid frame dfk selected0 saved cell empty signed round bound before growth prior.
  pose proof context as (ctx & top & fake & count & reserve).
  pose proof ctx as (_ & floor & depth & height & ceiling & _ & _ & layout & _).
  pose proof fp as (stack_range & _ & image & _).
  assert (range:rng R AddrAUS.d_sc_out 8) by (eapply ExecF.rng_sub;[exact image|vm_compute;easy|vm_compute;easy]).
  pose proof closed as (la & lbl & err & opened).
  pose proof opened as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & memok & stack & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
  assert (lower:ac_lo F+4096<=sp-48 /\ sp<=ac_sp F) by (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  pose proof (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))) as lower_stack.
  apply C.implMDA_prefix23. unfold at_header,Header.header_return,Guard.output_base.
  do 5 zstep.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.enter with (file:=false) (lo:=ac_lo F) (a3:=wz 0);
    [rewrite empty;unfold zlength;cbn;lia|lia|lia|eapply ExecF.rng_sub;[exact stack_range|lia|unfold sp,SAU_DS_FRAME in *;lia]|exact lower_stack|exact memok| |].
  - intros _ mx mu mono good _.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_low. change (V_A F+SAU_V_SIZE<=ac_lo F) in vm_low.
    assert (vat':VAT psegsAUS mx (V_A F) c).
    { eapply rw_cells_transport;[exact vat|exact mu|exact mono|]. rewrite vcells_size.
      cbn [disjoint_from]. split;[left;change (V_A F+648<=sp-48);unfold SAU_V_SIZE in vm_low;lia|exact I]. }
    assert (changed:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes F 48) m mx).
    { eapply munch_weaken;[|exact mu]. intros a safe;exact (proj2 safe). }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_state LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame)
      ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
      ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
      F FB R d d s m mx c c sv lo mid 48 la lbl err ctx top fake count opened frame ltac:(lia) vat' rel wf
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl changed mono good)
      as (current & real & _ & _ & preserved).
    assert (inv:MemInvAc LR HP AI G R d s mx c) by now exists la,lbl,err.
    unfold after_header;rewrite empty;cbn [ZArmsD.keepD].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.implMDA_pure_bindA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    cbn [fst snd]. eapply (finish_selected k d s R _ context fp closed frame dfk saved signed bound before growth prior).
    + split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
      do 16 eexists;exists fr,fc,mx,c. split;[rewrite empty;reflexivity|]. split;[exact round|]. split;[exact inv|].
      split;[exact real|]. split;[exact preserved|]. split;[apply mf_reflA;[change (0<=15);lia|exact (proj1 (proj2 (vw_cur _ (di_wf _ valid))))]|exact valid].
    + exists c;exact (conj inv selected0).
  - intros positive. rewrite empty in positive;contradiction positive;reflexivity.
Qed.
End Driver.
