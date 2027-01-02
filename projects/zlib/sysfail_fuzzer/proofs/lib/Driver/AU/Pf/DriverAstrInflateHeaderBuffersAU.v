(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderRetainAU DriverAstrInflateHeaderScopeAU DriverAstrRetainedGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module O := HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderRetainAU DriverAstrRetainedGrantAU DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamStateA StreamAreaA A_sitesA AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Allocate.
 Context {rc:runConstT}.
 Variable resv:list(Z*Z).
 Local Notation ctx18:=(O.ctx18 resv).
 Local Notation st18c:=(O.st18c LR HP AI).
 Local Notation room18:=O.room18. Local Notation src18:=O.src18.
 Local Notation mZA18:=(O.mZA18 resv).
 Local Notation zas_post18:=(O.zas_post18 LR HP AI DriverAstrInflateHeaderScopeAU.pending).
 Local Notation G18:=DriverAstrInflateHeaderScopeAU.pending.
 Local Notation zab_post18:=(O.zab_post18 AI G18).
 Lemma buffer :  forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (w80 : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb : Z) (bl : list (Z * Z)) (k : Z)
      (n : N) (nz : Z) (RET : Z)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> G18 F FB RNG d s m sv w80 slot hn z st pv hb bl -> room18 d0 k d -> 0 <= k -> frm0 fc -> rw_cells psegsAUS m (ac_s1 F+88) [C8(wz (V_A F))] ->
    Z.of_N n = nz -> 0 < nz <= 256 -> (RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.extra_alloc \/ RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.name_alloc \/ RET = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.comment_alloc) ->
    implMDA RNG (mZA18 n d) s
      (fun r s' RNG' ms' => zab_post18 F FB RNG d0 k m sv w80 slot hn z st pv hb bl nz RET rcw s6 s7 s8 s9 s11
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz nz)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)).

 Proof.
  intros F FB R d0 d s m sv w80 slot hn z st pv hb bl k n nz ret rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s11 t3 t4 t5 t6 fr fc
   (ctx & top & fake & len & reserved)
   (c & node & pre & tail & LBL & er & w72 & before & track & bytes & inv & origin & mapped & eh & et & eb & source
    & fp & ((lo & mid & df) & cell72 & cell80 & hncell) & fk)
   (base_room & gz & frame & di) kbound f0 vm88 size nb returns.
  subst nz. set (sz:=Z.of_N n) in *. set (LA:=pre++(node,hb-16,96)::tail) in *. set (G:=arm_ctxA F FB) in *.
  assert (closed:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists LA,LBL,er).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (_ & _ & _ & _ & _ & heap0 & _).
  unfold O.mZA18,arm_regsSAU. replace n with (Z.to_N sz) at 1 by (unfold sz;lia).
  replace (ac_s1 F) with (ac_s1 F-0) at 1 by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (DriverAstrRetainedGrantAU.call resv F FB R d s m c sz 0 LA LBL er);first [exact ctx|exact top|exact fake|exact fp|exact inv|exact reserved|lia|reflexivity].
  - intros [ok dx] sx Rx ms (grow & y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx & -> & common & hull & branch).
    rewrite Z.sub_0_r in *. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ grow) as grown.
    assert (fpx:fpA F Rx) by (change (fpA (arm_ctxA F FB) Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
    pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
    pose proof ctx as (_ & low & depth & height & ceiling & _). unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
    assert (cells:DriverAstrDeflateNewFrameAU.above F m mx) by (intros a cs lb ub data;exact (above a cs data lb ub)).
    destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ctx top fake len closed df fk cells pres) as (dfx & fkx & pr).
    pose proof (above _ _ cell72 ltac:(lia) ltac:(cbn;lia)) as c72. pose proof (above _ _ cell80 ltac:(lia) ltac:(cbn;lia)) as c80.
    pose proof (above _ _ hncell ltac:(lia) ltac:(cbn;lia)) as chn.
    assert (pcback:MState.ret_pc (wz ret)=wz ret) by (destruct returns as [eq|[eq|eq]];subst ret;apply bv_eq;vm_compute;reflexivity).
    pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zpres).
    assert (subtail:incl tail LA) by (intros b i;unfold LA;apply in_or_app;right;now right).
    assert (subpre:incl (pre++[(node,hb-16,96)]) LA).
    { intros b i;apply in_app_or in i as [i|[<-|[]]];unfold LA;apply in_or_app;[now left|right;now left]. }
    pose proof (DriverAstrInflateHeaderRetainAU.zeros G R s LA LBL m mx (ac_s1 F) site heap0 zpres _ subpre bytes) as previous.
    assert (above_lo:ac_lo G<=ac_s1 F) by (change (ac_lo F<=ac_s1 F);lia).
    rewrite pcback. unfold O.zab_post18;cbn [fst snd]. split;[exact grown|]. destruct ok.
    + destruct branch as (p & a & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & original & fresh & _).
      set (cg:=set_arena c a (mv_live c+(16+sz))).
      assert (opened:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI G Rx (FilingModel.grant d p (16+sz)) sx mx cg ((p,a,16+sz)::LA) LBL er).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.close G d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common);
        first [exact vat|exact rel|exact wf|exact chain|exact scratch|exact heap|solve [intros X;exact X]|reflexivity|idtac].
        eapply (DriverAstrStreamLawsAU.arena);[reflexivity|reflexivity|reflexivity|reflexivity|exact original]. }
      assert (inclusion:incl (LBa G LA LBL) (LBa G ((p,a,16+sz)::LA) LBL)).
      { intros b inside. unfold LBa in *. apply in_app_or in inside as [inside|inside];apply in_or_app;[left|now right].
        apply in_map_iff in inside as (x & <- & inside). apply in_map. apply in_app_or in inside as [ix|ix];apply in_or_app;[now left|right;now right]. }
      pose proof (DriverAstrInflateHeaderRetainAU.baseline G R s LA LBL m mx (ac_s1 F) site heap0 zpres before (pws c) tail Rx _ _ subtail origin mapped heap inclusion) as old.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry G Rx sx mx p a LA LBL sz ltac:(lia) heap) as (_ & pos & _).
      exists (a+16),fc,mx. split;[unfold O.ret18;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact pos|]. split.
      { exists cg,node,((p,a,16+sz)::pre),tail,LBL,er,w72,before.
        split;[now apply DriverAstrInflateHeaderScopeAU.obtained|]. split.
        { intros p' a' t [e|member];[injection e as <- <- <-;replace (16+sz-16) with sz by lia;exact fresh|exact (previous _ _ _ member)]. }
        split;[exact opened|]. split;[exact old|]. split;[exact mapped|]. split;[exact eh|]. split;[exact et|]. split;[exact eb|].
        split;[exact source|]. split;[exact fpx|]. split;[exact (conj (ex_intro _ lo (ex_intro _ mid dfx)) (conj c72 (conj c80 chn)))|exact fkx]. }
      split;[apply (above _ _ vm88);[lia|cbn;lia]|]. split;[exact pr|]. split;[exact base_room|]. split;[exact gz|]. split;[|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zgrantA_dinv;[exact di|lia|exact live]].
      replace k with (k+0) by lia. eapply ArmKitPA.mf_transA;[exact frame|apply FilingModel.granted;exact (proj1 (proj2(vw_cur _ (di_wf _ di))))|lia|lia].
    + destruct branch as (-> & -> & vat & chain & scratch & heap & original).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.refused G d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common vat chain scratch heap original) as reopened.
      pose proof (DriverAstrInflateHeaderRetainAU.baseline G R s LA LBL m mx (ac_s1 F) site heap0 zpres before (pws c) tail Rx _ _ subtail origin mapped heap (fun _ i=>i)) as old.
      exists 0,fc,mx. split;[unfold O.ret18;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[reflexivity|]. split.
      { exists c,node,pre,tail,LBL,er,w72,before. split;[now apply DriverAstrInflateHeaderScopeAU.missing|]. split;[exact previous|].
        split;[exact reopened|]. split;[exact old|]. split;[exact mapped|]. split;[exact eh|]. split;[exact et|]. split;[exact eb|].
        split;[exact source|]. split;[exact fpx|]. split;[exact (conj (ex_intro _ lo (ex_intro _ mid dfx)) (conj c72 (conj c80 chn)))|exact fkx]. }
      split;[apply (above _ _ vm88);[lia|cbn;lia]|]. split;[exact pr|exact (conj base_room (conj gz (conj frame di)))].
 Qed.
End Allocate.
