(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM GzReadFacts GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadCopyDP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzLoadKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU StackA TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailTurnAU GzipAvailTransferAU GzipCopyLoadCellsAU GzipAvailOuterAU
  GzipRuntimePinAU GzLoadWalkPfAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipLoad Require Refill.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzLoadWalkPfAU. Module F:=GzipAvailFrameAU. Module S:=TrampSysStmt2SAU.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation back:=(wz (AddrAUS.f_gz_load+292)). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Lemma count_field R p m : 0<=p -> gz_blkA m p -> gz_fpA R p ->
  shz psegsAUS m p 4 /\ p mod 4=0 /\ amem_rng p 4 /\ rng R p 4 /\ rng R (shadow_of p) 1.
Proof.
  intros pos (aligned & clean & place) (cover & shadow).
  rewrite nshz_248 in shadow by assumption.
  assert (bound:p+248<=2^60) by (unfold amem_rng,SHB in place;intuition lia).
  split;[apply shz0_shz;[lia|lia|];eapply (ShadowKitA.shz0_sub psegsAUS m p 248);first [exact clean|lia]|].
  split;[Z.div_mod_to_equations;lia|]. split;[unfold amem_rng in *;intuition lia|]. split.
  - eapply rng_sub;[exact cover|lia|lia].
  - eapply rng_sub;[exact shadow|lia|change (shadow_of p+1<=shadow_of p+31);lia].
Qed.

Section Loop.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:AU.AsanW.ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list AU.AsanW.ABase.ablock)
    (lo B p fd ai E:Z) (obj:ablk3) (old:list byte) (parent sp gp tp saved_ra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word)
    (fr:bvmap 5 word) (fc:bv 32) (original:mem).
Local Notation base:=(ab3_addr obj). Local Notation cap:=(count old). Local Notation size:=(cap-ai).
Local Notation top:=(bv_unsigned sp). Local Notation inner:=top. Local Notation q:=(inner + -128).
Local Notation H:=p. Local Notation dest:=(base+ai).
Local Notation save:=(W.gld_savedAU v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 saved_ra).
Local Notation frame:=(W.gld_spillAU p H++save).
Local Notation window:=((H,H+4)::F.writes (q-S.READ_DEPTH_A) q tp dest size).
Local Notation buf acc:=(GzipAvailBytes.replace_bytes old (Z.to_nat ai) acc).
Local Notation pre m sy er:=(F.pre resv D T L R m st (F.state d sy er) lb lib fk parent sp tp fc lo B).

Record area:Prop := {
  member:In obj lib; starts:AddrAUS.img_hi<=base; allocation:cap<=ab3_size obj; below:base+ab3_size obj<=ATOP;
  addressable:amem_rng base cap; width:0<cap<=131072; cursor:0<=ai<=cap;
  handle_start:AddrAUS.img_hi<=p; handle_end:p+248<=ATOP; apart:p+248<=base \/ base+cap<=p;
  fd_range:-2^31<=fd<2^31; handle_fp:gz_fpA R p; frame_fp:GzRdOpsNrLeafPfAU.nrl_fpA R 128 inner;
  frame_geo:GzRdOpsNrLeafPfAU.nrl_geoA 128 inner lo; depth_bound:128+S.READ_DEPTH_A<=D;
  owner:exists self,In self lib /\ ab3_addr self=p /\ 248<=ab3_size self
}.
Definition ready acc sy er m :=
  pre m sy er /\ weak m tp /\ (strong original tp -> strong m tp) /\
  rw_cells psegsAUS m base [CB (length old) (buf acc)] /\ shz psegsAUS m base cap /\
  gz_blkA m p /\ rw_cells psegsAUS m (p+28) [C4 (wz fd)] /\
  rw_cells psegsAUS m H [C4 (wz (count acc))] /\ rw_cells psegsAUS m q frame /\
  count acc<=size /\ 0<=er<2^31 /\ munch window original m /\ wmono psegsAUS original m.
Definition head acc sy er ms :=
  exists m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gld_loop_msAU (AddrAUS.f_gz_load+228) p H E dest (wz size) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m inner /\
    ready acc sy er m.
Definition exit (r:Z) (acc:list Z) sy er ms :=
  exists m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    (if r<=?0 then ms=W.gld_loop_msAU (AddrAUS.f_gz_load+292) p H E dest (wz size) back gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m inner
      else W.gld_ret_postAU saved_ra gp tp t0 t1 t2 v0 v1 (wz 0) (wz 0) a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6 fr fc m inner lo ms) /\
    ready acc sy er m /\ -1<=r /\ (0<r->count acc=size).

Lemma turn : area -> forall acc sy er ms, head acc sy er ms -> SysState.sys_wf sy ->
  let '(r,er',bytes,sy'):=SysState.sys_read sy er fd (Z.min (size-count acc) GzReadM.GZ_LOAD_MAX) false in
  evtF psegsAUS R (fun ms'=>if r<=?0 then exit r acc sy' er' ms'
    else if count acc+r<?size then head (acc++bytes) sy' er' ms' else exit r (acc++bytes) sy' er' ms') ms.
Proof.
  intros region acc sy er ms (m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->
    & call & pin & keep_pin & content & shadow & block & descriptor & count_cell & saved & sofar & errno & previous & oldwm) wf.
  destruct region as [listed above fits below app width cursor hstart hend apart fd32 cover fp geo deep (self & listed_handle & handle_addr & handle_size)].
  assert (sz:length (buf acc)=length old) by (apply GzipAvailBytes.size;lia).
  pose proof call as [(_ & _ & _ & _ & parent_limit & sysp & _ & _ & floor & _) (thread & _ & _ & _ & high_limit & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. change (lo<=top-D) in space.
  pose proof (@ATOP_lo rc) as low_bound. pose proof (@ATOP_hi rc) as high_bound.
  assert (q64:bv_unsigned (wz q)=q) by (apply unsigned_lit;change S.READ_DEPTH_A with 4144 in deep;lia).
  assert (fixed:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  destruct (count_field R p m ltac:(intuition lia) block cover) as (clean_count & aligned & hregion & hr & hs).
  assert (child:F.pre resv S.READ_DEPTH_A T L R m st (F.state d sy er) lb lib fk back (wz q) tp fc lo B).
  { eapply GzipAvailOuterAU.push;[exact call|change (0<4144);lia|lia|lia|replace (top-q) with 128 by ring;reflexivity|vm_compute;reflexivity]. }
  set (n:=size-count acc). change GzReadM.GZ_LOAD_MAX with (2^30). rewrite Z.min_l by (unfold n;lia).
  pose proof (GzReadFacts.sys_read_ret_len sy er fd n false wf) as full.
  pose proof (GzReadFacts.sys_read_len sy er fd n false ltac:(unfold n;lia)) as limit.
  pose proof (GzLdBytesU.sys_read_nonpos_nil sy er fd n false ltac:(unfold n;lia)) as no_bytes.
  pose proof (GzReadCopyDP.sys_read_neg sy er fd n false ltac:(unfold n;lia)) as negative.
  pose proof (GzReadCopyDP.sys_read_erange sy er fd n false errno) as er_bound.
  destruct (SysState.sys_read sy er fd n false) as [[[r er'] bytes] sy'] eqn:system. cbn [fst snd] in limit,no_bytes,negative.
  pose proof (GzipAvailTurnAU.read resv T L R m st (F.state d sy er) lb lib fk lo B (GzipAvailTransferAU.Allocated obj)
    (GzipAvailTransferAU.call resv obj) (buf acc) ai (count acc) fd p E inner H
    ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 saved_ra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 fr fc r er' bytes sy') as read.
  cbv zeta in read. cbn [GzipAvailTransferAU.address GzipAvailTransferAU.available] in read. rewrite sz in read.
  assert (raw:W.gld_loop_preAU p fd size dest H (count acc) m R inner save).
  { unfold W.gld_loop_preAU. repeat first [assumption|split;[solve [assumption|intuition lia]|]]. }
  assert (limit_ok:cap<=131072) by lia.
  specialize (read child pin
    (conj listed (conj above (conj fits (conj below (conj app limit_ok)))))
    cursor (proj1 width) ltac:(lia) fd32 (Refill.pack _ _ _ _ _ content shadow) raw
    ltac:(change (SysState.sys_read sy (bv_unsigned (wz er)) fd n false=(r,er',bytes,sy'));rewrite unsigned_lit by lia;exact system)).
  eapply evtF_cut;[exact read|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> &
    changed & mono & loaded & fresh & pinned & keep).
  destruct (Refill.extend psegsAUS mf base old ai acc bytes ltac:(lia) ltac:(lia) (proj1 width) loaded)
    as [all_bytes clean].
  rewrite q64 in changed.
  assert (widen:munch (F.writes (q-S.READ_DEPTH_A) top tp dest size) m mf).
  { eapply munch_weaken;[|exact changed]. intros x out;unfold F.writes in *;cbn [outside] in *;intuition lia. }
  assert (precise:munch window m mf).
  { eapply munch_weaken;[|exact changed]. intros x out;unfold F.writes in *;cbn [outside] in *;intuition lia. }
  destruct (GzipAvailOuterAU.restore resv D T S.READ_DEPTH_A L R st (F.state d sy er) lb lib fk lo B parent sp tp fc back m mf q
    (q-S.READ_DEPTH_A) top dest size obj sy' er' ltac:(change S.READ_DEPTH_A with 4144 in deep;lia) call pin
    ltac:(lia) (Z.le_refl _) listed ltac:(lia) ltac:(lia) widen mono fresh) as (new_pre & new_pin & strong_after).
  assert (hnew:gz_blkA mf p).
  { eapply gz_blkA_munch;[intuition lia| |exact block|exact widen]. intros y band.
    unfold F.writes,TrampSysStmt.errno_ivl. rewrite thread. cbn [outside]. unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
  assert (fdnew:rw_cells psegsAUS mf (p+28) [C4 (wz fd)]).
  { eapply rw_cells_transport;[exact descriptor|exact widen|exact mono|].
    unfold F.writes,TrampSysStmt.errno_ivl. rewrite thread. cbn [disjoint_from cells_size csize];intuition lia. }
  assert (preserved:forall a cs, q<=a -> a+Z.of_nat (cells_size cs)<=top -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mf a cs).
  { intros a cs lower upper data. eapply rw_cells_transport;[exact data|exact changed|exact mono|]. unfold F.writes,TrampSysStmt.errno_ivl.
    rewrite thread. cbn [disjoint_from]. unfold n in *;change S.READ_DEPTH_A with 4144 in deep;intuition lia. }
  assert (count1:rw_cells psegsAUS mf H [C4 (wz (count acc))]).
  { eapply rw_cells_transport;[exact count_cell|exact widen|exact mono|].
    unfold F.writes,TrampSysStmt.errno_ivl. rewrite thread. cbn [disjoint_from cells_size csize];intuition lia. }
  assert (frame1:rw_cells psegsAUS mf q frame) by (apply preserved;[lia|change (q+128<=top);lia|exact saved]).
  assert (next_positive:forall mf2, rw_cells psegsAUS mf2 H [C4 (wz (count (acc++bytes)))] ->
    munch [(H,H+4)] mf mf2 -> wmono psegsAUS mf mf2 -> mem_inv psegsAUS mf2 -> ready (acc++bytes) sy' er' mf2).
  { intros mf2 count2 stores wm valid.
    pose proof new_pre as [(_ & _ & _ & _ & _ & _ & current_errno & _) _].
    assert (err2:rw_cells psegsAUS mf2 (C.gzc_errno_addrA tp) [C4 (wz er')]).
    { eapply rw_cells_transport;[exact (proj1 current_errno)|exact stores|exact wm|].
      change ((errno_addr tp+4<=H \/ H+4<=errno_addr tp) /\ True). rewrite thread;intuition lia. }
    assert (buflen:length (buf (acc++bytes))=length old).
    { apply GzipAvailBytes.size;unfold n in *;rewrite length_app;lia. }
    pose proof (GzipCopyLoadCellsAU.keep resv D T L R mf mf2 st (F.state d sy' er') lb lib fk parent sp tp fc lo B
      q H H 4 self base (buf (acc++bytes)) er') as store. cbv zeta in store;rewrite buflen in store.
    destruct (store ltac:(change S.READ_DEPTH_A with 4144 in deep;lia) new_pre new_pin ltac:(change S.READ_DEPTH_A with 4144 in deep;lia)
       listed_handle handle_addr handle_size hstart hend ltac:(lia) ltac:(lia) ltac:(lia) above ltac:(lia)
       apart hnew all_bytes clean app ltac:(eapply munch_weaken;[|exact stores];intros x off;cbn [outside] in *;tauto)
       wm valid err2) as (after & pin2 & strong2 & block2 & bytes2 & shadow2 & fields).
    split;[exact after|]. split;[exact pin2|]. split;[intuition|]. split;[exact bytes2|]. split;[exact shadow2|].
    split;[exact block2|]. split;[eapply fields;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact fdnew]|].
        split;[exact count2|]. split;[eapply rw_cells_transport;[exact frame1|exact stores|exact wm|change ((q+128<=H \/ H+4<=q) /\ True);change S.READ_DEPTH_A with 4144 in deep;intuition lia]|].
        split;[rewrite length_app,Nat2Z.inj_add;unfold n in *;lia|]. split;[exact er_bound|]. split.
        * eapply munch_trans;[exact previous|eapply munch_trans;[exact precise|]].
          eapply munch_weaken;[|exact stores]. intros x off;unfold F.writes in off;cbn [outside] in *;change S.READ_DEPTH_A with 4144 in off;intuition lia.
        * eapply wmono_trans;[exact oldwm|eapply wmono_trans;eassumption]. }
  destruct (r<=?0) eqn:stopped.
  - specialize (no_bytes (proj1 (Z.leb_le _ _) stopped)). subst bytes. rewrite app_nil_r in all_bytes.
    apply evtF_done. exists mf,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6. rewrite stopped. split;[reflexivity|].
    split.
    + split;[exact new_pre|]. split;[exact new_pin|]. split;[intuition|]. split;[exact all_bytes|]. split;[exact clean|].
      split;[exact hnew|]. split;[exact fdnew|]. split;[exact count1|]. split;[exact frame1|]. split;[exact sofar|].
      split;[exact er_bound|]. split;[eapply munch_trans|eapply wmono_trans];eassumption.
    + apply Z.leb_le in stopped. split;[destruct (Z_lt_ge_dec r 0);[specialize (negative ltac:(lia))|];lia|lia].
  - pose proof (proj1 (Z.leb_gt _ _) stopped) as pos. specialize (full pos).
    assert (total:count (acc++bytes)=count acc+r) by (rewrite length_app,Nat2Z.inj_add;lia).
    pose proof fresh as [(_ & _ & _ & _ & _ & sysp' & _ & _ & _ & valid & _) _].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp') as (_ & stk' & _). rewrite q64 in stk'.
    destruct (count_field R p mf ltac:(intuition lia) hnew cover) as (cs & _).
    assert (rd:W.gld_rd_preAU p H (count acc) mf R inner lo save).
    { unfold W.gld_rd_preAU. split;[lia|]. split;[exact count1|]. split;[exact cs|].
      split;[exact aligned|]. split;[exact hregion|]. split;[exact hr|]. split;[exact hs|].
      split;[exact (conj frame1 (conj stk' (conj valid (conj geo fp))))|left;change S.READ_DEPTH_A with 4144 in deep;lia]. }
    destruct (count acc+r<?size) eqn:more.
    + eapply evtF_mono;[eapply W.gz_load_read_more_walkAU;first [exact rd|exact pos|apply (proj1 (Z.ltb_lt _ _) more)|lia]|].
      intros ms (a2' & mf2 & -> & count2 & frame2 & stores & valid2 & stk2 & wm).
      exists mf2,back,i0,i1,i2,(wz (count acc+r)),(wz (count acc)),a2',b3,b4,b5,b6,b7,i3,i4,i5,i6.
      split;[reflexivity|eapply next_positive;[now rewrite total|exact stores|exact wm|exact valid2]].
    + eapply evtF_mono;[eapply W.gz_load_read_enough_walkAU;first [exact rd|exact pos|apply (proj1 (Z.ltb_ge _ _) more)|unfold n in *;lia]|].
      intros ms (a2' & mf2 & returned & count2 & stores & valid2 & wm). exists mf2,i0,i1,i2,(wz 0),a2',b3,b4,b5,b6,b7,i3,i4,i5,i6.
      rewrite stopped. split;[exact returned|]. split;[eapply next_positive;[now rewrite total|exact stores|exact wm|exact valid2]|].
      rewrite total. apply Z.ltb_ge in more;unfold n in *;lia.
Qed.
Theorem run acc sy er ms : area -> head acc sy er ms -> SysState.sys_wf sy -> count acc<size ->
  evtF psegsAUS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat size)) fd size acc sy er in exit r bytes sy' er' final) ms.
Proof. intros region. apply GzLoadKitF.load_loop_evtF. intros a s e m ready_ wf _. exact (turn region a s e m ready_ wf). Qed.

Theorem from_empty sy er ms : area -> head [] sy er ms -> SysState.sys_wf sy ->
  evtF psegsAUS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat size)) fd size [] sy er in exit r bytes sy' er' final) ms.
Proof.
  intros region initial wf. destruct (Z.eq_dec size 0) as [empty|room];[|eapply run;[exact region|exact initial|exact wf|pose proof (cursor region);cbn;lia]].
  pose proof (turn region [] sy er ms initial wf) as step.
  rewrite empty in step |- *. cbn [Z.to_nat GzLoadKitP.load_run length Z.of_nat Z.sub Z.min] in step |- *.
  pose proof (GzReadFacts.sys_read_ret_len sy er fd 0 false wf) as poslen.
  pose proof (GzReadFacts.sys_read_len sy er fd 0 false (Z.le_refl _)) as size0.
  replace (Z.min (0-Z.of_nat 0) GzReadM.GZ_LOAD_MAX) with 0 in step |- * by reflexivity.
  destruct (SysState.sys_read sy er fd 0 false) as [[[r e] bytes] s] eqn:outcome.
  cbn [fst snd] in size0. assert (done_:(r<=?0)=true) by (apply Z.leb_le;destruct (Z_lt_ge_dec 0 r);[specialize (poslen ltac:(lia))|];lia).
  rewrite done_ in step |- *. exact step.
Qed.
End Loop.
