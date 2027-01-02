(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailPrepareA GzipAvailStartA GzipAvailOuterA GzipAvailTurnsA
  GzAvailLoadWalkPfA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module W:=GzAvailLoadWalkPfA. Module S:=GzipAvailStartA. Module P:=GzipAvailPrepareA.
Module O:=GzipAvailOuterA. Module F:=GzipAvailFrameA. Module Loop:=GzipAvailTurnsA.
Local Notation weak:=(GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation strong:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation E:=S.E. Local Notation depth:=TrampSysStmt2SA.READ_DEPTH_A.
Local Notation back:=(wz (AddrAS.f_gz_avail+552)).
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list ABase.ablock).
Local Notation sys:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation errno0:=(DslZlibS.zt_errno (DState.d_t d)).
Theorem call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 f fc lo B p g table bi obj self nin old ms
    r got sy er :
  let m:=ms_mem ms in let top:=bv_unsigned sp in let q:=top-176 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let sv:=W.gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  176+depth<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  W.gav_join_postA p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 f fc m lo ms ->
  P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> gz_size g=cap -> 0<=ai<=cap ->
  -2^31<=gz_fd g<2^31 -> P.fields m p g nin base -> gz_fpA R p ->
  rw_cells psegsAS m base [CB (length old) old] -> shz psegsAS m base cap -> amem_rng base cap ->
  GzLoadKitP.load_run (S (Z.to_nat (cap-ai))) (gz_fd g) (cap-ai) [] sys 0=(r,got,sy,er) ->
  evtF psegsAS R (fun final=>exists m1 j,
    Loop.exit resv T L R st d lb lib fk lo B p (gz_fd g) ai E top obj old gp tp f fc m1 r got sy er final /\
    rw_cells psegsAS m1 (top + -176) (W.gav_spill2A j p++sv) /\
    P.fields m1 p (gz_set_again 0 g) nin base /\
    F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B /\ weak m1 tp /\ (strong m tp->strong m1 tp) /\
    munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m m1 /\ wmono psegsAS m m1) ms.
Proof.
  intros m top q base ai cap sv deep call pinned join region fit width size bounds fd32 fields cover data clean app model.
  change depth with 4144 in deep. pose proof region as [listed above below _ _ selfaddr hsize hbase hend apart _].
  pose proof fields as [block fd capcell incell agcell eof next aicell]. fold ai in aicell. fold base in incell.
  pose proof call as [(_ & _ & _ & _ & _ & sys0 & _ & _ & floor & _) (_ & align & _)].
  change (ATOP+4096<=lo) in floor. pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (syscells & _ & room).
  pose proof (@ATOP_lo rc). assert (handle_above:0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity).
  destruct (S.facts resv D T L R m st d lb lib fk ra sp tp fc lo B call) as (places & env & thread & shbase & errcell & _).
  destruct (places 176 top ltac:(lia) ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & fp).
  destruct env as (epos & ebound & ealign & eapp & eshadow & efp & esf).
  destruct join as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j & m0 & shape & saved & _ & valid & stack & _).
  assert (memory:m=m0) by (unfold m;rewrite shape;reflexivity). subst m0.
  assert (tail:W.gav_tail_preA p ai base cap (gz_again g) m R top lo (CB 72 j::sv)).
  { unfold W.gav_tail_preA. rewrite size in capcell. repeat first [assumption|split;[solve [assumption|lia]|]].
    split;[exact (conj saved (conj stack (conj valid (conj geo fp))))|]. split;[left;unfold top;lia|exact cover]. }
  eapply evtF_cut;[rewrite shape;eapply W.gz_avail_load_tail_walkA;exact tail|].
  intros mid (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & j0 & j8 & mb & -> &
    savedb & zero & mu & good & stackb & wmb).
  assert (errb:rw_cells psegsAS mb E [C4 (wz errno0)]).
  { eapply rw_cells_transport;[exact errcell|exact mu|exact wmb|]. cbn [disjoint_from cells_size csize];unfold top;intuition lia. }
  assert (mu1:munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mb).
  { eapply munch_weaken;[|exact mu]. intros x off;cbn [outside] in *;tauto. }
  destruct (S.after_retry resv D T L R m mb st d lb lib fk ra sp tp fc lo B q table p g bi obj self nin old errno0
    ltac:(lia) call pinned ltac:(unfold q,top;lia) region fit fields data clean app mu1 wmb good zero ltac:(rewrite thread;exact errb))
    as (callb & pinb & keepb & fieldsb & datab & cleanb).
  rewrite O.state_same in callb. destruct (S.facts resv D T L R mb st d lb lib fk ra sp tp fc lo B callb)
    as (_ & (_ & _ & _ & _ & shadowb & _) & _).
  pose proof (P.handle _ _ _ _ _ fieldsb) as blockb.
  assert (before:W.gav_errno_ret_preA p ai cap E errno0 mb R top lo (W.gav_spillA j0 j8 p++sv)).
  { unfold W.gav_errno_ret_preA. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact errb|].
    split;[exact shadowb|]. split;[exact ealign|]. split;[exact eapp|]. split;[exact blockb|].
    split;[exact (conj savedb (conj stackb (conj good (conj geo fp))))|].
    repeat first [assumption|split;[solve [assumption|left;unfold top;lia]|]]. }
  eapply evtF_cut;[eapply F_errno_location.errno_location_spec;exact (proj1 fp)|].
  intros mid ->. replace (wz (bv_unsigned tp + -164)) with (wz E) by (rewrite thread;reflexivity).
  replace (ret_pc _) with (wz (AddrAS.f_gz_avail+448)) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_cut;[eapply W.gz_avail_errno_ret_walkA;exact before|].
  intros start (v0 & v1 & j1 & m1 & -> & saved1 & err1 & mu2 & good1 & stack1 & wm2).
  assert (writes:munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m m1).
  { eapply munch_trans;[exact mu1|eapply munch_weaken;[|exact mu2]]. intros x off.
    unfold TrampSysStmt.errno_ivl in off;rewrite thread in off;cbn [outside] in *;unfold E in *;tauto. }
  assert (zero1:rw_cells psegsAS m1 (p+76) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact zero|exact mu2|exact wm2|]. cbn [disjoint_from cells_size csize];unfold top;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wmb wm2) as mono.
  destruct (S.after_retry resv D T L R m m1 st d lb lib fk ra sp tp fc lo B q table p g bi obj self nin old 0
    ltac:(lia) call pinned ltac:(unfold q,top;lia) region fit fields data clean app writes mono good1 zero1 ltac:(rewrite thread;exact err1))
    as (call1 & pin1 & keep1 & fields1 & data1 & clean1).
  assert (child:F.pre resv depth T L R m1 st (F.state d sys 0) lb lib fk back (wz (top + -176)) tp fc lo B).
  { eapply O.push;[exact call1|change (0<4144);lia|change depth with 4144;unfold top;lia|unfold top;lia|
      replace (bv_unsigned sp-(top + -176)) with 176 by (unfold top;ring);reflexivity|vm_compute;reflexivity]. }
  assert (area:Loop.area R lib p (gz_fd g) ai top obj old) by
    (constructor;first [assumption|intuition lia]).
  match goal with |- evtF _ _ _ ?initial=>pose proof (Loop.from_empty resv T L R st d lb lib fk lo B p (gz_fd g) ai E top obj old gp tp f fc m1 sys 0
      initial area) as run end. rewrite model in run.
  eapply evtF_mono;[eapply run;[|exact (SysCellsP.sys_cells_wf _ _ _ _ syscells)]|].
  - do 17 eexists. split;[reflexivity|]. unfold Loop.ready. rewrite GzipAvailBytes.empty.
    split;[exact child|]. split;[exact pin1|]. split;[tauto|]. split;[exact data1|]. split;[exact clean1|].
    split;[exact (P.handle _ _ _ _ _ fields1)|]. split;[exact (P.fd _ _ _ _ _ fields1)|].
    split;[unfold cap in bounds;cbn;lia|]. split;[lia|]. exact (conj (munch_refl _ _) (wmono_refl _ _)).
  - intros end_ exit. exists m1,j1. exact (conj exit (conj saved1 (conj fields1 (conj call1 (conj pin1 (conj keep1 (conj writes mono))))))).
Qed.
End Run.
