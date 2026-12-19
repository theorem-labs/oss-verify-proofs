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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailPrepareAU GzipAvailStartAU GzipAvailOuterAU GzipAvailTurnsAU
  GzAvailLoadWalkPfAU GzRdOpsNrLeafPfAU GzLoadWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzAvailLoadWalkPfAU. Module S:=GzipAvailStartAU. Module P:=GzipAvailPrepareAU.
Module O:=GzipAvailOuterAU. Module F:=GzipAvailFrameAU. Module Loop:=GzipAvailTurnsAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation E:=S.E. Local Notation depth:=TrampSysStmt2SAU.READ_DEPTH_A.
Module G:=GzLoadWalkPfAU.
Local Notation site:=(wz (AddrAUS.f_gz_avail+436)).
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:AU.AsanW.ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list AU.AsanW.ABase.ablock).
Local Notation sys:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation errno0:=(DslZlibS.zt_errno (DState.d_t d)).
Theorem call ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B p g table bi obj self nin old ms
    r got sy er :
  let m:=ms_mem ms in let top:=bv_unsigned sp in let inner:=top-80 in let q:=inner-128 in let H:=top-68 in
  let base:=ab3_addr obj in let ai:=gz_avail_in g in let cap:=count old in let dest:=base+ai in
  let sv:=W.gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra in
  208+depth<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  W.gav_join_postAU p ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc m lo ms ->
  P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> gz_size g=cap -> 0<=ai<=cap ->
  -2^31<=gz_fd g<2^31 -> P.fields m p g nin base -> gz_fpA R p ->
  rw_cells psegsAUS m base [CB (length old) old] -> shz psegsAUS m base cap -> amem_rng base cap ->
  GzLoadKitP.load_run (S (Z.to_nat (cap-ai))) (gz_fd g) (cap-ai) [] sys 0=(r,got,sy,er) ->
  evtF psegsAUS R (fun final=>exists m1 j,
    Loop.exit resv D T L R st d lb lib fk lo B p (gz_fd g) ai E obj old ra sp gp tp site
      (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz SHB) (wz (Z.shiftr p 3+17)) (wz (shadow_of p+18)) (wz (shadow_of p+6))
      s7 s8 s9 s10 s11 f fc m1 r got sy er final /\
    rw_cells psegsAUS m1 inner [CB 12 j] /\ rw_cells psegsAUS m1 (inner+16) sv /\
    P.fields m1 p (gz_set_again 0 g) nin base /\
    F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B /\ weak m1 tp /\ (strong m tp->strong m1 tp) /\
    munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m m1 /\ wmono psegsAUS m m1) ms.
Proof.
  intros m top inner q H base ai cap dest sv deep call pinned join region fit width size bounds fd32 fields cover data clean app model.
  change depth with 4144 in deep. pose proof region as [listed above below _ _ selfaddr hsize hbase hend apart _].
  pose proof fields as [block fd capcell incell agcell eof next aicell]. fold ai in aicell. fold base in incell.
  pose proof call as [(_ & _ & _ & _ & _ & sys0 & _ & _ & floor & _) (_ & align & _)].
  change (ATOP+4096<=lo) in floor. pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (syscells & _ & room).
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). assert (hpos:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  destruct (S.facts resv D T L R m st d lb lib fk ra sp tp fc lo B call) as (places & env & thread & shbase & errcell & local).
  destruct (places 80 top ltac:(lia) ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & fp).
  destruct (places 128 inner ltac:(lia) ltac:(unfold inner,top;lia) ltac:(unfold inner,top;lia)
    ltac:(unfold inner,top;rewrite Zminus_mod,align;reflexivity)) as (geoin & fpin).
  destruct env as (epos & ebound & ealign & eapp & eshadow & efp & esf).
  destruct (local H ltac:(unfold H,top;lia) ltac:(unfold H,top;lia)) as (hfp & hsf).
  assert (inner64:bv_unsigned (wz (top+ -80))=inner) by (apply unsigned_lit;unfold inner,top;destruct geo as (_ & _ & ceiling & _);lia).
  destruct join as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & junk & m0 & shape & saved & _ & valid & stack & _).
  assert (memory:m=m0) by (unfold m;rewrite shape;reflexivity). subst m0.
  change (rw_cells psegsAUS m inner (CB 16 junk::sv)) in saved.
  pose proof (rw_cells_split_CB psegsAUS m inner [] 16 junk sv [12;4]%nat saved eq_refl) as splitframe.
  cbn [List.app mk_CB_cells] in splitframe. set (j:=firstn 12 junk) in *.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m inner _ 0 1 splitframe) as keepj.
  replace (inner+0) with inner in keepj by ring.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m inner _ 1 1 splitframe) as hraw.
  change (rw_cells psegsAUS m (inner+12) [CB 4 (firstn 4 (skipn 12 junk))]) in hraw.
  replace (inner+12) with H in hraw by (unfold inner,H;ring).
  destruct (GzqLocalsP.rw_cells_CB4_C4 psegsAUS _ _ _ hraw) as (hword & h0).
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m inner _ 2 8 splitframe) as keepsv.
  change (rw_cells psegsAUS m (inner+16) sv) in keepsv.
  assert (tail:W.gav_tail_preAU p ai base cap m R top).
  { unfold W.gav_tail_preAU. rewrite size in capcell. repeat first [assumption|split;[solve [assumption|lia]|]]. }
  eapply evtF_cut;[rewrite shape;eapply W.gz_avail_load_call_walkAU;exact tail|].
  intros child ->. assert (entry:G.gld_entry_preAU (wz p) (wz (top + -80)) p (gz_again g) m R lo).
  { unfold G.gld_entry_preAU;rewrite inner64,unsigned_lit by lia. repeat first [assumption|split;[solve [assumption|reflexivity|left;unfold inner,top;lia]|]]. }
  eapply evtF_cut;[eapply G.gz_load_entry_walkAU;exact entry|].
  intros mid (spill & mb & -> & savedb & zero & mu & good & stackb & wmb).
  rewrite inner64 in savedb,stackb,mu |- *. replace (ai+base) with dest by (unfold dest;ring).
  assert (errb:rw_cells psegsAUS mb E [C4 (wz errno0)]).
  { eapply rw_cells_transport;[exact errcell|exact mu|exact wmb|]. cbn [disjoint_from cells_size csize];unfold inner,top;intuition lia. }
  assert (mu1:munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mb).
  { eapply munch_weaken;[|exact mu]. intros x off;cbn [outside] in *;unfold q,inner in *;intuition lia. }
  destruct (S.after_retry resv D T L R m mb st d lb lib fk ra sp tp fc lo B q table p g bi obj self nin old errno0
    ltac:(lia) call pinned ltac:(unfold q,inner,top;lia) region fit fields data clean app mu1 wmb good zero ltac:(rewrite thread;exact errb))
    as (callb & pinb & keepb & fieldsb & datab & cleanb).
  rewrite O.state_same in callb. destruct (S.facts resv D T L R mb st d lb lib fk ra sp tp fc lo B callb)
    as (_ & (_ & _ & _ & _ & shadowb & _) & _).
  pose proof (P.handle _ _ _ _ _ fieldsb) as blockb.
  destruct (Loop.count_shadow resv D T L R st d lb lib fk lo B ra sp tp fc sys errno0 mb
     ltac:(change depth with 4144;lia) ltac:(rewrite O.state_same;exact callb)) as (hshadow & halign & happ).
  assert (hb:rw_cells psegsAUS mb H [C4 (wz (bv_unsigned hword))]).
  { rewrite Z_to_bv_bv_unsigned. eapply rw_cells_transport;[exact h0|exact mu|exact wmb|].
    cbn [disjoint_from cells_size csize];unfold H,inner,top;intuition lia. }
  match type of savedb with rw_cells _ _ _ ?cs=>assert (before:G.gld_errno_ret_preAU p E errno0 H (bv_unsigned hword) mb R inner lo cs) end.
  { unfold G.gld_errno_ret_preAU. repeat first [assumption|split;[solve [assumption|lia]|]].
    split;[exact (conj savedb (conj stackb (conj good (conj geoin fpin))))|].
    repeat first [assumption|split;[solve [assumption|left;unfold H,inner,top;lia|right;unfold H,inner,top;lia]|]]. }
  eapply evtF_cut;[eapply F_errno_location.errno_location_spec;exact (proj1 fpin)|].
  intros mid ->. replace (wz (bv_unsigned tp + -164)) with (wz E) by (rewrite thread;reflexivity).
  replace (ret_pc _) with (wz (AddrAUS.f_gz_load+120)) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_cut;[eapply G.gz_load_errno_ret_walkAU;[exact before|unfold dest;lia]|].
  intros start (c0 & c1 & c2 & m1 & -> & frame1 & err1 & h1 & mu2 & good1 & stack1 & wm2).
  assert (writes:munch [(q,top);(p+76,p+80);TrampSysStmt.errno_ivl tp] m m1).
  { eapply munch_trans;[exact mu1|eapply munch_weaken;[|exact mu2]]. intros x off.
    unfold TrampSysStmt.errno_ivl in off;rewrite thread in off;cbn [outside] in *;unfold E,q,H,inner in *;intuition lia. }
  assert (zero1:rw_cells psegsAUS m1 (p+76) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact zero|exact mu2|exact wm2|]. cbn [disjoint_from cells_size csize];unfold H,inner,top;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wmb wm2) as mono.
  destruct (S.after_retry resv D T L R m m1 st d lb lib fk ra sp tp fc lo B q table p g bi obj self nin old 0
    ltac:(lia) call pinned ltac:(unfold q,inner,top;lia) region fit fields data clean app writes mono good1 zero1 ltac:(rewrite thread;exact err1))
    as (call1 & pin1 & keep1 & fields1 & data1 & clean1).
  assert (parent_kept:forall a cs,inner<=a -> a+Z.of_nat (cells_size cs)<=top ->
    (a+Z.of_nat (cells_size cs)<=H \/ H+4<=a) -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS m1 a cs).
  { intros a cs lower upper away cell. eapply rw_cells_transport;[|exact mu2|exact wm2|].
    - eapply rw_cells_transport;[exact cell|exact mu|exact wmb|]. cbn [disjoint_from];unfold inner,top in *;intuition lia.
    - cbn [disjoint_from];unfold inner,top in *;intuition lia. }
  assert (area:Loop.area D R lib lo p (gz_fd g) ai obj old sp) by
    (constructor;first [assumption|change depth with 4144;intuition lia|intuition lia]).
  match goal with |- evtF _ _ _ ?initial=>pose proof (Loop.from_empty resv D T L R st d lb lib fk lo B p (gz_fd g) ai E obj old
    ra sp gp tp site (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz SHB) (wz (Z.shiftr p 3+17)) (wz (shadow_of p+18)) (wz (shadow_of p+6))
    s7 s8 s9 s10 s11 f fc m1 sys 0 initial area) as run end. rewrite model in run.
  eapply evtF_mono;[eapply run;[|exact (SysCellsP.sys_cells_wf _ _ _ _ syscells)]|].
  - do 17 eexists. split;[reflexivity|]. unfold Loop.ready. rewrite GzipAvailBytes.empty.
    split;[exact call1|]. split;[exact pin1|]. split;[tauto|]. split;[exact data1|]. split;[exact clean1|].
    split;[exact (P.handle _ _ _ _ _ fields1)|]. split;[exact (P.fd _ _ _ _ _ fields1)|].
    split;[exact h1|]. split;[exact frame1|]. split;[cbn;lia|]. split;[lia|]. exact (conj (munch_refl _ _) (wmono_refl _ _)).
  - intros end_ exit. exists m1,j. split;[exact exit|]. split.
    + eapply parent_kept;[lia|change (inner+12<=top);unfold inner;lia|left;change (inner+12<=H);unfold inner,H;lia|exact keepj].
    + split;[eapply parent_kept;[lia|change (inner+16+64<=top);unfold inner;lia|right;unfold inner,H;lia|exact keepsv]|].
      exact (conj fields1 (conj call1 (conj pin1 (conj keep1 (conj writes mono))))).
Qed.
End Run.
