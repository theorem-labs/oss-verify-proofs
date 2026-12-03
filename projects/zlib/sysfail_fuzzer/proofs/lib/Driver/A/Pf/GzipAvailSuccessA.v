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
  GzAvailLoadWalkPfA GzRdOpsNrLeafPfA GzipAvailFinishA WriterCommitA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module W:=GzAvailLoadWalkPfA. Module S:=GzipAvailStartA. Module P:=GzipAvailPrepareA.
Module O:=GzipAvailOuterA. Module F:=GzipAvailFrameA. Module Loop:=GzipAvailTurnsA.
Local Notation weak:=(GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation strong:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation E:=S.E. Local Notation depth:=TrampSysStmt2SA.READ_DEPTH_A.
Local Notation back:=(wz (AddrAS.f_gz_avail+552)).
Module K:=GzipAvailFinishA.
Section Success.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list ABase.ablock).
Local Notation sys:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation errno0:=(DslZlibS.zt_errno (DState.d_t d)).
Theorem cases ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er :
  let top:=bv_unsigned sp in let q:=top-176 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let n:=cap-ai in let after:=GzipAvailBytes.replace_bytes old (Z.to_nat ai) got in
  let sv:=W.gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let phase:=F.writes (q-depth) q tp (base+ai) n in
  176+depth<=D -> (0<=r \/ (r= -1 /\ er=11 /\ got<>[])) -> P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> 0<=ai<=cap ->
  amem_rng base cap -> gz_fpA R p -> F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B -> weak m1 tp ->
  rw_cells psegsAS m1 (top + -176) (W.gav_spill2A j p++sv) -> P.fields m1 p (gz_set_again 0 g) nin base ->
  Loop.exit resv T L R st d lb lib fk lo B p (gz_fd g) ai E top obj old gp tp f fc m1 r got sy er ms ->
  evtF psegsAS R (fun final=>let mf:=ms_mem final in
     K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf final /\
     K.accepted_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base (ai+count got)
       (if r=?0 then 1 else 0) old m1 mf phase after) ms.
Proof.
  intros top q base ai cap n after sv phase deep outcome region fits width bounds app cover origin p0 saved fields
    (mr & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & -> & ready & _).
  destruct ready as (child & pin & kp & data & clean & blk & fd & amount & erange & reads & mono).
  pose proof region as [listed above below _ selfmem addr hsize hbase hend apart _].
  pose proof origin as [(_ & _ & _ & _ & ceiling & sys0 & _ & _ & floor & _) (thread & align & _ & _ & upper & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & stk0 & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  change depth with 4144 in deep. assert (qu:bv_unsigned (wz (top+ -176))=q) by (apply unsigned_lit;unfold q,top;lia).
  rewrite qu in reads. fold phase in reads. assert (small:0<AddrAS.img_hi /\ TrampSysStmt.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\
      errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB)
    by (repeat split;first [apply Z.ltb_lt;reflexivity|apply Z.leb_le;reflexivity]).
  destruct (S.facts resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B origin) as (places & _).
  destruct (places 176 top ltac:(lia) ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & fp).
  assert (rq:lo<=q-depth) by (change depth with 4144;unfold q,top;lia).
  assert (parent:F.pre resv D T L R mr st (F.state d sy er) lb lib fk ra sp tp fc lo B).
  { eapply (proj1 (O.restore resv D T depth L R st (F.state d sys 0) lb lib fk lo B ra sp tp fc back m1 mr (top+ -176)
      (q-depth) q (base+ai) n obj sy er ltac:(lia) origin p0 rq ltac:(unfold q,top;lia) listed ltac:(lia)
      ltac:(unfold n,cap,base in *;lia) reads mono child)). }
  pose proof (K.handle_kept resv D T L R m1 mr st (F.state d sys 0) lb lib fk ra sp tp fc lo B
    (q-depth) q (base+ai) n table p (gz_set_again 0 g) bi obj self nin origin ltac:(destruct region;constructor;assumption) fields rq ltac:(lia)
    ltac:(unfold n,cap,base in *;lia) ltac:(unfold amem_rng,n,cap,base in *;intuition lia) reads mono) as untouched.
  destruct untouched as [block fd' cap' incell retry eofcell next aicell].
  assert (frame:rw_cells psegsAS mr (top + -176) (W.gav_spill2A j p++sv)).
  { eapply rw_cells_transport;[exact saved|exact reads|exact mono|]. unfold phase,F.writes,TrampSysStmt.errno_ivl;rewrite thread.
    cbn [disjoint_from]. change (Z.of_nat (cells_size (W.gav_spill2A j p++sv))) with 176;unfold q,top,n,base in *;intuition lia. }
  pose proof child as [(_ & _ & _ & _ & _ & childsys & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ childsys) as (_ & stack & _). rewrite qu in stack.
  assert (len:length after=length old) by (apply GzipAvailBytes.size;unfold cap,n in *;lia).
  assert (done_:forall mb flag ra0 b0 b1 b2,
     K.flagged p (r<?0) mr mb flag -> flag=(if r=?0 then 1 else 0) ->
     evtF psegsAS R (fun final=>let mf:=ms_mem final in
     K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf final /\
     K.accepted_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base (ai+count got)
       (if r=?0 then 1 else 0) old m1 mf phase after)
     (W.gav_at_msA (AddrAS.f_gz_avail+608) p ai base cap E (count got) ra0 gp tp t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f fc mb top)).
  { intros mb flag ra0 b0 b1 b2 (eofb & retryb & mue & wme & ok) ->.
    assert (cb:forall a cs, (a+Z.of_nat (cells_size cs)<=p+76 \/ p+92<=a) -> rw_cells psegsAS mr a cs -> rw_cells psegsAS mb a cs).
    { intros a cs split oldc. eapply rw_cells_transport;[exact oldc|exact mue|exact wme|destruct (r<?0);unfold K.flag_window;cbn [disjoint_from];intuition lia]. }
    assert (blkb:gz_blkA mb p).
    { eapply (gz_blkA_munch (K.flag_window p (r<?0)) mr mb);[lia| |exact blk|exact mue].
      intros x h;destruct (r<?0);unfold K.flag_window;cbn [outside];destruct blk as (_ & _ & appp);unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
    assert (entry:W.gav_done_preA p ai nin base (count got) mb R top lo (W.gav_spill2A j p++sv)).
    { unfold W.gav_done_preA. split;[lia|]. split;[lia|]. split;[unfold n in *;lia|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact aicell]|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact next]|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact incell]|]. split;[exact blkb|].
      split;[|split;[left;unfold top;lia|exact cover]]. unfold W.gav_midA.
      split;[apply cb;[right;unfold top;lia|exact frame]|].
      split;[eapply WriterCommitA.stack_up;[exact stack|exact wme|destruct geo as (_ & _ & _ & _ & img);exact img]|].
      exact (conj ok (conj geo fp)). }
    eapply evtF_mono;[eapply W.gz_avail_done_walkA;exact entry|].
    intros final (c1 & c2 & mf & -> & countf & nextf & muf & good & stkf & wmf).
    cbv zeta. split.
    - unfold K.returned. do 14 eexists. unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity.
    - exact (K.complete_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B table p g bi obj self old after
        m1 mr mb mf phase (ai+count got) (if r=?0 then 1 else 0) ltac:(lia) parent pin kp region fits len
        data clean blk reads mono eofb retryb mue wme countf nextf muf wmf good). }
  destruct outcome as [pos|(-> & -> & gotnz)].
  { rewrite (proj2 (Z.ltb_ge r 0) pos) in done_ |- *. destruct (Z.eq_dec r 0) as [eof|positive].
  - subst r. cbn [Z.leb Z.add]. eapply evtF_cut;[eapply W.gz_avail_read_eof_walkA;exact (conj eofcell (conj blk (conj valid (conj fp cover))))|].
    intros mb (m' & -> & e & u & ok & wm). eapply done_;[exact (K.eof_step p mr m' 1 retry e u wm ok)|reflexivity].
  - rewrite (proj2 (Z.leb_gt r 0) ltac:(lia)). eapply done_;[exact (K.eof_step p mr mr 0 retry eofcell (munch_refl _ _) (wmono_refl _ _) valid)|
      rewrite (proj2 (Z.eqb_neq r 0) positive);reflexivity]. }
  cbn [Z.leb Z.ltb Z.eqb Z.add] in done_ |- *.
  destruct (S.facts resv D T L R mr st (F.state d sy 11) lb lib fk ra sp tp fc lo B parent) as
    (_ & (epos & ebelow & ealign & eapp & eshadow & efp & esfp) & _ & _ & errno & _).
  assert (errready:W.gav_err_preA p E 11 0 mr R top lo (W.gav_spill2A j p++sv)).
  { unfold W.gav_err_preA. split;[lia|]. split;[exact errno|]. split;[exact eshadow|]. split;[exact ealign|]. split;[exact eapp|].
    split;[exact retry|]. split;[exact blk|]. split;[exact (conj frame (conj stack (conj valid (conj geo fp))))|].
    split;[left;unfold top;lia|]. split;[left;lia|exact (conj cover (conj efp esfp))]. }
  eapply evtF_cut;[eapply W.gz_avail_read_fail_walkA;[exact fp|lia]|]. intros last ->.
  eapply evtF_cut;[eapply W.gz_avail_err_again_walkA;[exact errready|destruct got;[contradiction|cbn [length] in *;unfold n,cap in *;lia]]|].
  intros terminal (b1 & mb & -> & _ & marked & touch & good & _ & wm).
  eapply done_;[exact (K.retry_step p mr mb eofcell marked touch wm good)|reflexivity].
Qed.
Theorem call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er :
  let top:=bv_unsigned sp in let q:=top-176 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let n:=cap-ai in let after:=GzipAvailBytes.replace_bytes old (Z.to_nat ai) got in
  let sv:=W.gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let phase:=F.writes (q-depth) q tp (base+ai) n in
  176+depth<=D -> 0<=r -> P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> 0<=ai<=cap ->
  amem_rng base cap -> gz_fpA R p -> F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B -> weak m1 tp ->
  rw_cells psegsAS m1 (top + -176) (W.gav_spill2A j p++sv) -> P.fields m1 p (gz_set_again 0 g) nin base ->
  Loop.exit resv T L R st d lb lib fk lo B p (gz_fd g) ai E top obj old gp tp f fc m1 r got sy er ms ->
  evtF psegsAS R (fun final=>let mf:=ms_mem final in
     K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf final /\
     K.written mf p base (ai+count got) (if r=?0 then 1 else 0) /\ rw_cells psegsAS mf (p+76) [C4 (wz 0)] /\
     F.pre resv D T L R mf st (F.state d sy er) lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m1 tp->strong mf tp) /\
     rw_cells psegsAS mf base [CB (length old) after] /\ shz psegsAS mf base cap /\ gz_blkA mf p /\
     munch (K.stores p++phase) m1 mf /\ wmono psegsAS m1 mf) ms.
Proof.
  intros top q base ai cap n after sv phase deep pos region fits width bounds app cover origin p0 saved fields exit.
  pose proof (cases ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er
    deep (or_introl pos) region fits width bounds app cover origin p0 saved fields exit) as finished.
  rewrite (proj2 (Z.ltb_ge r 0) pos) in finished;exact finished.
Qed.
End Success.
