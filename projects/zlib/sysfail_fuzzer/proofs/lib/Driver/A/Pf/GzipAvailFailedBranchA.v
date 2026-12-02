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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailFailedFlagsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel GzipAvailFailedModel.
Module Y:=GzipAvailFailedFlagsA.
Module K:=GzipAvailFinishA.
Definition at_error p ai base cap got top gp tp f fc m er ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gav_at_msA AddrAS.f___interceptor_trampoline_strerror p ai base cap E got
      (wz (AddrAS.f_gz_avail+800)) gp tp t0 t1 t2 (wz er) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f fc m top.
Definition saved_frame top p j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (got:Z) m :=
  rw_cells psegsAS m (top+ -176) (W.gav_spill2A j p++W.gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list ABase.ablock).
Local Notation sys:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation errno0:=(DslZlibS.zt_errno (DState.d_t d)).
Theorem call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er :
  let top:=bv_unsigned sp in let q:=top-176 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let n:=cap-ai in let after:=GzipAvailBytes.replace_bytes old (Z.to_nat ai) got in
  let sv:=W.gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let phase:=F.writes (q-depth) q tp (base+ai) n in
  176+depth<=D -> r= -1 -> GzipReadFileErrorModel.report er got -> P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> 0<=ai<=cap ->
  amem_rng base cap -> gz_fpA R p -> F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B -> weak m1 tp ->
  rw_cells psegsAS m1 (top + -176) (W.gav_spill2A j p++sv) -> P.fields m1 p (gz_set_again 0 g) nin base ->
  Loop.exit resv T L R st d lb lib fk lo B p (gz_fd g) ai E top obj old gp tp f fc m1 r got sy er ms ->
  evtF psegsAS R (fun final=>let mf:=ms_mem final in
    at_error p ai base cap (count got) top gp tp f fc mf er final /\
    saved_frame top p j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (count got) mf /\
    0<=er<2^31 /\ Y.observed resv D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base old after er m1 mf phase) ms.
Proof.
  intros top q base ai cap n after sv phase deep -> report region fits width bounds app cover origin p0 saved fields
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
  destruct (S.facts resv D T L R mr st (F.state d sy er) lb lib fk ra sp tp fc lo B parent) as
    (_ & (epos & ebelow & ealign & eapp & eshadow & efp & esfp) & _ & _ & errno & _).
  assert (errready:W.gav_err_preA p E er 0 mr R top lo (W.gav_spill2A j p++sv)).
  { unfold W.gav_err_preA. split;[lia|]. split;[exact errno|]. split;[exact eshadow|]. split;[exact ealign|]. split;[exact eapp|].
    split;[exact retry|]. split;[exact blk|]. split;[exact (conj frame (conj stack (conj valid (conj geo fp))))|].
    split;[left;unfold top;lia|]. split;[left;lia|exact (conj cover (conj efp esfp))]. }
  cbn [Z.leb Z.add]. eapply evtF_cut;[eapply W.gz_avail_read_fail_walkA;[exact fp|lia]|]. intros last ->.
  destruct (Z.eq_dec er 11) as [eq|other].
  - subst er. assert (empty:got=[]) by (destruct report;[contradiction|assumption]). subst got.
    eapply evtF_mono;[eapply W.gz_avail_err_again0_walkA;exact errready|].
    intros terminal (b1 & mb & -> & preserved & marked & changed & inv & _ & wm).
    cbv zeta;split;[do 14 eexists;reflexivity|]. split;[exact preserved|]. split;[exact erange|].
    eapply (Y.kept resv D T L R st (F.state d sy 11) lb lib fk ra sp tp fc lo B p g table bi obj self old after 11 m1 mr mb phase);
      first [assumption|exact marked|lia].
  - eapply evtF_mono;[eapply W.gz_avail_err_other_walkA;[exact errready|exact other]|].
    intros terminal (b1 & ->). cbv zeta;split;[do 14 eexists;reflexivity|]. split;[exact frame|]. split;[exact erange|].
    eapply (Y.kept resv D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p g table bi obj self old after er m1 mr mr phase);
      first [assumption|apply munch_refl|apply wmono_refl|lia|unfold GzipAvailFailedModel.retry;rewrite (proj2 (Z.eqb_neq er 11) other);exact retry].
Qed.
End Report.
