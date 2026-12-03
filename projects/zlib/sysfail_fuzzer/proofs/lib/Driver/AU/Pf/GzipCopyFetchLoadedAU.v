(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzBoundS GzipAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCopyFetchPublicAU GzipCopyFetchIssueAU GzipCopyLoadFileAU
  GzipCopyHandleAU GzipCopyFetchEffectAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Load:=GzipCopyLoadFileAU. Module H:=GzipCopyHandleAU.
Module Start:=GzipCopyFetchPublicAU. Module Issue:=GzipCopyFetchIssueAU. Module Stop:=GzipCopyLoadStopAU.
Module RG:=GzipReadFrameAU. Module W:=GzLoadWalkPfAU. Module Z:=GzipCopyFetchDispatchAU.
Local Notation wz:=(Z_to_bv 64). Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation sys d:=(DslZlibS.zt_sys (DState.d_t d)).
Section File.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D L R m st d lb lib fk ra sp gp tp fc lo B p g
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr r got sy er :
  let top:=bv_unsigned sp in let q:=top-192 in let cap:=2*gz_size g in let dx:=F.state d sy er in
  let ag:=if Stop.retry r er then 1 else 0 in let ef:=if r=?0 then 1 else gz_eof g in
  4624<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> pin m tp ->
  bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> GzReadSAUW2.rd_f2sA g d ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (sys d) 0=(r,got,sy,er) ->
  evtF psegsAUS R (fun last=>exists mx pad bo oo obj k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11,
    (if Stop.reported r er got then Stop.diagnostic p (ab3_addr obj) cap (wz q) gp tp fr fc mx er last else
        GzipCopyLoadRunAU.registers Z.link (wz q) gp tp (wz p) k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 fr fc mx lo last) /\
    gz_out g=Some (bo,oo) /\ handle mx dx lib p (GzipCopyFiledAU.filed g bo oo got ag ef) /\ pin mx tp /\
    F.pre resv (D-192) ticks L R mx st dx lb lib fk Z.link (wz q) tp fc lo B /\
    F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a)
      lo m st dx mx lib fc B R /\
    rw_cells psegsAUS mx q (CB 88 pad::RG.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R 192 top /\
    (Stop.reported r er got=true -> rw_cells psegsAUS mx (q-128)
       (W.gld_spillAU p p++W.gld_savedAU k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 (wz p) Z.link)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS)).
Proof.
  intros top q cap dx ag ef depth pre hand pinned addr mode empty copy positive bound (_ & wf & _) guard model.
  pose proof pre as [(heap & _ & _ & _ & _ & sys0 & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space). change (lo<=top-D) in space.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  eapply evtF_cut;[eapply (Start.enter resv (fun _=>False) ltac:(tauto) (fun _ (_:unit)=>True)
     ltac:(unfold LazyCallRegion.local_to;intros;exact I) tt D L R m st d lb lib fk ra sp gp tp fc lo B p g t0 t1 t2 s0 s1
     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr);first [eassumption|exact I|unfold Start.frame_size;lia]|].
  intros first (mf & pad & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 &
      -> & saved & push & wm0 & pre1 & pin1 & hand1 & _ & regs & locals & geo & foot).
  assert (q64:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top;pose proof geo as (_ & _ & ceiling & _);lia).
  eapply evtF_cut;[eapply (Issue.run resv D ticks L R mf st d lb lib fk ra sp gp tp fc lo B p g ra);eassumption|].
  intros pending (m2 & self & obj & bo & oo & old & -> & child & pin2 & area & block & have & fd & again & eof & ptr & data & shade & width &
     opened & known & allocation & window & store & wm1).
  fold cap in width,allocation,window,shade. set (out:=ab3_addr obj) in *.
  pose proof (Load.run resv (D-192) ticks L R m2 st d lb lib fk lo B p (gz_fd g) (gz_again g) (gz_eof g) 0 obj old
    Z.link (wz q) gp tp t0 t1 t2 (wz p) k1 v4 v5 v6 v7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6 fr fc r got sy er) as loading.
  cbv zeta in loading;rewrite width,q64 in loading;fold out dx ag ef in loading.
  eapply evtF_mono;[eapply loading;eassumption|].
  intros last (mx & spare & route & after & held & finalblk & countx & nextx & againx & eofx & prefix & suffix & shadowx & used &
    neg & signed & inner & change & wm2).
  pose proof area as [member start extent below app_ok limit cursor firstaddr lastaddr apart fd_range cover frame_fp frame_geo enough owner].
  fold out in start,extent,below,app_ok;rewrite width in extent,limit,app_ok. fold out in change.
  assert (both:munch ((p+8,p+16)::Load.writes q tp p out cap) mf mx).
  { eapply munch_trans;[eapply munch_weaken;[|exact store]|eapply munch_weaken;[|exact change]];intros x off;
    first [exact (conj (proj1 off) I)|exact (proj2 off)]. }
  assert (all:munch (H.writes top tp p out cap) m mx).
  { eapply munch_trans;[eapply munch_weaken;[|exact push]|eapply munch_weaken;[|exact both]];intros x off;
    unfold H.writes,H.fields,Load.writes,GzipCopyLoadRunAU.writes,F.writes,q,top,Start.frame_size in off |- *;
    unfold TrampSysStmt.errno_ivl in off |- *;cbn [outside List.app] in off |- *;
    destruct off as (stackoff & global & errno & output & haveoff & nextoff & againoff & eofoff & _);
    repeat split;first [assumption|unfold Start.frame_size,top in *;lia]. }
  pose proof (wmono_trans _ _ _ _ wm1 wm2) as late.
  pose proof (wmono_trans _ _ _ _ wm0 late) as total.
  assert (frame:rw_cells psegsAUS mx q (CB 88 pad::RG.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply rw_cells_transport;[exact saved|exact both|exact late|].
    assert (fixed:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi)
      by (split;apply Z.leb_le;reflexivity).
    unfold Load.writes,GzipCopyLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl;rewrite thread.
    cbn [disjoint_from cells_size csize RG.grd_savedA];unfold q;repeat split;first [right;lia|left;lia|exact I]. }
  assert (flags:H.end_flags g ag ef).
  { unfold H.end_flags,ag,ef,Stop.retry;destruct (Z.eqb_spec r 0) as [->|ne];[right;split;reflexivity|].
    left;split;[destruct ((r<?0)&&(er=?11));auto|reflexivity]. }
  assert (room:H.available_room g (Z.of_nat (length got))).
  { unfold H.available_room,GZ_OFF_MAX. change (GzBoundS.gz_sum g<=2^62+2^21) in bound;lia. }
  destruct (GzipAvailModel.read_bounds (S (Z.to_nat cap)) (gz_fd g) cap [] (sys d) 0 r got sy er ltac:(change (0<=0<=cap);unfold cap;lia) wf model (Forall_nil _)) as [_ bytes].
  assert (represented:handle mx dx lib p (GzipCopyFiledAU.filed g bo oo got ag ef)).
  { change (handle mx d lib p (GzipCopyFiledAU.filed g bo oo got ag ef)).
    eapply (H.represented_end_flags L R st d lb lib fk m mx top p g bo oo obj got ag ef spare);
      first [eassumption|lia|exact (conj shadowx app_ok)|rewrite <-thread;exact all]. }
  assert (post:F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a)
       lo m st dx mx lib fc B R).
  { eapply (GzipCopyFetchEffectAU.finish resv D ticks (D-192) ticks L R m mx st d lb lib fk ra sp tp fc lo B p g cap self obj
      Z.link (wz q) sy er);eassumption. }
  exists mx,pad,bo,oo,obj,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11.
  exact (conj route (conj opened (conj represented (conj held (conj after (conj post (conj frame (conj geo (conj foot inner))))))))).
Qed.
End File.
