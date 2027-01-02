(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzErrorS GzReadM GzReadRun GzReadFacts DslZlibS ZHooksS StrError GzipAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP SysCellsP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzCallAU GzCallInstSAU ArmStmtSAU GzReadSAUW2 GzReadSAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailRepresentationAU GzipAvailRefillAU GzipAvailSpatialAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module F:=GzipAvailFrameAU.
Module K:=GzipAvailKitAU. Module V:=GzipAvailModel. Module E:=GzipAvailRepresentationAU.
Module J:=GzipAvailRefillAU. Module I:=GzipAvailInputAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation depth:=TrampSysStmt2SAU.READ_DEPTH_A.
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).
Lemma read_post p h m table :
  GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m table p h -> GzReadM.gz_rhinv h ->
  GzReadRun.gz_wq h -> GzReadRun.gz_ui h -> gz_how h<>COPY ->
  S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (0,h) m table.
Proof.
  intros handle read wq ui nc. unfold S.rd_hpostW2A,GzReadSAU.rd_hpostA;cbn [snd].
  split;[exact (conj handle read)|]. split;[exact wq|]. split;[exact ui|]. contradiction.
Qed.

Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rd:=(S.rdo_contractBKDHA (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition nonnegative (g:gzst) (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) :=
  let n:=gz_size g-gz_avail_in g in
  let '(r,_,_,_):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0 in 0<=r.
Definition accepted (g:gzst) (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) :=
  let n:=gz_size g-gz_avail_in g in
  let '(r,got,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0 in GzipAvailModel.accepted r er got.
Theorem cases D p g a1 a2 : 208+depth<=D -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  rd D GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (accepted g) (fun m _ tp=>weak m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       S.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a))).
Proof.
  intros deep errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B (addr & _ & _) entry represented owned (read & size & wq & ui & nc) positive pin _ _.
  set (sys:=DslZlibS.zt_sys (DState.d_t d)) in *. set (n:=gz_size g-gz_avail_in g) in *.
  unfold accepted in positive;fold n sys in positive.
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] er] eqn:eval.
  destruct (GzReadM.gz_rhinv_bufs g read ltac:(lia)) as [[bi [ii input]] _].
  set (h:=V.result_flag (r<?0) g bi ii r got).
  set (gs:=ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy er []).
  assert (run:GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)=
     Prog.MRet ((0,h),gs)) by (eapply V.run_accepted;[exact errors|exact eof|exact input|exact eval|exact positive]).
  pose proof (proj2 (GzReadFacts.gz_avail_m_rhinv _ _ _ _ _ _ _ read size run)) as read'.
  eapply (K.pf_implM_runAU resv) with (r:=(0,h))(gs:=gs);[exact run|reflexivity|].
  match goal with |- evtF _ _ _ ?start => set (initial:=start) end.
  eapply evtF_mono.
  { eapply (J.cases resv D GzReadP.GZAVAIL_TICKS_S L R m st d lb lib fk p g lo B ra sp gp tp t0 t1 t2 s0 s1 a0 b c
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc r got sy er).
    all:first [exact deep|exact addr|exact size|exact errors|exact eof|exact entry|exact pin|exact represented|exact owned|exact read|exact eval|exact positive]. }
  intros ms reached.
  assert (caller_cursor:GzipAvailSpatialAU.cursor_bytes p (ms_mem ms) m).
  { eapply (GzipAvailSpatialAU.preserve_flag (r<?0) D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       f fc r got sy er initial (GzipAvailSpatialAU.cursor p) (GzipAvailSpatialAU.cursor_bytes p) m).
    - reflexivity.
    - exact (GzipAvailSpatialAU.cursor_local p).
    - intros id vals obj self nin off bs inp blocks. eapply GzipAvailSpatialAU.cursor_apart;
      [exact entry|exact blocks|exact (I.input_capacity _ _ _ _ _ _ _ _ _ _ inp)].
    - intros a _;reflexivity.
    - exact reached. }
  destruct reached as (returned & post & pinned & strong & id & vals & obj & self & nin & off & bs & inp & blocks & written & retry & whole & shadow & blk & writes & mono).
  pose proof inp as [ident hit extent fit pending cur _ _ _ _ _ _ _ _ _]. rewrite input in ident;injection ident as <- <-.
  pose proof entry as [(_ & _ & _ & _ & _ & sys_pre & _) _]. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (cells & _).
  destruct (V.read_bounds (S (Z.to_nat n)) (gz_fd g) n [] sys 0 r got sy er ltac:(change (0<=0<=n);unfold n;lia)
     (SysCellsP.sys_cells_wf _ _ _ _ cells) eval (Forall_nil _)) as [end_ bytes].
  destruct (E.rebuild_flag resv (r<?0) D GzReadP.GZAVAIL_TICKS_S L R m (ms_mem ms) st d lb lib fk ra sp tp fc lo B p g bi ii obj self nin off bs r got
     entry represented owned (proj1 read) size ltac:(unfold n in end_;lia) bytes inp blocks written retry whole shadow blk writes mono)
     as (final & heap & _ & output).
  destruct returned as (u0 & u1 & u2 & b1 & c1 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & back).
  exists u0,u1,u2,b1,c1,x3,x4,x5,x6,x7,u3,u4,u5,u6,f,fc,(ms_mem ms),lib.
  split;[exact back|]. split;[exact post|]. split;[intros x pair k _ _ lookup;exact (bmapA_In _ _ _ _ lookup)|].
  split;[exact heap|]. split;[exact Logic.I|]. split.
  - exact (read_post p h (ms_mem ms) (tbl d lib) final read' wq ui nc).
  - split;[intros z _ _;reflexivity|exact (conj caller_cursor output)].
Qed.
Theorem call D p g a1 a2 : 208+depth<=D -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  rd D GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (nonnegative g) (fun m _ tp=>weak m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       S.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a))).
Proof.
  intros depth errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 f fc lo B args entry represented owned handle nonneg pin bounds client.
  eapply (cases D p g a1 a2 depth errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5
     s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B args entry represented owned handle);[|exact pin|exact bounds|exact client].
  unfold nonnegative in nonneg;unfold accepted. destruct (GzLoadKitP.load_run _ _ _ _ _ _) as [[[r got] sy] er];exact (or_introl nonneg).
Qed.
End Public.
