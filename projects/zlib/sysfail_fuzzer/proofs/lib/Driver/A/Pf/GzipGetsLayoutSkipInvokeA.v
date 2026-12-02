(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA GzipSkipLayoutLoopA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSkipNx GzRdSFuel GzStateBlkA GzBoundS LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostSeqA GzReadSA GzReadSAW2 GzWriteSA
  GzRepsCA GzStackDepthsSA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipGetcReadTraceA GzipFetchCallerFrameA GzipGetsNativeFetchA
  GzipGetsSeekEntryA GzipGetsSkipSiteA GzipReadCallFrameA GzipSkipGlobalsA GzipSkipCallStateA
  GzipRuntimePinA GzipSkipCallerA GzSkipWalkA SA_A43_walk.
Import ListNotations. Local Open Scope Z_scope.
Module S := GzipGetsSkipSiteA.
Module W := GzSkipWalkA.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation pin := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation db := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation io := AddrAS.d_sc_io.

Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation model g d := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
  (gzgets_siteP_prefix.skl fuel (GzRdSFuel.GZ_RD_SFUEL g) g) d).

Definition pc_result p top gp code (h:gzst) (last:machine_state) : Prop :=
  if code=?0 then gz_skip h=0 /\ exists rs link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    (rs=S.loop p ret ret \/ rs=S.tail p ret ret) /\
    last=W.sk_msA 176 rs (AddrAS.f_gzgets+796) link gp thread t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr (ms_fcsr last) (ms_mem last) top
  else code= -1 /\ gz_have h=0 /\ S.failed p ret ret gp thread (ms_mem last) top last.

Definition returned D F FB R d st m c p g n (v:(Z*gzst)*_) sx Rx last :=
  let '((code,h),dx):=v in let top:=ac_s1 F in let sp:=wz top in let L:=ac_L F in let lo:=ac_lo F in let B:=ac_ab F in
  let fk:=ac_fk (arm_ctxA F FB) in let mf:=ms_mem last in let fc:=ms_fcsr last in
  exists la lib er start old libx junk s9 s10,
    A_minvA.MemInvAo LibRepFullA.librepFullA LibRepA.hpA AI (arm_ctxA F FB) R d st m c la lib er /\
    munch [(top-176,top)] m start /\ wmono image m start /\
    handle m d lib p g /\ handle mf dx libx p h /\
    post D sp thread L R (ac_lb F++la) lib fk (fp d lib p g) lo start sx dx mf libx fc B Rx /\
    GzCallA.gz_lkeepA d dx lib libx /\ GzReadSAW2.blk_mkeepA g h (table d lib) (table dx libx) /\
    d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+6 /\
    GzUngetcInvP.INV h /\ GzBoundS.gz_lowU h /\ gz_pos h+gz_skip h<=gz_pos g+gz_skip g /\ GzReadSAW2.rd_f2sA h dx /\
    GzipFetchCallerFrameA.saved GzipFetchCallerFrameA.gzgets p mf Rx top lo (GzipGetsSeekEntryA.outer F FB p n junk s9 s10) /\
    rw_cells image m io [CB 32769 old] /\ rw_cells image mf io [CB 32769 old] /\
    (forall t,d_alloc_n dx+t<2^31 -> pre D t L Rx mf sx dx (ac_lb F++la) libx fk ret sp thread fc lo B /\ pin mf thread) /\
    pc_result p top (wz (ac_gp F)) code h last /\
    exists f0,pre D 0 L R start st d (ac_lb F++la) lib fk ret sp thread f0 lo B /\ handle start d lib p g.
Local Notation effect depth := (@W.skip_postA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA GzipSkipGlobalsA.globals
  GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA depth db AciLocaleSA.LOCP_SA).

Lemma finish D child F FB R d st m c p g n la lib er start old libx junk s9 s10 code h dx sx Rx last fc :
  let L:=ac_L F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in let top:=ac_s1 F in
  let lo:=ac_lo F in let B:=ac_ab F in let sp:=wz top in let slots:=GzipGetsSeekEntryA.outer F FB p n junk s9 s10 in
  0<child<=D-176 -> child mod 8=0 -> db<=child -> 0<=n<=32768 -> bv_unsigned sp=top ->
  A_minvA.MemInvAo LibRepFullA.librepFullA LibRepA.hpA AI (arm_ctxA F FB) R d st m c la lib er ->
  munch [(top-176,top)] m start -> wmono image m start -> handle m d lib p g -> handle start d lib p g ->
  pre D 0 L R start st d lb lib fk ret sp thread fc lo B -> pin start thread ->
  GzipFetchCallerFrameA.saved GzipFetchCallerFrameA.gzgets p start R top lo slots -> rw_cells image m io [CB 32769 old] -> rw_cells image start io [CB 32769 old] ->
  effect child 176 top thread L R lb lib fk lo B p slots start d g sx dx (ms_mem last) libx (ms_fcsr last) Rx h ->
  pc_result p top (wz (ac_gp F)) code h last -> returned D F FB R d st m c p g n ((code,h),dx) sx Rx last.
Proof.
  intros L lb fk top lo B sp slots fits align depth width topw opened edits wm orig hand parent pinned (_ & (cells & _) & apart & _) datum array
    ((inner & kept & maps & footprint & schedule & config & alloc) & rep & (ids & listed & unique) &
      inv & lower & upper & files & middle & block & hfp & locale & limit) pc.
  assert (hnd:handle (ms_mem last) dx libx p h).
  { destruct inv as (rh & (wb & wq & ui) & msg & copy & _).
    apply (GzipGetcReadTraceA.returned_handle dx libx (ms_mem last) p [] h);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (listed b hit) as (k & mapped & _).
    exists k;split;[exact mapped|now apply LibBlkMapA.bmapA_In in mapped]. }
  assert (weak:post child (wz (top-176)) thread L R lb lib fk (fun a=>fp d lib p g a \/ False) lo start sx dx
      (ms_mem last) libx (ms_fcsr last) B Rx).
  { rewrite Z.max_l in inner by exact depth.
    destruct inner as [(a & b & v & k & e & f & j & i & m0 & l & cap & rt & [glob newpin] & rest) meta].
    split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e (conj f (conj j (conj i
      (conj m0 (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  pose proof (GzipGetsNativeFetchA.frame resv D 0 child L R Rx start st d lb lib fk ret sp thread fc lo B p g sx dx
      (ms_mem last) libx (ms_fcsr last) n slots) as restore. cbv zeta in restore. rewrite topw in restore.
  destruct (restore fits align eq_refl width parent pinned cells hand weak schedule config alloc) as (saved & outer & agrees & next).
  assert (still:rw_cells image (ms_mem last) io [CB 32769 old]).
  { assert (prefix:GzReadSA.buf_bytesA io [] start) by exact (stage_siteSA_io_proof.rw_cells_CB_prefixA start io 0 32769 old array).
    assert (small:Z.of_nat (length (@nil Z))<=32768) by (change (0<=32768);lia).
    pose proof (GzipGetsNativeFetchA.read_buffer_local start (ms_mem last) ([],old) (agrees last outer)
      (conj small (conj prefix array))) as framed. exact (proj2 (proj2 framed)). }
  exists la,lib,er,start,old,libx,junk,s9,s10.
  exact (conj opened (conj edits (conj wm (conj orig (conj hnd (conj outer (conj kept (conj maps (conj schedule
    (conj config (conj (conj alloc limit) (conj inv (conj lower (conj upper (conj files (conj (conj block (conj middle (conj apart hfp))) (conj datum (conj still (conj next (conj pc (ex_intro _ fc (conj parent hand)))))))))))))))))))))).
Qed.

Theorem run D child F FB R d st m c p g n fc ms :
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-176 -> child mod 8=0 -> db<=child ->
  gz_mode g=GZ_READ -> 0<gz_skip g -> 1<=n<=32768 -> GzipGetcInvokeA.conditions g ->
  GzReadSAW2.rd_f2sA g d -> GzBoundS.gz_bndU g -> d_alloc_n d+15<2^31 ->
  GzipGetsSeekEntryA.reached false resv D F FB R d st m c p g n fc ms ->
  ImplA.implMDA R (model g d) st (returned D F FB R d st m c p g n) ms.
Proof.
  intros refill layout fits align depth mode pending width conditions files bound budget
    (la & lib & er & junk & s9 & s10 & start & t0 & t1 & t2 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr &
      -> & opened & orig & pre0 & pinned & hand & saved & size & topw & edits & wm & old & datum & array).
  destruct (GzipSkipCallerA.inputs start d lib p g (ac_lb F++la) hand mode conditions files) as (turns & inv & owned).
  set (top:=ac_s1 F) in *. set (slots:=GzipGetsSeekEntryA.outer F FB p n junk s9 s10) in *.
  pose proof saved as (_ & (cells & stack & valid & _) & _).
  assert (spill:S.frame p slots).
  { exists junk,n,(wz SHB),s10,s9,(wz n),(wz (FB+208)),(wz p),(wz 2),(wz (V_A F)),(wz (shadow_of FB)),
      (wz FB),(wz top),(wz (ac_sp F)),ret. split;[|reflexivity]. exact (proj1 (proj1 (proj1 cells))). }
  pose proof (GzipSkipCallerA.prepare resv 176 ret D child (ac_L F) R start st d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ret (wz top) thread fc
    (ac_lo F) (ac_ab F) ltac:(lia) eq_refl eq_refl fits depth pre0 pinned budget valid) as inner. rewrite topw in inner. specialize (inner stack).
  eapply (GzipSkipLayoutLoopA.run resv child S.site (proj1 fits) align refill (GzRdSFuel.GZ_RD_SFUEL g) fuel p top (ac_lo F) (ac_ab F) g d st
    (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) start layout ret ret ret (wz (ac_gp F)) thread t0 t1 t2
    (wz 3) (wz 3) (wz SHB) (wz io) (wz (-5)) a5 a6 a7 t3 t4 t5 t6 ret fr fc slots
    (returned D F FB R d st m c p g n) S.pieces eq_refl eq_refl (Nat.le_refl _) turns pending spill ltac:(change (Z.of_nat (cells_size slots)<=176);lia) inner (proj1 (proj1 hand)) owned
    (conj inv (conj bound files)) saved (proj1 pinned) S.eof_literal).
  - intros rs sx dx mf libx fcx Rx h link u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx live after cleared.
    apply evtF_done. lazymatch goal with |- returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?last => eapply (finish D child F FB R d st m c p g n la lib er start old libx junk s9 s10 0 h dx sx Rx last fc
      fits align depth ltac:(lia) topw opened edits wm orig hand pre0 pinned saved datum array after) end.
    split;[exact cleared|]. exists rs,link,u0,u1,u2,y0,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx;exact (conj live eq_refl).
  - intros sx dx mf libx fcx Rx h last after empty [ended formed].
    destruct ended as (link & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & frx & fcy & ->).
    cbn [W.sk_msA ms_fcsr MS] in formed;subst fcy. apply evtF_done.
     
    lazymatch goal with |- returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?last => eapply (finish D child F FB R d st m c p g n la lib er start old libx junk s9 s10 (-1) h dx sx Rx last fc
      fits align depth ltac:(lia) topw opened edits wm orig hand pre0 pinned saved datum array after) end.
    all: try (split;[reflexivity|];split;[exact empty|];do 17 eexists;reflexivity).
Qed.
End Call.
