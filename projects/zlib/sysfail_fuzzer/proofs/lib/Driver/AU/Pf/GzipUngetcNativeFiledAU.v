(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Walk FP Step Frame Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzUngetcRunS GzStateBlkA LibBlkMapA ZHooksS SysState SysAbsentOk GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadP GzRdOpsP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Sp.ASpPresSAU ZtRepA GzCallInstSAU GzCallAU GzRepsCAU GzReadSAUW2 GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA DriverRuntimeKitA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk DriverAstrRepAU BufferContractAU
  GzipGetcCallerAU GzipGetcIdleAU.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcRoomFiledAU GzipUngetcReplayAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA.
Module Site := DriverAstrUngetcSiteAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Definition depth := ARM_STACK_A-SAU_DS_FRAME.
Section Driver.
Context {rc:runConstT}.
Local Notation post := GzipGetcIdleAU.native_post.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

Lemma access D sp tp L R lb lib fk X lo m sx dx mm libx fcx B Rx p h :
  0<p -> post D sp tp L R lb lib fk X lo m sx dx mm libx fcx B Rx -> handle mm dx libx p h ->
  gz_blkA mm p /\ gz_fpA Rx p /\ rw_cells image mm (p+112) [C8 (wz(gz_skip h))].
Proof.
  intros ptr [(growth & valid & stack & aux & heap & tables & frame & sys & errno & schedule & keep & runtime & _) meta]
    ((rep & _) & owned).
  assert (members:forall k,In k libx -> In (to_ablock k) (GzCallAU.gz_blocksA lb libx fk)).
  { intros k hit;apply in_or_app;left;apply in_map,in_or_app;now right. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gz_slot_leafA
    gd gi AI _ _ _ _ mm _ h libx p heap members ltac:(first [exact runtime|exact (proj1 runtime)]) rep owned ptr)
    as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & skip) & _ & _ & block & area).
  exact (conj block (conj area skip)).
Qed.

Local Lemma field m p cs n x : rw_cells image m p cs -> cell_at cs n=Some x -> rw_cells image m (p+Z.of_nat n) [x].
Proof.
  intros whole at_x. destruct (cell_at_split _ _ _ x at_x) as (prefix & suffix & -> & len & _).
  rewrite <-len;apply GzUngetcFrameA.gzua_cells_take with (cs2:=suffix);exact (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ whole).
Qed.

Lemma status_fields m d lib p h : gz_mode h=GZ_READ -> handle m d lib p h ->
  rw_cells image m (p+120) [C4(wz(gz_err h))] /\ rw_cells image m (p+76) [C4(wz(gz_again h))] /\
  rw_cells image m (p+40) [C4(wz(gz_size h))] /\ -2^31<=gz_err h<2^31 /\ 0<=gz_again h<=1 /\ 0<=gz_size h<2^31.
Proof.
  intros mode ((rep & read & _) & _).
  destruct (read mode) as ((rm & how & _ & nonnegative & extent & available & _ & skip & again & _ & _ & _ & _ & _ & bound & _) & _).
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & err & _).
  split;[exact (field m p _ 120%nat _ cells eq_refl)|]. split;[exact (field m p _ 76%nat _ cells eq_refl)|].
  split;[exact (field m p _ 40%nat _ cells eq_refl)|]. unfold gz_s32 in err;repeat split;lia.
Qed.

Definition returned_at D F FB R (d:DS) s m c p g ch s9 s10  (result:(Z*gzst)*DS) sx Rx last :=
 let '((v,h),dx):=result in
 exists la lib libx mm fc fr ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6,
  last=MS (arm_regsSAU F FB (wz(FB+224)) ra (wz(ac_gp F)) thread t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr ret fc None mm (seg_rom image) /\
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) /\
  handle m d lib p g /\ -2^31<=v<2^31 /\ gz_mode h=gz_mode g /\ handle mm dx libx p h /\
  GzCallAU.gz_lkeepA d dx lib libx /\
  post D (wz (ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
    (GzStateBlkA.gzfpA (table d lib) p g) (ac_lo F) m sx dx mm libx fc (ac_ab F) Rx.

Definition returned := returned_at depth.
Definition from_base_at D F FB R (d:DS) s m c sv p g ch s9 s10  value sx Rx last :=
  exists base, MemInvAc lr hp AI (arm_ctxA F FB) R d s base c /\
    (exists lo mid,dframeA F FB lo mid sv base) /\ dfkA FB base /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m base /\ returned_at D F FB R d s base c p g ch s9 s10  value sx Rx last.

Definition from_base := from_base_at depth.
Lemma after_base F FB R d m base sv idx number p ch s9 s10  value sx Rx last :
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m base ->
  Site.after F FB R d base sv idx number p ch s9 s10  value sx Rx last ->
  Site.after F FB R d m sv idx number p ch s9 s10  value sx Rx last.
Proof.
  destruct value as [[v h] dx];intros carry (n & c & mm & fc & fr & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    s8 & t3 & t4 & t5 & t6 & state & frm & width & grow & fp & mem & frame & fake & kept & facts).
  exists n,c,mm,fc,fr,ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  assert (composed:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mm) by (eapply BufferContractAU.presFA_trans37;eassumption).
  exact (conj state (conj frm (conj width (conj grow (conj fp (conj mem (conj frame (conj fake
    (conj composed facts))))))))).
Qed.

Theorem run_from_at D (fits:0<D<=depth) resv F FB R (d:DS) s m c sv idx e g p ch s9 s10  ms :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> gz_mode g=GZ_READ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s (from_base_at D F FB R d s m c sv p g ch s9 s10 ) ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ) ms.
Proof.
  intros ok stack block len fp memory driver fake inv cursor budget range src steps bound mode native.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory)) as plain.
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p plain inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as law.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (system:GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof src as (_ & _ & _ & _ & payload0 & at_slot & _);rewrite <-at_slot in payload0.
  assert (bounded:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact bound]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);unfold GzBoundS.GZ_STEPS_MAX;lia. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipUngetcReplayAU.lift resv R m d lib p ch g idx s ms _ hand mode bounded inv errno wf payload0 perm);
      [unfold ARM_TICKS_MAX in budget;lia|exact native].
  - intros [[v h] dx] sx Rx last (done & refiled & exit & stdout & count & low & grows & err & gh & trace).
    destruct done as (base & at_base & df_base & fake_base & carry & lx & lb & out & mm & fc & fr & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
      s8 & t3 & t4 & t5 & t6 & -> & origin & handle0 & width & same_mode & handx & listed & changed).
    pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) at_base)) as retained. pose proof origin as (_ & _ & _ & _ & _ & _ & rep & _). pose proof (GzHeapCloseAU.change_rep _ DriverAstrRepAU.rep _ _ _ _ _ _ _ _ _ origin (conj rep retained)) as initial.
    eapply after_base;[exact carry|].
    eapply (DriverAstrUngetcRoomFiledAU.returned_with (GzStateBlkA.gzfpA (table d lb) p g) F FB R d s base c lx lb sv idx e g p ch D dx sx Rx mm out);
      try solve [eassumption|exact (proj1 handx)|intros a hit;exact hit|unfold depth,ARM_STACK_A,SAU_DS_FRAME;lia|lia].
Qed.
Definition run_from := run_from_at depth ltac:(unfold depth,ARM_STACK_A,SAU_DS_FRAME;lia).
Theorem run_at D (fits:0<D<=depth) resv F FB R (d:DS) s m c sv idx e g p ch s9 s10  ms :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> gz_mode g=GZ_READ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s (returned_at D F FB R d s m c p g ch s9 s10 ) ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 ) ms.
Proof.
  intros ok stack block len fp memory driver fake inv cursor budget range src steps bound mode native.
  eapply (run_from_at D fits);try eassumption. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact native|].
  intros value sx Rx last done;exists m. split;[exact memory|]. split;[exact driver|]. split;[exact fake|]. split;[apply ASpPresSAU.presFA_refl|exact done].
Qed.
Definition run := run_at depth ltac:(unfold depth,ARM_STACK_A,SAU_DS_FRAME;lia).
End Driver.
