(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts ZHooksS GzStateBlkA LibBlkMapA DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzOpenSAU GzCallAU GzCallInstSAU GzRepsCAU
  ArmStmtSAU GzEntryKitAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsGuardAU GzVprintfKitAU GzVprintfStepAU GzipPrintfHeadStepAU GzipPrintfHeadFrameAU GzipPrintfPinAU GzipRuntimePinAU
  GzipPrintfHeadHistoryAU GzipPrintfAdvanceAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Module S := GzVprintfStepAU.
Module HR := GzRunFacts.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation stype := ModelA.PStateA.
Local Notation parg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Local Notation map d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (map d bs) p g).
Local Notation wz := (Z_to_bv 64).
Local Notation writer := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Points.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation call_pre resv := (GzOpenSAU.cpreA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
  C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv)).
Local Notation call_post := (GzOpenSAU.cpostA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation pin m tp := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp).
Local Notation mem := (word->option byte).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Variables (resv:list (Z*Z)) (FOK:list Z->list parg->list Z->Z->Prop) (rule:gzst->Prop).
Variables (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word) (fc:bv 32) (m:mem)
  (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (R:footprint) (st:stype) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (p:Z) (g:gzst)
  (lo B A VA:Z) (fmt:list Z) (slots:list word) (args:list parg) (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:stype) (dx:DS) (bx:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Local Notation saved rule := (E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
  fmt slots args r).
Hypothesis input:E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary.
Hypothesis state:saved rule T mx sx dx bx gx fx Rx.

Lemma data :
  0<p /\ p+248<=ATOP /\ p+248<=2^64 /\ ATOP<=lo /\ lo+128<=bv_unsigned sp /\ bv_unsigned sp<=2^47 /\
  rng Rx lo (bv_unsigned sp-lo) /\ gz_fpA Rx p /\ gz_blkA mx p /\ mem_inv psegsAUS mx /\
  0<=gz_size gx<2^31 /\ rw_cells psegsAUS mx (p+40) [C4 (wz (gz_size gx))] /\
  0<=gz_skip gx<2^63 /\ rw_cells psegsAUS mx (p+112) [C8 (wz (gz_skip gx))] /\
  gz_s32 (gz_err gx) /\ rw_cells psegsAUS mx (p+120) [C4 (wz (gz_err gx))] /\
  gz_s32 (gz_again gx) /\ rw_cells psegsAUS mx (p+76) [C4 (wz (gz_again gx))].
Proof.
  pose proof input as (_ & _ & positive & _).
  pose proof state as (_ & _ & (_ & rep & _ & (strict & _) & owned) & _ & _ & _ & _ & _ & _ & before & _).
  pose proof (GzEntryKitAU.gz_entryA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
    C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv)
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI)
    C.gzc_rt_shbase_lawA E.depth T 128 L Rx mx sx dx LB bx FK ra sp tp fx lo B p gx ltac:(split;apply Z.leb_le;reflexivity)
    before rep owned) as (inv & _ & available & floor & room & stack & _ & _ & fp & _ & [_ top] & _).
  pose proof (GzVprintfKitAU.gzv_blk_ofA _ _ _ _ _ _ rep) as block.
  pose proof (GzipParamsGuardAU.handle_fields_after [] Rx mx mx _ _ _ p gx rep fp (munch_refl _ _) (wmono_refl _ _) I
      ltac:(intros;exact I)) as (_ & (err & _ & _ & _ & err_cell) & (again & _ & _ & _ & again_cell) & _ & _ & _ &
      (skip_rng & _ & _ & _ & skip_cell) & (size_rng & _ & _ & _ & size_cell) & _).
  pose proof strict as ((mode & want & upper & _ & skip & _ & _ & _ & _ & sized) & _).
  assert (small:0<=gz_size gx<2^31).
  { destruct (Z.eq_dec (gz_size gx) 0) as [->|nz]; [lia|].
    pose proof (proj1 (sized nz)) as same. unfold gz_u32 in size_rng. lia. }
  pose proof before as [(_ & _ & _ & _ & limit & _) (_ & _ & _ & _ & high & _)].
  pose proof (proj2 (@ATOP_range rc)) as atop. unfold ATOP_MAX in atop. unfold gz_s64 in skip_rng.
  repeat first [assumption|lia|split].
Qed.

Lemma weaken (after:gzst->Prop) T' : T'<=T -> after gx -> saved after T' mx sx dx bx gx fx Rx.
Proof.
  intros smaller valid. destruct state as (fr & stack & wh & _ & post & keep & list & sched & cfg & before & rest).
  refine (conj fr (conj stack (conj wh (conj valid (conj post (conj keep (conj list (conj sched (conj cfg (conj _ rest)))))))))).
  destruct before as [global (thread & align & link & fp & bound & inv & size & positive & cap & more)].
  split;[exact global|]. refine (conj thread (conj align (conj link (conj fp (conj bound (conj inv (conj size (conj positive (conj _ more))))))))). lia.
Qed.

Lemma enter D cost site :
  pin m tp -> 0<D -> 128+D<=E.depth -> cost<=T -> bv_unsigned site mod 2=0 ->
  pin mx tp /\ call_pre resv D cost L Rx mx sx dx LB bx FK site (wz (bv_unsigned sp-128)) tp fx lo B.
Proof.
  intros original positive depth ticks aligned.
  pose proof input as (_ & _ & _ & _ & _ & ((initial_rep & _) & initial_owns) & _ & _ & initial & _).
  pose proof initial as [(heap0 & _) _].
  pose proof state as (_ & stack & (_ & rep & _ & _ & owned) & _ & outer & _ & _ & _ & _ & before & _).
  pose proof outer as [(_ & inv & _ & _ & _ & _ & agree & _) _].
  pose proof before as [(allocated & _ & _ & _ & top & sys & _ & _ & page & _) (thread & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (lo<=bv_unsigned sp-E.depth) in room.
  split.
  - eapply GzipPrintfPinAU.after_phase;[exact thread|exact heap0|exact initial_rep|exact initial_owns|exact allocated|exact rep|exact owned
    |exact agree|exact original].
  - eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA
      C.gzc_errno_pushA E.depth T D cost L Rx mx mx sx dx LB bx FK ra site sp tp fx (bv_unsigned sp-128) lo B before).
    all: first [exact inv|exact stack|exact aligned|exact ticks|exact positive|lia|reflexivity
      |replace (bv_unsigned sp-(bv_unsigned sp-128)) with 128 by lia;reflexivity|split;[apply wmono_refl|intros;reflexivity]].
Qed.

Lemma restored (after:gzst->Prop) D cost T' my sy dy bys gy fy Ry :
  0<D -> 128+D<=E.depth -> D mod 8=0 -> 0<=T' -> cost+T'<=T ->
  call_post D (wz (bv_unsigned sp-128)) tp L Rx LB bx FK (window dx bx p gx) lo mx sy dy my bys fy B Ry ->
  GzCallAU.gz_bkeepA dx dy bx (window dx bx p gx) -> GzCallAU.gz_lkeepA dx dy bx bys -> S.gzv_oldkeepA dx dy ->
  DState.d_sched32 dy=DState.d_sched32 dx -> DState.d_cfg dy=DState.d_cfg dx ->
  DState.d_alloc_n dx<=DState.d_alloc_n dy<=DState.d_alloc_n dx+cost ->
  writer my dy bys p gy -> after gy -> gz_self gy=gz_self gx ->
  (forall b, In b (gz_blks gy) -> In b (gz_blks gx) \/ DState.d_alloc_n dx<=Z.of_N b) ->
  gz_pos gy+gz_skip gy+gz_have gy+r<=GzBoundS.GZ_OFF_MAX -> saved after T' my sy dy bys gy fy Ry.
Proof.
  intros positive depth align T0 tick returned kept listed old sched cfg count wh valid self fresh pos.
  assert (effects : (forall a,window dy bys p gy a -> window d bs p g a \/ window dx bx p gx a \/
      ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA LB bs FK) (bv_unsigned sp) a) /\
      (forall a,GzipPrintfHeadStepAU.gzv_args_regA slots args a -> ~window dy bys p gy a))
    by (eapply GzipPrintfHeadHistoryAU.carry; eassumption).
  destruct effects as [owned args_out].
  pose proof returned as [(_ & inv & _) _].
  eapply (GzipPrintfAdvanceAU.advance resv FOK rule after ra sp (wz 0) tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx
    [] [] mx my my D cost T' (window dx bx p gx) sy dy bys fy Ry gy).
  all: first [eassumption|intros z Hz;exact Hz|apply munch_refl|apply wmono_refl|solve [constructor]|solve [intros;exact I]].
Qed.

Lemma bind {X Y:Type} (op:ZHooksS.gzhooks ZHooksS.zgS->ZIface.SM ZHooksS.zgS X)
    (k:X->ZHooksS.gzhooks ZHooksS.zgS->ZIface.SM ZHooksS.zgS Y) n j nk jk rel owns restrel post Q ms :
  n<=T -> HR.gz_runL n j ZHooksD.G0 op (gz_blks gx) rel ->
  (forall x xs,rel x xs -> HR.gz_runL nk jk ZHooksD.G0 (k x) (owns x) (restrel x)) ->
  (forall x, HR.gz_lfr ZHooksD.G0 (k x)) -> I.implMDA Rx (lift resv op dx) sx post ms ->
  (forall x dy sy Ry my,post (x,dy) sy Ry my ->
    (exists xs, rel x xs /\ forall b,In b xs -> In b (gz_blks gx) \/ DState.d_alloc_n dx<=Z.of_N b) ->
    S.gzv_oldkeepA dx dy -> DState.d_sched32 dy=DState.d_sched32 dx -> DState.d_cfg dy=DState.d_cfg dx ->
    DState.d_alloc_n dx<=DState.d_alloc_n dy<=DState.d_alloc_n dx+n -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t dy)) ->
    I.implMDA Ry (lift resv (k x) dy) sy Q my) ->
  I.implMDA Rx (lift resv (fun hk=>ZIface.sbind (op hk) (fun x=>k x hk)) dx) sx Q ms.
Proof.
  intros enough runop runrest logs machine continue.
  pose proof state as (_ & _ & (_ & _ & _ & _ & (undup & present & _)) & _ & effect & _ & _ & _ & _ & before & _).
  pose proof effect as [(_ & _ & _ & _ & _ & _ & _ & sys & _) _].
  pose proof before as [(_ & tablex & nodup & _) (_ & _ & _ & _ & _ & _ & _ & allocated & capacity & _ & (older & _) & _)].
  eapply (S.gzv_seqA resv op k Rx dx sx n j nk jk (gz_blks gx) rel owns restrel post Q ms).
  all: first [exact (SysCellsP.sys_cells_wf _ _ _ _ sys)|eassumption|apply S.gzv_nodup_listA;exact undup|lia|idtac].
  intros b member. destruct (present b member) as (blk & mapped & _).
  destruct (proj1 (S.gzv_bmap_lookupA _ _ b tablex) blk mapped) as (sz & found & _).
  apply in_map_iff. exists (b,(fst (fst blk),sz));split;[reflexivity|exact (ZliftTblF.blk_lookup_In _ _ _ found)].
Qed.
End Points.
Arguments data {rc resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state.
Arguments enter {rc resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state.
Arguments restored {rc resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state.
Arguments weaken {rc resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m L R d LB bs FK p g lo B A VA fmt slots args r T mx sx dx bx gx fx Rx} state.
Arguments bind {rc resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m L R d LB bs FK p g lo B A VA fmt slots args r T mx sx dx bx gx fx Rx} state.
