(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA GzEntryKitAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzLeafKeepAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLoopEnteredAU GzAvailIdlePfAU.
Definition frame_size:Z:=192.
Module Loop:=GzipFetchLoopSetupAU.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Definition arrived {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
   D L R m st d lb lib fk ra (sp:word) gp tp fc lo B p g t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr first :=
  let q:=bv_unsigned sp-frame_size in
  exists mf j v0 v1 v2 v3 v4 v5 v6 v7 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11,
     first=MS (mkR ra (wz q) gp tp t0 t1 t2 (wz p) k1 v0 v1 v2 v3 v4 v5 v6 v7
         k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+324)) fc None mf (seg_rom image) /\
     rw_cells image mf q (CB 88 j::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
     munch [(q,bv_unsigned sp)] m mf /\ wmono image m mf /\
     pre D GzReadPW2.GZFETCH_TICKS_W L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\
     handle mf d lib p g /\ resource mf ghost /\ Loop.registers p k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 /\ Loop.locals p q mf /\
     GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R frame_size (bv_unsigned sp).

Theorem enter {Context:Type} (area:Z->Prop) (inside:forall a,area a -> 0<=a<HIGHMEM_LO) (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image area resource) (ghost:Context)
   D L R m st d lb lib fk ra (sp:word) gp tp fc lo B p g t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
   frame_size<D -> bv_unsigned a0=p -> pre D GzReadPW2.GZFETCH_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
   pin m tp -> handle m d lib p g -> gz_mode g=GZ_READ ->
   (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> resource m ghost ->
   evtF image R (arrived resource ghost D L R m st d lb lib fk ra sp gp tp fc lo B p g t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr)
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom image)).
Proof.
  intros width addr parent pin0 [[rep rest] owns] mode pass held.
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct owns as (ids & members & apart). split;[exact ids|]. split;[|exact apart]. intros id in_.
    destruct (members id in_) as (k & hit & member). exists k;split;[exact hit|apply in_or_app;now right]. }
  destruct (GzAvailIdlePfAU.fr_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI)
    (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D GzReadPW2.GZFETCH_TICKS_W frame_size L R m st d lb lib fk ra sp tp fc lo B p g
    ltac:(unfold frame_size in *;lia) parent rep owned) as (valid & stack & geo & foot & apart & shadow & cover & _ & _ & _ & bounds).
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p g rep mode) as (err & eof & block).
  pose proof rep as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & data & _ & _ & _ & _ & range & _).
  assert (again:rw_cells image m (p+76) [C4 (wz (gz_again g))]) by (exact (GzqRepCellsP.rw_cells_slice image m p _ 14 1 data)).
  assert (err_range:gz_s32 (gz_err g)) by (unfold gz_ranges in range;tauto).
  assert (again_range:gz_s32 (gz_again g)) by (unfold gz_ranges in range;tauto).
  set (top:=bv_unsigned sp) in *. set (q:=top-frame_size).
  assert (pword:wz p=a0) by (rewrite <-addr;apply Z_to_bv_bv_unsigned).
  assert (spword:wz top=sp) by apply Z_to_bv_bv_unsigned.
  eapply evtF_mono.
  { rewrite <-pword,<-spword. eapply GzipFetchLoopEnteredAU.enter;first [eassumption|exact pass]. }
  intros first (mf & j & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 &
     -> & cells & writes & mono & inv & low_stack & regs & locals).
  pose proof parent as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). fold top in room. change (ATOP+4096<=lo) in page.
  pose proof (@ATOP_lo rc). pose proof (GzEntryKitAU.gz_chg_of_munchA m mf lo top frame_size ltac:(lia) ltac:(unfold frame_size;lia) writes mono) as change.
  assert (rep1:GzLeafStateAU.gzrepA gd gi mf (table d lib) p g).
  { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=top).
    - apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
    - apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
    - exact rep.
    - exact owned.
    - exact bounds.
    - lia.
    - exact mono.
    - exact (proj2 change). }
  assert (local1:resource mf ghost).
  { eapply local;[|exact held]. eapply LazyCallRegion.munch_agrees;[|exact writes|exact mono]. intros a in_.
    pose proof (inside _ in_) as limits. pose proof (proj1 (proj2 (proj2 (proj2 geo)))) as lower.
    split;[unfold HIGHMEM_LO in limits;lia|]. cbn [outside];split;[unfold top,q,frame_size,HIGHMEM_LO in *;lia|exact Logic.I]. }
  unfold arrived;do 21 eexists;split;[reflexivity|]. split;[exact cells|]. split;[exact writes|]. split;[exact mono|].
  split;[eapply C.gzc_pre_frameA;[exact parent|lia|exact inv|exact change]|].
  split.
  - rewrite thread in pin0 |- *. eapply GzipRuntimePinAU.across_stack with (lo:=lo)(sp:=top);
      [apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity|exact pin0|lia|exact change].
  - split;[|exact (conj local1 (conj regs (conj locals (conj geo foot))))].
    split;[|exact owns]. split;[exact rep1|].
    split;[intros reading;exact ((proj1 rest) reading)|]. intros writing;clear -writing mode;unfold GZ_READ,GZ_WRITE in *;lia.
Qed.
End Caller.
