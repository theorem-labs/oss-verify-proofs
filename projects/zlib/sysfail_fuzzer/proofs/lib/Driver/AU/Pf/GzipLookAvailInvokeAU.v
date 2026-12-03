(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailAllAU GzLookWalkPfAU GzipReadNestedFrameAU GzipGetsNativeFetchAU GzipReadRetryInputAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateKeepAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Definition frame_size:Z:=112.
Definition site (pending:bool):=if pending then 848 else 180.
Definition link pending:=wz (AddrAUS.f_gz_look+site pending).
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem call_budget {Context:Type} (resource:(word->option byte)->Context->Prop)
  (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) T (available:ticks<=T) pending D L R m st d lb lib fk ra sp gp tp fc lo B p g saved (ghost:Context) t0 t1 t2 s2 s3 s4 s5 s7 s8 s9 s10 s11
  a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let low:=top-frame_size in let child:=D-frame_size in
  208+GzStackDepthsSA.GZERROR_STACK_SA<=child ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> handle m d lib p g -> 0<=p<2^64 -> gz_mode g=GZ_READ -> 0<gz_size g -> gz_how g<>COPY ->
  mem_inv image m -> stk image m lo low -> rw_cells image m low saved -> Z.of_nat (cells_size saved)=frame_size ->
  resource m ghost ->
  (forall code h dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx,
     post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx ->
     GzCallAU.gz_lkeepA d dx lib libx -> GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) ->
     W.rd_hpostW2A gd gi snd p (code,h) mx (table dx libx) ->
     W.blk_mkeepA g h (table d lib) (table dx libx) ->
     (forall a,p+160<=a<p+172 -> mx (wa a)=m (wa a)) ->
     (forall bo oo k,gz_out g=Some (bo,oo) -> table d lib bo=Some k -> forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> mx (wa a)=m (wa a)) ->
     rw_cells image mx low saved -> resource mx ghost ->
     Q ((code,h),dx) sx Rx (GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+site pending) p s2 s3 s4 s5 s7 s8 s9 s10 s11
       (link pending) gp tp u0 u1 u2 (wz code) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top)) ->
  impl R (lift (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st Q
    (GzLookWalkPfAU.glk_msAU AddrAUS.f_gz_avail p s2 s3 s4 s5 s7 s8 s9 s10 s11 (link pending) gp tp t0 t1 t2
       (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top low child deep parent pin0 hand pointer mode size notcopy valid stack saved0 size_saved buffer next.
  assert (child_depth:0<child<=D-frame_size) by (change (208+32768<=child) in deep;unfold child;lia).
  assert (aligned:bv_unsigned (link pending) mod 2=0) by (destruct pending;vm_compute;reflexivity).
  pose proof parent as [(oldheap & _ & _ & _ & _ & sys & _) (thread & _)]. 
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (entered:pre child ticks L R m st d lb lib fk (link pending) (wz low) tp fc lo B).
  { eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D T child ticks L R m m st d lb lib fk ra (link pending) sp tp fc low lo B).
    all:first [exact parent|exact aligned|exact valid|exact stack|solve [unfold low,top,frame_size,child,GzReadP.GZLOOK_TICKS_S,GzReadP.GZAVAIL_TICKS_S in *;lia]|
       solve [unfold low,top;replace (bv_unsigned sp-(bv_unsigned sp-frame_size)) with frame_size by ring;reflexivity]|
       solve [split;[apply wmono_refl|intros;reflexivity]]]. }
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & _).
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 hand) as (ids & members & separate). split;[exact ids|]. split;[|exact separate].
    intros id present. destruct (members id present) as (k & hit & member). exists k;split;[exact hit|apply in_or_app;now right]. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { apply (GzipAvailAllAU.call resv child p g a1 a2 deep L R d st lb lib fk m (link pending) (wz low) gp tp t0 t1 t2 (wz p) (wz (p+136))
      (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B).
    - split;[apply wa_unsigned;lia|auto].
    - exact entered.
    - exact (proj1 (proj1 hand)).
    - exact owned.
    - exact (conj rh (conj size (conj wq (conj ui notcopy)))).
    - exact Logic.I.
    - exact pin0.
    - contradiction.
    - contradiction. }
  intros [[code h] dx] sx Rx last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & libx &
    -> & after & kept & live & _ & repr & map & cursor & output).
  assert (inner:post child (wz low) tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a) lo m sx dx mx libx fc' B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact after|intros a [hit|bad];[exact hit|contradiction]]. }
  set (first:=GzLookWalkPfAU.glk_msAU AddrAUS.f_gz_avail p s2 s3 s4 s5 s7 s8 s9 s10 s11 (link pending) gp tp t0 t1 t2
      (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
  set (last:=GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+site pending) p s2 s3 s4 s5 s7 s8 s9 s10 s11 (link pending) gp tp u0 u1 u2
      (wz code) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top).
  assert (buf:resource mx ghost).
  { eapply (LazyCallRegion.spatial_frame image GzipGetsNativeFetchAU.destination resource
      (fun y=>post child (wz low) tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a)
         lo m sx dx (ms_mem y) libx fc' B Rx) first ghost local) with (ms':=last);[|exact inner|exact buffer].
    intros y effect a inside. exact (GzipReadRetryInputAU.scratch_kept child L R m (ModelA.psa_m st) d lb lib fk p g (wz low) tp lo
      sx dx (ms_mem y) libx fc' B Rx oldheap hand thread effect a (or_introl inside)). }
  assert (nested:post child (wz low) tp L R lb lib fk
      (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a) lo m sx dx mx libx fc' B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact inner|intros a inheap;now left]. }
  destruct (GzipReadNestedFrameAU.pop resv frame_size D T L R Rx m m mx st sx d dx lb lib libx fk ra sp tp fc fc' lo B saved p g 0
      ltac:(unfold frame_size,child in *;lia) eq_refl ltac:(lia) size_saved parent hand (munch_refl _ _) (wmono_refl _ _) saved0 nested)
     as [restored outer].
  assert (ret:ret_pc (link pending)=link pending).
  { rewrite <-(Z_to_bv_bv_unsigned (link pending)). apply ret_pc_even;[apply bv_unsigned_in_range|exact aligned]. }
  rewrite ret. apply (next code h dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx);try assumption.
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|]. intros a [hit|empty];[now left|unfold GzReadP.in_buf in empty;lia].
Qed.
Definition call {Context:Type} (resource:(word->option byte)->Context->Prop)
    (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) :=
  call_budget resource local GzReadP.GZLOOK_TICKS_S ltac:(unfold GzReadP.GZLOOK_TICKS_S,GzReadP.GZAVAIL_TICKS_S;lia).
Definition with_read_buffer := call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
