(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA GzipLookAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA GzEntryKitAU.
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

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition restore (pad:list byte) (s11:word) s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra:=
  GzLookWalkPfAU.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition resumed {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (res:Z*gzst) dx sx Rx ms :=
  let '(code,h):=res in let pending:=gz_junk g=?0 in let top:=bv_unsigned sp in
  exists (pad:list byte) v4 v7 v8 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx,
    ms=GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+GzipLookAvailInvokeAU.site pending) p (wz (p+64)) (wz (p+68)) v4 (wz (shadow_of p+8)) v7 v8 s9 s10 s11
        (GzipLookAvailInvokeAU.link pending) gp tp u0 u1 u2 (wz code) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top /\
    (pending=true -> v4=wz (p+144) /\ v8=wz (shadow_of p+18)) /\
    rw_cells image mx (top-frame_size) (restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) /\
    W.rd_hpostW2A gd gi snd p (code,h) mx (table dx libx) /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\ resource mx ghost.

Definition reset_register p (pending:bool) ms :=
  reg_get (ms_regs ms) (Z_to_bv 5 (if pending then 23 else 24))=wz (shadow_of p+8).
Theorem call_registered {Context:Type} (resource:(word->option byte)->Context->Prop) (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource)
 D L R m st d lb lib fk ra sp gp tp fc lo B p g (ghost:Context) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> bv_unsigned a0=p ->
  pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_size g -> gz_how g<>COPY -> GzipLookAvailModel.input_call g -> resource m ghost ->
  impl R (lift (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st
    (fun z sx Rx ms=>resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (fst z) (snd z) sx Rx ms /\ reset_register p (gz_junk g=?0) ms)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
Proof.
  intros deep addr pre0 pin0 handle0 mode size how [empty sniff] res0.
  pose proof ((proj1 (proj2 (proj1 handle0))) mode) as (rh & wq & ui & _).
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 handle0) as (ids & members & separate). split;[exact ids|]. split;[|exact separate].
    intros id present. destruct (members id present) as (k & hit & member). exists k;split;[exact hit|apply in_or_app;now right]. }
  assert (width:frame_size<=D) by (change (frame_size+208+32768<=D) in deep;lia).
  assert (child_depth:208+GzStackDepthsSA.GZERROR_STACK_SA<=D-frame_size) by lia.
  set (top:=bv_unsigned sp) in *. set (low:=top-frame_size).
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) (thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth). fold top in depth,ceiling.
  change (ATOP+4096<=lo) in page. pose proof (@ATOP_lo rc).
  unfold impl. eapply SysStepF.implF_from_evtF. eapply evtF_mono.
  { exact (LookExistingAU.start resv D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B p g width addr ltac:(lia) pre0 (proj1 pin0)
       (proj1 (proj1 handle0)) owned rh). }
  intros first (pad &  m1 & -> & writes & wm & pre1 & _ & rep & _ & (saved1 & stack & valid & geo & foot) & _).
  assert (handle1:handle m1 d lib p g).
  { split;[|exact (proj2 handle0)]. split;[exact rep|]. split.
    - intros _. exact ((proj1 (proj2 (proj1 handle0))) mode).
    - intros write. clear -mode write. unfold GZ_READ,GZ_WRITE in *;lia. }
  change (munch [(top-frame_size,top)] m m1) in writes.
  pose proof (GzEntryKitAU.gz_chg_of_munchA m m1 lo top frame_size ltac:(lia) ltac:(unfold frame_size;lia) writes wm) as change.
  assert (pin1:pin m1 tp).
  { rewrite thread in pin0 |- *. exact (GzipRuntimePinAU.across_stack C.gzc_RATPA loc
      ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m m1 lo top pin0 ltac:(lia) change). }
  assert (resources:resource m1 ghost).
  { eapply local;[|exact res0]. eapply LazyCallRegion.munch_agrees;[|exact writes|exact wm].
    intros a in_array. unfold GzipGetsNativeFetchAU.destination in in_array.
    assert (limits:0<=AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32769<=HIGHMEM_LO) by (split;apply Z.leb_le;reflexivity).
    split;[unfold HIGHMEM_LO in limits;lia|]. cbn [outside];split;[unfold HIGHMEM_LO in limits;lia|exact Logic.I]. }
  assert (entered:post D sp tp L R lb lib fk (fun _=>False) lo m st d m1 lib fc B R).
  { eapply GzDpostSeqAU.gz_call_post_frameA;try first [eassumption|GzipReadModeAU.frame_law].
    pose proof pre1 as [(_ & _ & _ & _ & _ & sys1 & _) _]. exact (proj1 (proj2 (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys1))). }
  assert (pointer:0<=p<2^64) by (rewrite <-addr;apply bv_unsigned_in_range).
  unfold LookExistingAU.dispatch. destruct (Z.eqb_spec (gz_junk g) 0) as [zero|junk].
  1:rewrite (empty zero),Z.eqb_refl.
  2:specialize (sniff junk);apply Z.eqb_neq in sniff;rewrite sniff.
  all:let branch:=lazymatch goal with _ : gz_junk ?old=0 |- _ => constr:(true) | _ => constr:(false) end in
      eapply GzipLookAvailInvokeAU.call with (pending:=branch)(resource:=resource)(ghost:=ghost)(saved:=restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
       (D:=D)(L:=L)(R:=R)(m:=m1)(st:=st)(d:=d)(p:=p)(resv:=resv)(lb:=lb)(lib:=lib)(fk:=fk)(ra:=ra)(sp:=sp)(lo:=lo)(B:=B)(g:=g)
       (Q:=fun z sx Rx ms=>resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (fst z) (snd z) sx Rx ms /\ reset_register p branch ms);
     first [exact local|exact child_depth|exact pre1|exact pin1|exact handle1|exact pointer|exact mode|exact size|exact how|
            exact valid|exact stack|exact saved1|reflexivity|exact resources|idtac].
  all:intros code h dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx after kept live repr map cursor output save res.
  all:unfold resumed;cbn [fst snd].
  1:rewrite zero,Z.eqb_refl. 2:rewrite (proj2 (Z.eqb_neq _ _) junk).
  all:split;[|reflexivity].
  all:exists pad;do 21 eexists;split;[reflexivity|].
  all:split;[intros yes;first [split;reflexivity|discriminate]|]. all:split;[exact save|].
  all:split;[|exact (conj kept (conj live (conj repr (conj map res))))].
  all:eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|
      eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact entered|exact after]|
      intros a [bad|allowed];[contradiction|exact allowed]].
Qed.

Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop) (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource)
 D L R m st d lb lib fk ra sp gp tp fc lo B p g (ghost:Context) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> bv_unsigned a0=p ->
  pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_size g -> gz_how g<>COPY -> GzipLookAvailModel.input_call g -> resource m ghost ->
  impl R (lift (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st
    (fun z=>resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (fst z) (snd z))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
Proof.
  intros deep addr pre0 pin0 hand mode size how input held.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (call_registered resource local D L R m st d lb lib fk ra sp gp tp fc lo B p g ghost t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr deep addr pre0 pin0 hand mode size how input held).
  - intros result sx Rx ms [resumed0 register];exact resumed0.
Qed.
End Caller.
