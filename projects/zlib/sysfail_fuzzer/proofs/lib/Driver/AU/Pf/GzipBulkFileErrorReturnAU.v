(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzLeafStateAU GzCallInstSAU GzCallAU GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileDiagnoseAU GzipBulkFileEntryAU GzipBulkReadFrameAU GzipAvailRestoredAU GzipAvailErrorFrameAU GzAvailLoadWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module K:=GzipBulkFileDiagnoseAU. Module F:=GzipAvailFrameAU. Module Y:=GzipAvailRestoredAU. Module Z:=GzipBulkFileEntryAU.
Module W:=GzLoadWalkPfAU. Module C:=GzCallInstSAU.
Local Notation wz:=(Z_to_bv 64). Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA. Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition progress p base total remain top gp tp temp fx fcx mf last :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    last=MS (GzipBulkReadFrameAU.registers Z.link (wz (top-240)) gp tp t0 t1 t2 p total remain (wz (-1)) a1 a2 a3 a4 a5 a6 a7
      temp (wz base) t3 t4 t5 t6) fx (wz (AddrAUS.f_gz_read+544)) fcx None mf (seg_rom psegsAUS).
Definition outcome D L R m d lb lib fk p g lo B sp gp tp temp base total remain h dx sx Rx ms :=
  let top:=bv_unsigned sp in let final:=ms_mem ms in let table:=bmapA (DState.d_blocks d) lib in let change:=GzOpenSAU.gz_error_xA table p g in
  exists fx fcx libx,progress p base total remain top gp tp temp fx fcx final ms /\
    F.post D sp tp L R lb lib fk change lo m sx dx final libx fcx B Rx /\
    (forall a cs,top-368<=a -> a+Z.of_nat (cells_size cs)<=top -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS final a cs) /\
    GzCallAU.gz_bkeepA d dx lib change /\ GzCallAU.gz_lkeepA d dx lib libx /\ rep final (bmapA (DState.d_blocks dx) libx) p h /\
    gz_in_heapA (bmapA (DState.d_blocks dx) libx) h libx /\ GzOpenSAU.gz_error_lookup_keepA g d dx.

Theorem call D L R m st d lb lib fk ra sp gp tp total remain temp f fc lo B p g base cap er h dx sx Rx ms :
  let top:=bv_unsigned sp in let inner:=top-240 in let H:=top-108 in let table:=bmapA (DState.d_blocks d) lib in
  368+depth<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g lib ->
  rw_cells psegsAUS m (inner-128) (W.gld_spillAU p H++W.gld_savedAU (wz base) temp (wz (p+16)) (wz 4294967295) (wz SHB)
    (wz (p+8)) (wz (p+72)) (wz (p+120)) (wz remain) (wz (shadow_of p)) (wz total) (wz p) Z.link) ->
  K.result p H base cap inner gp tp f fc m d lb lib fk g L R lo B er (h,dx) sx Rx ms ->
  evtF psegsAUS Rx (outcome D L R m d lb lib fk p g lo B sp gp tp temp base total remain h dx sx Rx) ms.
Proof.
  intros top inner H table deep parent repr owned inner_frame
    (fx & fcx & floats & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mf & libx & -> & report & stable).
  pose proof parent as [(_ & _ & _ & _ & upper & sys & _ & _ & low & _) (_ & aligned & _ & _ & capsp & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in aligned,upper,room,report. change (ATOP+4096<=lo) in low;change depth with 32768 in deep.
  set (q:=top-368). replace (wz (inner-128)) with (wz q) in report by (unfold inner,q;f_equal;ring).
  destruct (GzipAvailErrorFrameAU.restore resv 368 D ticks L R m st d lb lib fk ra sp tp fc lo B p g sx dx mf libx fcx Rx
      ltac:(lia) eq_refl deep parent repr owned report) as (saved & places & full_stack & finish).
  pose proof (proj1 (proj2 (proj1 report))) as valid.
  replace (ret_pc K.return_address) with K.return_address by (apply bv_eq;vm_compute;reflexivity).
  replace (inner-128) with q in inner_frame by (unfold inner,q;ring).
  match type of inner_frame with rw_cells _ _ _ (?spill++?sv) =>
    assert (inside:rw_cells psegsAUS mf q (spill++sv)) by (eapply saved;[unfold q;lia|change (q+128<=top);unfold q;lia|exact inner_frame]);
    pose proof (rw_cells_merge psegsAUS mf q [] spill sv inside) as installed end.
  destruct (places 128 inner ltac:(lia) ltac:(unfold q,inner;lia) ltac:(unfold inner;lia)
      ltac:(unfold inner;rewrite Zminus_mod,aligned;reflexivity)) as (geo & fp).
  destruct (places 240 top ltac:(lia) ltac:(unfold q;lia) ltac:(lia) aligned) as (geo2 & fp2).
  replace q with (inner+ -128) in installed by (unfold q,inner;ring).
  eapply evtF_cut;[eapply W.gz_load_gzerr_ret_walkAU|].
  { unfold W.gld_midAU;split;[exact installed|]. split;[eapply (proj1 (stk_split _ _ lo (inner+ -128) top full_stack ltac:(unfold inner;lia)))|].
    exact (conj valid (conj geo fp)). }
  intros intermediate (-> & stack).
  eapply evtF_mono;[eapply Z.progress;[exact geo2|exact fp2]|].
  intros state ->. unfold outcome;cbv zeta. exists fx,fcx,libx. split.
  - unfold progress;do 14 eexists;reflexivity.
  - exact (conj finish (conj saved stable)).
Qed.
End Exit.
