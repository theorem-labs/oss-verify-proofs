(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA DslZlibS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileLoadStopAU GzipReadStrerrorServiceAU GzipErrorResultAU.
Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module O:=GzipAvailOuterAU. Module S:=GzipAvailStartAU.
Module W:=GzLoadWalkPfAU.
Local Notation wz:=(Z_to_bv 64). Local Notation mem:=(word->option byte). Local Notation E:=S.E.
Local Notation thread:=(wz C.gzc_RATPA).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA. Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Definition return_address:=wz (AddrAUS.f_gz_load+564).
Definition string_address:=wz (AddrAUS.f_gz_load+548).
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition result p H base cap top gp tp f fc m st_d lb lib fk g L R lo B er :=
  let child:=top-128 in
  GzipErrorResultAU.result return_address (wz child) gp tp (wz p) (wz H) (wz E) (wz (p+76)) (wz cap) (wz base) (wz (p+28)) (wz SHB) (wz (shadow_of E)) (wz (shadow_of p+3)) (wz (shadow_of H)) (wz (Z.b2z (0<?base))) f fc L R m st_d lb lib fk p g (-1) (StrError.strerror_m er) lo B.
Theorem call D L R m st d lb lib fk p h lo B ra sp gp tp f fc base cap ms :
  let top:=bv_unsigned sp in let inner:=top-240 in let H:=top-108 in let er:=DslZlibS.zt_errno (DState.d_t d) in
  368+depth<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> strong m tp ->
  rep m (bmapA (DState.d_blocks d) lib) p h -> GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) h lib ->
  GzReadM.gz_rhinv h -> 0<p<2^64 -> 0<=er<2^31 -> GzipBulkFileLoadStopAU.diagnostic p H base cap inner gp tp f fc m er ms ->
  AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_error_zA resv h (-1) (Some (StrError.strerror_m er)) d) st
    (result p H base cap inner gp tp f fc m d lb lib fk h L R lo B er) ms.
Proof.
  intros top inner H er deep parent pin handle owned read pos limit state.
  pose proof parent as [(_ & _ & _ & _ & high & sys & _ & _ & above & _) (threadp & align & _ & _ & upper & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in above;pose proof (@ATOP_lo rc).
  change depth with 32768 in deep. set (child:=inner-128).
  assert (word_ok:bv_unsigned (wz child)=child) by (apply wa_unsigned;unfold child,inner,top;lia).
  destruct (S.facts resv D ticks L R m st d lb lib fk ra sp tp fc lo B parent) as (places & _).
  destruct (places 128 inner ltac:(lia) ltac:(unfold inner,top;lia) ltac:(unfold inner,top;lia) ltac:(unfold inner,top;rewrite Zminus_mod,align;reflexivity)) as (_ & fp).
  pose proof (O.push resv D ticks depth L R st d lb lib fk lo B ra sp tp fc m child return_address parent
    ltac:(change depth with 32768;lia) ltac:(change depth with 32768;unfold child,inner,top;lia) ltac:(unfold child,inner,top;lia)
    ltac:(replace (bv_unsigned sp-child) with 368 by (unfold child,inner,top;ring);reflexivity) eq_refl) as before.
  destruct state as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
  subst tp. unfold result;fold child. eapply GzipReadStrerrorServiceAU.diagnose.
  - rewrite word_ok;unfold child,inner,top;lia.
  - exact before.
  - exact pin.
  - exact handle.
  - exact owned.
  - exact pos.
  - exact (GzReadM.gz_rhinv_path h read).
  - lia.
  - intros. replace (ret_pc _) with string_address by (apply bv_eq;vm_compute;reflexivity).
    exact (W.gz_load_strerr_ret_walkAU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inner R fp).
Qed.
End Call.
