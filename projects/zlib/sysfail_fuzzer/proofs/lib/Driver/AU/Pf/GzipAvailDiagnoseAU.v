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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFailedBranchAU GzipReadStrerrorServiceAU GzipErrorResultAU.
Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module O:=GzipAvailOuterAU. Module S:=GzipAvailStartAU.
Module Branch:=GzipAvailFailedBranchAU. Module W:=GzLoadWalkPfAU.
Local Notation wz:=(Z_to_bv 64). Local Notation mem:=(word->option byte). Local Notation E:=S.E.
Local Notation thread:=(wz C.gzc_RATPA).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA. Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Definition return_address:=wz (AddrAUS.f_gz_load+564).
Definition string_address:=wz (AddrAUS.f_gz_load+548).
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition result p ai base cap (got:Z) top gp tp f fc m st_d lb lib fk g L R lo B er :=
  let H:=top-68 in let dest:=base+ai in let size:=cap-ai in let child:=(top-80)-128 in
  GzipErrorResultAU.result return_address (wz child) gp tp (wz p) (wz H) (wz E) (wz (p+76)) (wz size) (wz dest) (wz (p+28)) (wz SHB) (wz (shadow_of E)) (wz (shadow_of p+3)) (wz (shadow_of H)) (wz (Z.b2z (0<?dest))) f fc L R m st_d lb lib fk p g (-1) (StrError.strerror_m er) lo B.
Theorem call D L R m st d lb lib fk p h lo B ra sp gp tp f fc ai base cap got ms :
  let top:=bv_unsigned sp in let er:=DslZlibS.zt_errno (DState.d_t d) in
  208+depth<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> strong m tp ->
  rep m (bmapA (DState.d_blocks d) lib) p h -> GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) h lib ->
  GzReadM.gz_rhinv h -> 0<p<2^64 -> 0<=er<2^31 -> Branch.at_error p ai base cap got top gp tp f fc m er ms ->
  ImplA.implMDA R (GzOpenSAU.gz_error_zA resv h (-1) (Some (StrError.strerror_m er)) d) st
    (result p ai base cap got top gp tp f fc m d lb lib fk h L R lo B er) ms.
Proof.
  intros top er deep parent pin handle owned read pos limit state.
  pose proof parent as [(_ & _ & _ & _ & high & sys & _ & _ & above & _) (threadp & align & _ & _ & upper & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in above;pose proof (@ATOP_lo rc).
  change depth with 32768 in deep. set (parent_sp:=(top-80)). set (child:=parent_sp-128).
  assert (word_ok:bv_unsigned (wz child)=child) by (apply wa_unsigned;unfold child,parent_sp,top;lia).
  destruct (S.facts resv D ticks L R m st d lb lib fk ra sp tp fc lo B parent) as (places & _).
  assert (aligned:parent_sp mod 16=0) by (unfold parent_sp,top;first [exact align|rewrite Zminus_mod,align;reflexivity]).
  destruct (places 128 parent_sp ltac:(lia) ltac:(unfold parent_sp,top;lia) ltac:(unfold parent_sp,top;lia) aligned) as (_ & fp).
  pose proof (O.push resv D ticks depth L R st d lb lib fk lo B ra sp tp fc m child return_address parent
    ltac:(change depth with 32768;lia) ltac:(change depth with 32768;unfold child,parent_sp,top;lia) ltac:(unfold child,parent_sp,top;lia)
    ltac:(replace (bv_unsigned sp-child) with 208 by (unfold child,parent_sp,top;ring);reflexivity) eq_refl) as before.
  destruct state as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
  subst tp. unfold result;fold child. eapply GzipReadStrerrorServiceAU.diagnose.
  - rewrite word_ok;unfold child,parent_sp,top;lia.
  - exact before.
  - exact pin.
  - exact handle.
  - exact owned.
  - exact pos.
  - exact (GzReadM.gz_rhinv_path h read).
  - lia.
  - intros. replace (ret_pc _) with string_address by (apply bv_eq;vm_compute;reflexivity).
    exact (W.gz_load_strerr_ret_walkAU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent_sp R fp).
Qed.
End Call.
