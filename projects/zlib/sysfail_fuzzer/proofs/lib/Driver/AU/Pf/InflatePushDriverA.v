(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushLibraryA InflatePushFilingA InflatePushSiblingA InflatePushOpenA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

#[local] Abbreviation open_driver :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI).
#[local] Abbreviation library_at := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH.

Local Lemma call_valid m d ps la lbl ha slot z st input cap :
  library_at ha m d ps la lbl -> (slot<16)%N ->
  h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z st) ->
  Forall (fun b=>0<=b<256) input -> zlength input<=8192 -> Z.of_N cap<=16384 ->
  InflateInvCall.zcall_ok (mkZCall input (Z.of_N cap) z).
Proof.
  intros (_ & [_ slots] & _) small selected bytes size capacity.
  destruct (slots (N.to_nat slot) ltac:(lia)) as (_ & _ & represented).
  rewrite nthN_nth in selected. rewrite selected in represented.
  destruct represented as (_ & srep). destruct srep as (s' & _ & addr & window & head & zs & _).
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ti & to & adler & typ & _).
  split;[exact bytes|]. split;[change (zlength input<2^32);lia|].
  split;[change (0<=Z.of_N cap<2^32);lia|exact (conj ti (conj to (conj adler typ)))].
Qed.

Theorem returned {rc:runConstT} resv F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl ha c slot z pv inp outp (cap fl:N) hp input st m er st' zr hd' d' s' R' ms' :
  let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head st) in
  let old:=nthN slot (d_h d) h_empty in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s (ac_lb F++la) lbl (ac_fk F) ha (ac_lo F) pv inp outp (Z.of_N cap) hp input st hd m
      (((st',zr),hd'),d') s' R' ms' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.tleafA (InflatePushModel.public_call resv z st input cap fl hd d s)
    (ITree.Exc.Ok ((((st',zr),hd'),d'),s')) ->
  actx_siteA F -> ac_lo F<=bv_unsigned sp<=ac_sp F -> open_driver F R d s m c la lbl er ->
  library_at ha m d (pws c) la lbl -> ArmSpecSA.dinv d -> d_alloc_n d+1<2^31 ->
  (slot<16)%N -> h_p old=Some (ZO_inf z st) -> nth (N.to_nat slot) (pws c) 0=pv ->
  Step.rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0<=outp<2^64 -> Z.of_N cap<=16384 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.head_atA ha st hp ->
  Forall (fun b=>0<=b<256) input -> zlength input<=8192 ->
  let final:=InflatePushResult.file d' slot (h_n old) (zr_strm zr) st' (is_head st) hd' in
  presFA AI F (winVA F) m (ms_mem ms') /\ InflatePushOpenA.image_kept m (ms_mem ms') /\
  ArmSpecSA.dinv final /\ exists nl, open_driver F R' final s' (ms_mem ms') c la (nl++lbl) er /\
    library_at ha (ms_mem ms') final (pws c) la (nl++lbl).
Proof.
  intros hd old native leaf site stack opened library invariant budget small selected word output address capacity head bytes size final.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  set (ps:=pws c) in *.
  destruct (InflatePushModel.public_call_leaf resv z st input cap fl hd d s st' zr hd' d' s' leaf) as [ghost model].
  assert (valid:=call_valid m d ps la lbl ha slot z st input cap library small selected bytes size capacity).
  assert (table:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushFilingA.file_public d slot z st input (Z.of_N cap) st' zr hd'
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) R s F la lbl ha ps (ac_lo F) pv inp outp hp m d' s' R' ms'
    native heap library small selected word scratch output address capacity head).
  destruct table as [filed subset].
  assert (zt:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv final) by
    (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushFilingA.file_public_ztinv;first [exact native|exact library|exact small|exact selected|exact head|exact valid|exact size|exact model]).
  assert (sel:h_p (nth (N.to_nat slot) (d_h d) h_empty)=Some (ZO_inf z st)) by
    (unfold old in selected;now rewrite nthN_nth in selected).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushSiblingA.from_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s la lbl ha ps (N.to_nat slot) z (ac_lo F) pv inp outp (Z.of_N cap) hp input st m st' zr hd' d' s' R' ms'
    native heap library (proj2 (ArmSpecSA.di_ids _ invariant)) ltac:(lia) sel word scratch output address capacity head) as siblings.
  destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushLibraryA.after_file rc AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L F) R d s (ac_lb F++la) lbl (ac_fk F) ha la ps slot z (ac_lo F) pv inp outp (Z.of_N cap) hp input st hd m st' zr hd' d' s' R' ms'
    native library invariant small selected word filed subset zt siblings) as (nl & grown & restored).
  assert (limit:d_alloc_n d'<2^31).
  { destruct native as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
      & fr & fc & mx & nb & blocks & _ & _ & _ & ticks & _). lia. }
  assert (filed_inv:ArmSpecSA.dinv final).
  { apply (proj1 (InflatePushFilingA.file_public_dinv d slot st input (Z.of_N cap) st' zr hd'
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) R s (ac_lb F++la) lbl (ac_fk F)
      ha (ac_lo F) pv inp outp hp m d' s' R' ms' native invariant small limit)). }
  assert (heap_after:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (ModelA.psa_m s')
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F la (nl++lbl)) (ms_mem ms')).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa;now rewrite app_assoc. }
  destruct (InflatePushOpenA.from_post_with_frame F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl nl ha c slot z pv inp outp (Z.of_N cap) hp input st m er st' zr hd' d' s' R' ms'
    native site stack opened library small selected word output address capacity head heap_after restored filed_inv)
    as [[current image] kept].
  split;[exact kept|]. split;[exact image|]. split;[exact filed_inv|]. exists nl;exact (conj current restored).
Qed.
