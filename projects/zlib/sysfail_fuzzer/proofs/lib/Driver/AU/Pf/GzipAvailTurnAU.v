(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailTransferAU GzipRuntimePinAU GzLoadWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipLoad Require Refill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Granular Resource.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzLoadWalkPfAU. Module F:=GzipAvailFrameAU. Module S:=TrampSysStmt2SAU.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation back:=(wz (AddrAUS.f_gz_load+292)).
Local Notation child top := (wz (top + -128)).
Module Transfer := GzipAvailTransferAU.

Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem read (T:Z) L R m st d lb lib fk lo B place (supply:Transfer.transfer resv place) (old:list byte) (ai got fd p E top:Z) (H:Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (saved_ra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word)
    (fr:bvmap 5 word) (fc:bv 32) r err bs sy :
  let base:=Transfer.address place in let cap:=Z.of_nat (length old) in let size:=cap-ai in let dest:=base+ai in
  let req:=size-got in let X:=F.writes (bv_unsigned (child top)-depth) (bv_unsigned (child top)) tp (dest+got) req in
  F.pre resv depth T L R m st d lb lib fk back (child top) tp fc lo B -> weak m tp ->
  Transfer.available place lib cap (ai+got) -> 0<=ai<=cap -> 0<cap -> 0<=got<=size ->
  -2^31<=fd<2^31 -> Spatial.holds (Resource.footprint (Refill.checked psegsAUS base (length old) old)) m ->
  W.gld_loop_preAU p fd size dest H got m R top (W.gld_savedAU v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 saved_ra) ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd req false=(r,err,bs,sy) ->
  evtF psegsAUS R (fun ms=>exists i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mf,
    ms=W.gld_loop_msAU (AddrAUS.f_gz_load+292) p H E dest (wz size) back gp tp i0 i1 i2 (wz r) b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fr fc mf top /\
    munch X m mf /\ wmono psegsAUS m mf /\
    Spatial.holds (Refill.received psegsAUS (Granular.block psegsAUS True) base (length old) old (ai+got) bs) mf /\
    F.pre resv depth T L R mf st (F.state d sy err) lb lib fk back (child top) tp fc lo B /\
    weak mf tp /\ (strong m tp -> strong mf tp))
    (W.gld_loop_msAU (AddrAUS.f_gz_load+228) p H E dest (wz size) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros base cap size dest req X entry pin area ai_bound width part fd32 cells caller model.
  destruct (Refill.unpack psegsAUS m base (length old) old width cells) as [contents shadow].
  eapply evtF_cut;[eapply W.gz_load_read_call_walkAU;exact caller|]. intros ms ->.
  assert (small:Z.min req (2^30)=req).
  { apply Z.min_l. unfold req,size in *. destruct place; cbn [Transfer.available] in area; intuition lia. }
  unfold W.gld_read_call_msAU. fold req. rewrite small, (Z.add_comm got dest).
  eapply evtF_mono.
  {
    pose proof (supply T L R m st d lb lib fk lo B old (ai+got) fd
      back (child top) gp tp t0 t1 t2 (wz p) (wz H) a3 a4 a5 a6 a7 (wz E) (wz (p+76)) (wz size) (wz dest) (wz (p+28)) (wz SHB) (wz (shadow_of E)) (wz (shadow_of p+3)) (wz (shadow_of H)) (wz (Z.b2z (0<?dest))) t3 t4 t5 t6 fr fc r err bs sy) as run.
    cbv zeta in run. fold base cap in run.
    replace (cap-(ai+got)) with req in run by (unfold req,size;lia).
    replace (base+(ai+got)) with (dest+got) in run by (unfold dest;lia).
    exact (run entry pin area shadow ltac:(unfold size in part;lia) width fd32 contents model).
  }
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> & changed & mono & written & clean & rest).
  do 15 eexists. split;[|exact (conj changed (conj mono (conj (Refill.pack _ _ _ _ _ written clean) rest)))].
  replace (ret_pc back) with back by (apply bv_eq;vm_compute;reflexivity). reflexivity.
Qed.
End Turn.
