(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLoadWalkPfAU GzipCopyLoadSetupAU GzipCopyLoadCellsAU
  GzipCopyLoadTurnsAU GzipAvailStartAU GzipAvailOuterAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLoadWalkPfAU. Module Loop:=GzipCopyLoadTurnsAU. Module F:=GzipAvailFrameAU.
Module C:=GzCallInstSAU. Module Start:=GzipAvailStartAU. Module Fields:=GzipCopyLoadCellsAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation E:=Start.E.
Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p fd ag have obj (old:list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc :
  let top:=bv_unsigned sp in let q:=top-128 in let base:=ab3_addr obj in let cap:=count old in
  let sy:=DslZlibS.zt_sys (DState.d_t d) in let er:=DslZlibS.zt_errno (DState.d_t d) in
  Loop.area D R lib lo p fd 0 obj old sp ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  gz_blkA m p -> rw_cells psegsAUS m p [C4 (wz have)] ->
  rw_cells psegsAUS m (p+28) [C4 (wz fd)] -> rw_cells psegsAUS m (p+76) [C4 (wz ag)] ->
  rw_cells psegsAUS m base [CB (length old) old] -> shz psegsAUS m base cap ->
  evtF psegsAUS R (fun final=>exists mx,
    Loop.head resv D T L R st d lb lib fk lo B p fd 0 E obj old ra sp gp tp ra
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mx [] sy 0 final /\
    rw_cells psegsAUS mx (p+76) [C4 (wz 0)] /\ (strong m tp->strong mx tp) /\
    munch [(q,top);(p,p+4);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mx /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz base) (wz cap) (wz p) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS)).
Proof.
  intros top q base cap sy er area call pin block count0 descriptor retry data shadow.
  destruct area as [listed above fits below place width cursor start end_ apart fd32 cover fp geo deep (self & owned & selfaddr & hsize)].
  change TrampSysStmt2SAU.READ_DEPTH_A with 4144 in deep.
  pose proof call as [(_ & _ & _ & _ & _ & system & _ & _ & floor & valid & _) (_ & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & stack & room). change (ATOP+4096<=lo) in floor.
  change (lo<=top-D) in room. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  destruct (Start.facts resv D T L R m st d lb lib fk ra sp tp fc lo B call) as (_ & env & thread & shbase & errcell & _).
  destruct env as (epos & ebound & ealign & eapp & _). assert (positive:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  fold base cap in above,fits,below,place,width,cursor,apart. fold top in geo,fp,stack.
  assert (entry:W.gld_entry_preAU (wz p) sp p ag m R lo).
  { unfold W.gld_entry_preAU. rewrite unsigned_lit by lia.
    repeat first [assumption|split;[solve [assumption|reflexivity|left;unfold q,top in *;lia]|]]. }
  eapply evtF_cut;[eapply W.gz_load_entry_walkAU;exact entry|].
  intros mid (j & mb & -> & saved & zero & stores & inv & stk & wm).
  assert (errb:rw_cells psegsAUS mb E [C4 (wz er)]).
  { eapply rw_cells_transport;[exact errcell|exact stores|exact wm|]. cbn [disjoint_from cells_size csize];unfold top in *;intuition lia. }
  assert (mu:munch [(q,top);(p+76,p+76+4);TrampSysStmt.errno_ivl tp] m mb).
  { eapply munch_weaken;[|exact stores]. intros x off;cbn [outside] in *;unfold q,top in *;intuition lia. }
  destruct (Fields.keep resv D T L R m mb st d lb lib fk ra sp tp fc lo B q p (p+76) 4 self base old er
      ltac:(lia) call pin ltac:(unfold q;lia) owned selfaddr hsize start end_ ltac:(lia) ltac:(lia) ltac:(lia)
      above ltac:(lia) apart block data shadow place mu wm inv ltac:(rewrite thread;exact errb))
    as (callb & pinb & keepb & blockb & datab & shadowb & fieldsb).
  unfold er in callb;rewrite GzipAvailOuterAU.state_same in callb.
  assert (countb:rw_cells psegsAUS mb p [C4 (wz have)]) by
    (eapply fieldsb;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact count0]).
  assert (fdb:rw_cells psegsAUS mb (p+28) [C4 (wz fd)]) by
    (eapply fieldsb;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact descriptor]).
  destruct (Start.facts resv D T L R mb st d lb lib fk ra sp tp fc lo B callb)
    as (_ & (_ & _ & _ & _ & eshadow & efp & esfp) & _).
  destruct (Loop.count_field R p mb ltac:(lia) blockb cover) as (sh & aligned & hreg & hfp & hsfp).
  match type of saved with rw_cells _ _ _ ?cs=>assert (ready:GzipCopyLoadSetupAU.pre p E er p have mb R top lo cs) end.
  { unfold GzipCopyLoadSetupAU.pre. repeat first [assumption|split;[solve [assumption|lia]|]].
    split;[exact (conj saved (conj stk (conj inv (conj geo fp))))|].
    repeat first [assumption|split;[solve [assumption|left;lia|right;lia]|]]. }
  eapply evtF_cut;[eapply F_errno_location.errno_location_spec;exact (proj1 fp)|]. intros mid ->.
  replace (wz (bv_unsigned tp+ -164)) with (wz E) by (rewrite thread;reflexivity).
  replace (ret_pc _) with (wz (AddrAUS.f_gz_load+120)) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_mono;[eapply GzipCopyLoadSetupAU.run;[exact ready|lia]|].
  intros final (c0 & c1 & c2 & mx & -> & frame & errx & countx & set & validx & stkx & wmx).
  assert (mu2:munch [(q,top);(p,p+4);TrampSysStmt.errno_ivl tp] mb mx).
  { eapply munch_weaken;[|exact set]. intros x off;unfold TrampSysStmt.errno_ivl in off;rewrite thread in off.
    cbn [outside] in *;unfold E,q,top in *;intuition lia. }
  destruct (Fields.keep resv D T L R mb mx st d lb lib fk ra sp tp fc lo B q p p 4 self base old 0
      ltac:(lia) callb pinb ltac:(unfold q;lia) owned selfaddr hsize start end_ ltac:(lia) ltac:(lia) ltac:(lia)
      above ltac:(lia) apart blockb datab shadowb place mu2 wmx validx ltac:(rewrite thread;exact errx))
    as (callx & pinx & keepx & blockx & datax & shadowx & fieldsx).
  exists mx. split.
  - unfold Loop.head. do 17 eexists. split.
    + rewrite Z.sub_0_r,Z.add_0_r;reflexivity.
    + unfold Loop.ready;rewrite GzipAvailBytes.empty. split;[exact callx|]. split;[exact pinx|]. split;[auto|].
      split;[exact datax|]. split;[exact shadowx|]. split;[exact blockx|].
      split;[eapply fieldsx;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact fdb]|].
      split;[exact countx|]. split;[exact frame|]. split;[cbn;lia|]. split;[lia|]. exact (conj (munch_refl _ _) (wmono_refl _ _)).
  - split;[eapply fieldsx;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact zero]|]. split;[auto|]. split.
    + eapply munch_trans;[eapply munch_weaken;[|exact mu]|eapply munch_weaken;[|exact mu2]].
      all:intros x off;cbn [outside] in *;intuition lia.
    + eapply wmono_trans;eassumption.
Qed.
End Entry.
