(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLoadWalkPfAU GzipCopyLoadEntryAU
  GzipCopyLoadTurnsAU GzipAvailStartAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLoadWalkPfAU. Module Loop:=GzipCopyLoadTurnsAU. Module F:=GzipAvailFrameAU.
Module C:=GzCallInstSAU. Module Start:=GzipAvailStartAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation E:=Start.E. Local Notation depth:=TrampSysStmt2SAU.READ_DEPTH_A.
Definition registers ra (sp:word) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc m lo ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    W.gld_ret_postAU ra gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 f fc m (bv_unsigned sp) lo ms.
Definition nonpositive p base cap (sp:word) gp tp f fc m r ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gld_loop_msAU (AddrAUS.f_gz_load+292) p p E base (wz cap) (wz (AddrAUS.f_gz_load+292)) gp tp t0 t1 t2
      (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f fc m (bv_unsigned sp).
Definition writes low top tp p base cap := (p,p+4)::(p+76,p+80)::F.writes low top tp base cap.
Section Reads.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p fd ag ef have obj (old:list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc r got sy er :
  let top:=bv_unsigned sp in let q:=top-128 in let base:=ab3_addr obj in let cap:=count old in
  let updated:=GzipAvailBytes.replace_bytes old 0 got in
  Loop.area D R lib lo p fd 0 obj old sp -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  gz_blkA m p -> rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+28) [C4 (wz fd)] ->
  rw_cells psegsAUS m (p+76) [C4 (wz ag)] -> rw_cells psegsAUS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAUS m base [CB (length old) old] -> shz psegsAUS m base cap ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) fd cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) ->
  evtF psegsAUS R (fun last=>exists mx,
    (if r<=?0 then nonpositive p base cap sp gp tp f fc mx r last
      else registers ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mx lo last) /\
    F.pre resv D T L R mx st (F.state d sy er) lb lib fk ra sp tp fc lo B /\ weak mx tp /\ (strong m tp->strong mx tp) /\
    gz_blkA mx p /\ rw_cells psegsAUS mx p [C4 (wz (count got))] /\ rw_cells psegsAUS mx (p+28) [C4 (wz fd)] /\
    rw_cells psegsAUS mx (p+76) [C4 (wz 0)] /\ rw_cells psegsAUS mx (p+88) [C4 (wz ef)] /\
    rw_cells psegsAUS mx q (W.gld_spillAU p p++W.gld_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    rw_cells psegsAUS mx base [CB (length old) updated] /\ shz psegsAUS mx base cap /\
    count got<=cap /\ -1<=r /\ 0<=er<2^31 /\ (0<r->count got=cap) /\
    munch (writes (q-depth) top tp p base cap) m mx /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz base) (wz cap) (wz p) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS)).
Proof.
  intros top q base cap updated area pre pin block have0 file again eof content shadow model.
  pose proof pre as [(_ & _ & _ & _ & _ & system & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (file_state & _ & space).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ file_state) as well.
  eapply evtF_cut;[eapply GzipCopyLoadEntryAU.run;first [exact area|eassumption]|].
  intros first (m1 & head & cleared & keep & mu & wm).
  pose proof (Loop.from_empty resv D T L R st d lb lib fk lo B p fd 0 E obj old ra sp gp tp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      f fc m1 _ 0 first area head well) as run. rewrite Z.sub_0_r in run. rewrite model in run.
  eapply evtF_mono;[exact run|].
  intros last (mx & i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & shape & ready & neg & full).
  destruct ready as (after & pinned & strong_ & bytes & clean & blk & fd1 & count1 & saved & used & err & reads & wmx).
  rewrite Z.sub_0_r in used,full,reads. rewrite Z.add_0_r in reads.
  exists mx. split.
  - destruct (r<=?0) eqn:stopped.
    + unfold nonpositive. do 14 eexists. rewrite Z.add_0_r,Z.sub_0_r in shape;exact shape.
    + unfold registers. do 14 eexists. exact shape.
  - destruct area as [listed above fit below app size cursor start end_ apart fd32 cover fp geo deep self].
    fold base cap in above,fit,below,app,size,cursor,apart. change depth with 4144 in deep. change (ATOP+4096<=lo) in floor.
    change (lo<=top-D) in space. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
    assert (fixed:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi)
      by (split;apply Z.leb_le;reflexivity).
    assert (written:munch (writes (q-depth) top tp p base cap) m mx).
    { eapply munch_trans;[eapply munch_weaken;[|exact mu]|eapply munch_weaken;[|exact reads]].
      all:intros x off;unfold writes,F.writes,q in *;cbn [outside] in *;change depth with 4144 in *;intuition lia. }
    pose proof (wmono_trans _ _ _ _ wm wmx) as mono.
    assert (agx:rw_cells psegsAUS mx (p+76) [C4 (wz 0)]).
    { eapply rw_cells_transport;[exact cleared|exact reads|exact wmx|].
      unfold F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from cells_size csize];change depth with 4144;unfold top in *;intuition lia. }
    assert (efx:rw_cells psegsAUS mx (p+88) [C4 (wz ef)]).
    { eapply rw_cells_transport;[exact eof|exact written|exact mono|].
      unfold writes,F.writes,TrampSysStmt.errno_ivl,q;rewrite thread;cbn [disjoint_from cells_size csize];change depth with 4144;intuition lia. }
    exact (conj after (conj pinned (conj (fun held=>strong_ (keep held)) (conj blk (conj count1 (conj fd1 (conj agx (conj efx
      (conj saved (conj bytes (conj clean (conj used (conj neg (conj err (conj full (conj written mono)))))))))))))))).
Qed.
End Reads.
