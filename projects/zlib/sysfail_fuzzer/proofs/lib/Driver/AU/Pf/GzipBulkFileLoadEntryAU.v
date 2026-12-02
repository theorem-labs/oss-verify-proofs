(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt Pf.GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLoadWalkPfAU GzipAvailStartAU GzipBulkFileCellsAU
  GzipBulkFileTurnsAU GzipAvailFrameAU GzipAvailOuterAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLoadWalkPfAU. Module Loop:=GzipBulkFileTurnsAU. Module F:=GzipAvailFrameAU.
Module C:=GzCallInstSAU. Module Start:=GzipAvailStartAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation E:=Start.E.
Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p fd ag offset self (old:list byte)
    parent sp link gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc :
  let top:=bv_unsigned sp in let inner:=top-240 in let q:=inner-128 in let H:=top-108 in
  let base:=AddrAUS.d_sc_io+offset in let cap:=count old in let sy:=DslZlibS.zt_sys (DState.d_t d) in
  Loop.area D R lo p fd 0 offset old sp -> In self lib -> ab3_addr self=p -> 248<=ab3_size self ->
  F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> weak m tp ->
  gz_blkA m p -> rw_cells psegsAUS m (p+28) [C4 (wz fd)] -> rw_cells psegsAUS m (p+76) [C4 (wz ag)] ->
  rw_cells psegsAUS m base [CB (length old) old] -> shz psegsAUS m base cap ->
  evtF psegsAUS R (fun final=>exists mx,
    Loop.head resv D T L R st d lb lib fk lo B p fd 0 E offset old parent sp gp tp link
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mx [] sy 0 final /\
    rw_cells psegsAUS mx (p+76) [C4 (wz 0)] /\ (strong m tp->strong mx tp) /\
    munch [(q,inner);(H,H+4);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mx /\ wmono psegsAUS m mx)
    (MS (mkR link (wz inner) gp tp t0 t1 t2 s0 s1 (wz p) (wz base) (wz cap) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS)).
Proof.
  intros top inner q H base cap sy area member selfaddr size call pin blk descriptor retry data clean.
  destruct area as [from span app width cursor first last apart fd32 cover fp geo deep hfp hsfp].
  pose proof call as [(_ & _ & _ & _ & limit & system & _ & _ & floor & valid & _) (_ & _ & _ & _ & bound & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & parent_stack & space).
  change (lo<=top-D) in space. change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
  change TrampSysStmt2SAU.READ_DEPTH_A with 4144 in deep. fold top inner in fp,geo.
  assert (inner64:bv_unsigned (wz inner)=inner) by (apply unsigned_lit;unfold inner,top in *;lia).
  destruct (Start.facts resv D T L R m st d lb lib fk parent sp tp fc lo B call)
    as (_ & (epos & ebound & ealign & eapp & _ & efp & esf) & thread & shbase & errcell & _).
  assert (fixed:0<AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32768<=E /\ E+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=ATOP_MIN)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  fold base cap in app,width,apart. set (er:=DslZlibS.zt_errno (DState.d_t d)) in *.
  assert (stack:stk psegsAUS m lo inner) by (apply (proj1 (stk_split _ _ lo inner top parent_stack ltac:(unfold inner;lia)))).
  assert (entry:W.gld_entry_preAU (wz p) (wz inner) p ag m R lo).
  { unfold W.gld_entry_preAU. rewrite inner64,unsigned_lit by lia.
    repeat first [assumption|split;[solve [assumption|reflexivity|left;unfold q,inner,top in *;lia]|]]. }
  eapply evtF_cut;[eapply W.gz_load_entry_walkAU;exact entry|].
  intros mid (j & mb & -> & saved & zero & stores & inv & stk & wm). rewrite inner64 in saved,stk,stores |- *.
  assert (errb:rw_cells psegsAUS mb E [C4 (wz er)]).
  { eapply rw_cells_transport;[exact errcell|exact stores|exact wm|]. cbn [disjoint_from cells_size csize];unfold inner,top in *;intuition lia. }
  assert (mu:munch [(q,top);(p+76,p+76+4);TrampSysStmt.errno_ivl tp] m mb).
  { eapply munch_weaken;[|exact stores]. intros x off;cbn [outside] in *;unfold q,inner,top in *;intuition lia. }
  destruct (GzipBulkFileCellsAU.keep resv D T L R m mb st d lb lib fk parent sp tp fc lo B q p (p+76) 4 self base old er
      ltac:(lia) call pin ltac:(unfold q,inner;lia) member selfaddr size first last ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(unfold base;lia) ltac:(unfold base,E in *;lia) ltac:(unfold base,E in *;lia) apart blk data clean app mu wm inv ltac:(rewrite thread;exact errb))
    as (callb & pinb & keepb & blockb & datab & shadowb & fieldsb).
  unfold er in callb;rewrite GzipAvailOuterAU.state_same in callb.
  destruct (Start.facts resv D T L R mb st d lb lib fk parent sp tp fc lo B callb)
    as (_ & (_ & _ & _ & _ & eshadow & _) & _).
  destruct (Loop.count_shadow resv D T L R st d lb lib fk lo B parent sp tp fc sy er mb
    ltac:(change TrampSysStmt2SAU.READ_DEPTH_A with 4144;lia) ltac:(unfold sy,er;rewrite GzipAvailOuterAU.state_same;exact callb)) as (hshadow & halign & hreg).
  assert (count_stack:Frame.stk psegsAUS mb lo (H+4)).
  { pose proof callb as [(_ & _ & _ & _ & _ & sysb & _) _]. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysb) as (_ & stkb & _).
    exact (proj1 (stk_split _ _ lo (H+4) top stkb ltac:(unfold H;lia))). }
  destruct (stk_carve _ _ lo (H+4) 4 count_stack ltac:(unfold H;cbn;lia)) as (_ & initial & raw).
  change (rw_cells psegsAUS mb (H+4-4) [CB 4 initial]) in raw. replace (H+4-4) with H in raw by ring.
  destruct (GzqLocalsP.rw_cells_CB4_C4 psegsAUS _ _ _ raw) as (hword & hw).
  match type of saved with rw_cells _ _ _ ?cs=>assert (ready:W.gld_errno_ret_preAU p E er H (bv_unsigned hword) mb R inner lo cs) end.
  { unfold W.gld_errno_ret_preAU. rewrite Z_to_bv_bv_unsigned. repeat first [assumption|split;[solve [assumption|lia]|]].
    split;[exact (conj saved (conj stk (conj inv (conj geo fp))))|].
    repeat first [assumption|split;[solve [assumption|left;unfold H,inner,top;lia|right;unfold H,inner,top;lia]|]]. }
  eapply evtF_cut;[eapply F_errno_location.errno_location_spec;exact (proj1 fp)|]. intros mid ->.
  replace (wz (bv_unsigned tp+ -164)) with (wz E) by (rewrite thread;reflexivity).
  replace (ret_pc _) with (wz (AddrAUS.f_gz_load+120)) by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_mono;[eapply W.gz_load_errno_ret_walkAU;[exact ready|unfold base;lia]|].
  intros final (c0 & c1 & c2 & mx & -> & frame & errx & countx & set & validx & stkx & wmx).
  assert (precise:munch [(q,inner);(H,H+4);(p+76,p+80);TrampSysStmt.errno_ivl tp] m mx).
  { eapply munch_trans;[eapply munch_weaken;[|exact stores]|eapply munch_weaken;[|exact set]].
    all:intros x off;unfold TrampSysStmt.errno_ivl in off;rewrite thread in off;cbn [outside] in *;unfold E,q,H,inner in *;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wm wmx) as mono.
  assert (wide:munch [(q,top);(p+76,p+76+4);TrampSysStmt.errno_ivl tp] m mx).
  { eapply munch_weaken;[|exact precise]. intros x out;cbn [outside] in *;unfold inner,q,H,top in *;intuition lia. }
  destruct (GzipBulkFileCellsAU.keep resv D T L R m mx st d lb lib fk parent sp tp fc lo B q p (p+76) 4 self base old 0
      ltac:(lia) call pin ltac:(unfold q,inner;lia) member selfaddr size first last ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(unfold base;lia) ltac:(unfold base,E in *;lia) ltac:(unfold base,E in *;lia) apart blk data clean app wide mono validx ltac:(rewrite thread;exact errx))
    as (callx & pinx & keepx & blockx & datax & shadowx & fieldsx).
  exists mx. split.
  - unfold Loop.head. do 17 eexists. split;[rewrite Z.sub_0_r,Z.add_0_r;reflexivity|].
    unfold Loop.ready;rewrite GzipAvailBytes.empty. split;[exact callx|]. split;[exact pinx|]. split;[auto|].
    split;[exact datax|]. split;[exact shadowx|]. split;[exact blockx|].
    split;[eapply fieldsx;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact descriptor]|].
    split;[exact countx|]. split;[exact frame|]. split;[cbn;lia|]. split;[lia|]. exact (conj (munch_refl _ _) (wmono_refl _ _)).
  - split;[eapply rw_cells_transport;[exact zero|exact set|exact wmx|cbn [disjoint_from cells_size csize];unfold H,inner,top;intuition lia]|].
    exact (conj keepx (conj precise mono)).
Qed.
End Entry.
