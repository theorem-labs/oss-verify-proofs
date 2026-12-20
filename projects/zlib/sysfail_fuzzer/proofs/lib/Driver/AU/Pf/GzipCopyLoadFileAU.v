(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLoadWalkPfAU GzipCopyLoadRunAU GzipCopyLoadStopAU GzipCopyLoadCellsAU
  GzipCopyLoadTurnsAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLoadWalkPfAU. Module Run:=GzipCopyLoadRunAU. Module Stop:=GzipCopyLoadStopAU.
Module Loop:=GzipCopyLoadTurnsAU. Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count bs:=(Z.of_nat (length bs)).
Definition writes top tp p base cap:=(p+88,p+92)::Run.writes (top-4272) top tp p base cap.

Section File.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p fd ag ef have obj (old:list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc r got sy er :
  let top:=bv_unsigned sp in let base:=ab3_addr obj in let cap:=count old in
  let after:=F.state d sy er in let agx:=if Stop.retry r er then 1 else 0 in let efx:=if r=?0 then 1 else ef in
  Loop.area D R lib lo p fd 0 obj old sp -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  gz_blkA m p -> rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+28) [C4 (wz fd)] ->
  rw_cells psegsAUS m (p+76) [C4 (wz ag)] -> rw_cells psegsAUS m (p+88) [C4 (wz ef)] -> rw_cells psegsAUS m (p+8) [C8 (wz base)] ->
  rw_cells psegsAUS m base [CB (length old) old] -> shz psegsAUS m base cap ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) fd cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) ->
  evtF psegsAUS R (fun last=>exists mx spare,
    (if Stop.reported r er got then Stop.diagnostic p base cap sp gp tp f fc mx er last else
        Run.registers ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mx lo last) /\
    F.pre resv D T L R mx st after lb lib fk ra sp tp fc lo B /\ pin mx tp /\ gz_blkA mx p /\
    rw_cells psegsAUS mx p [C4 (wz (count got))] /\ rw_cells psegsAUS mx (p+8) [C8 (wz base)] /\
    rw_cells psegsAUS mx (p+76) [C4 (wz agx)] /\ rw_cells psegsAUS mx (p+88) [C4 (wz efx)] /\
    rw_cells psegsAUS mx base [CB (length got) (map (Z_to_bv 8) got)] /\
    rw_cells psegsAUS mx (base+count got) [CB (Z.to_nat (cap-count got)) spare] /\
    shz psegsAUS mx base cap /\ count got<=cap /\ -1<=r /\ 0<=er<2^31 /\
    (Stop.reported r er got=true -> rw_cells psegsAUS mx (top-128)
       (W.gld_spillAU p p++W.gld_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) /\
    munch (writes top tp p base cap) m mx /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz base) (wz cap) (wz p) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS)).
Proof.
  intros top base cap after agx efx area pre held block count0 fd0 retry eof next raw shadow model.
  eapply evtF_cut;[eapply Run.run;first [exact area|exact (proj1 held)|eassumption]|].
  intros mid (mi & shape & calli & pini & keep & blki & counti & fdi & retryi & eofi & saved & content & shi & used & neg & err & _ & reads & wmi).
  eapply evtF_mono;[eapply Stop.run;first [exact area|eassumption]|].
  intros last (mx & route & retryx & eofx & framex & flag & wm & inv).
  destruct area as [member above fits below app width cursor hstart hend apart fd32 cover fp geo deep (self & listed & addr & extent)].
  fold base cap in above,fits,below,app,width,cursor,apart. change TrampSysStmt2SAU.READ_DEPTH_A with 4144 in deep.
  pose proof pre as [(_ & _ & _ & _ & _ & sys0 & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space). change (ATOP+4096<=lo) in floor.
  change (lo<=top-D) in space. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (fixed:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi)
    by (split;apply Z.leb_le;reflexivity).
  assert (a:Stop.address p r er=p+76 \/ Stop.address p r er=p+88) by (unfold Stop.address;destruct (Stop.retry r er);auto).
  pose proof calli as [(_ & _ & _ & _ & _ & _ & erk & _) _].
  assert (erx:rw_cells psegsAUS mx (C.gzc_errno_addrA tp) [C4 (wz er)]).
  { eapply rw_cells_transport;[exact (proj1 erk)|exact flag|exact wm|]. rewrite thread.
    change ((errno_addr (wz C.gzc_RATPA)+4<=Stop.address p r er \/ Stop.address p r er+4<=errno_addr (wz C.gzc_RATPA)) /\ True);intuition lia. }
  set (updated:=GzipAvailBytes.replace_bytes old 0 got) in *.
  assert (ulen:length updated=length old) by (unfold updated;apply GzipAvailBytes.size;unfold cap in used;lia).
  pose proof (GzipCopyLoadCellsAU.keep resv D T L R mi mx st after lb lib fk ra sp tp fc lo B top p (Stop.address p r er) 4 self base updated er) as carry.
  cbv zeta in carry;rewrite ulen in carry.
  destruct (carry ltac:(lia) calli pini ltac:(lia) listed addr extent hstart hend ltac:(intuition lia) ltac:(lia) ltac:(intuition lia)
      above ltac:(lia) apart blki content shi app ltac:(eapply munch_weaken;[|exact flag];intros x off;cbn [outside] in *;tauto)
      wm inv erx) as (callx & pinx & keepx & blkx & bytesx & shx & fields).
  assert (countx:rw_cells psegsAUS mx p [C4 (wz (count got))]) by (eapply fields;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];intuition lia|exact counti]).
  assert (write:munch (writes top tp p base cap) m mx).
  { eapply munch_trans;[eapply munch_weaken;[|exact reads]|eapply munch_weaken;[|exact flag]].
    all:intros x off;unfold writes,Run.writes,F.writes in *;cbn [outside] in *;change TrampSysStmt2SAU.READ_DEPTH_A with 4144 in *;unfold top in *;intuition lia. }
  pose proof (wmono_trans _ _ _ _ wmi wm) as total.
  assert (nextx:rw_cells psegsAUS mx (p+8) [C8 (wz base)]).
  { eapply rw_cells_transport;[exact next|exact write|exact total|].
    unfold writes,Run.writes,F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from cells_size csize];intuition lia. }
  assert (full:rw_cells psegsAUS mx base [CB (length updated) updated]) by (rewrite ulen;exact bytesx).
  destruct (GzipAvailTransferAU.parts mx base updated (length got) ltac:(unfold cap in used;lia) full) as (prefix & suffix).
  assert (start:firstn (length got) updated=map (Z_to_bv 8) got).
  { change (firstn (length got) (map (Z_to_bv 8) got++skipn (length got) old)=map (Z_to_bv 8) got).
    rewrite firstn_app,length_map,Nat.sub_diag. rewrite firstn_all2 by (rewrite length_map;lia).
    cbn [firstn];apply app_nil_r. }
  rewrite start in prefix. rewrite ulen in suffix;replace (length old-length got)%nat with (Z.to_nat (cap-count got)) in suffix by (unfold cap;lia).
  exists mx,(skipn (length got) updated);split;[exact route|].
  exact (conj callx (conj (keepx (keep held)) (conj blkx (conj countx (conj nextx (conj retryx (conj eofx (conj prefix (conj suffix
       (conj shx (conj used (conj neg (conj err (conj framex (conj write total))))))))))))))).
Qed.
End File.
