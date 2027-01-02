(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzCallInstSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadHeadAU GzipAvailFrameAU GzipBulkReadEntryAU GzipBulkReadSetupAU GzipBulkReadFrameAU GzipBulkReadStackAU GzipReadFrameAU
  GzRdOpsNrPfAU GzipReadBufferLoopFrameAU GzipReadBufferLoopEndAU GzWriteIdlePfAU.
Import ListNotations. Local Open Scope Z_scope.
Module Head:=GzipBulkReadHeadAU. Module F:=GzipAvailFrameAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadBufferLoopEndAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Module C:=GzCallInstSAU. Module Stack:=GzipReadFrameAU. Module Native:=GzipBulkReadEntryAU.
Module Reg:=GzipBulkReadFrameAU. Local Notation AI:=AInstanceFSAU.AI_SA.

Lemma facts {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  Stack.grd_fr_preA sp m R lo /\ shbase_ok img m /\ gz_fpA R p /\ gz_blkA m p /\
  0<p /\ p+248<2^47 /\ p+248<=lo /\ gz_s64 (gz_skip g) /\ rw_cells img m (p+112) [C8 (wz (gz_skip g))].
Proof.
  intros deep pre held. destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep pre held)
    as (lower & upper & floor & space & _). assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  pose proof (proj1 (proj1 held)) as represented. pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g lb lib (proj2 held)) as all.
  destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok l resv)
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI)
    C.gzc_rt_shbase_lawA D T 240 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) pre represented all)
    as (valid & stack & geo & foot & _ & [null|[shadow area]] & _);[lia|].
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  pose proof (GzipReadBufferLoopEndAU.field m p _ 112%nat (C8 (wz (gz_skip g))) cells eq_refl) as skipcell.
  pose proof pre as [(_ & _ & _ & _ & sp_bound & _) (_ & _ & _ & _ & B_bound & _)].
  split;[exact (conj valid (conj stack (conj geo foot)))|]. do 3 (split;[assumption|]). do 3 (split;[lia|]).
  split;[unfold gz_ranges in ranges;tauto|exact skipcell].
Qed.

Lemma count_cell m addr prefix pad saved :
  rw_cells img m addr (prefix++CB 4 pad::saved) -> exists old,rw_cells img m addr (prefix++C4 old::saved).
Proof.
  intro cells. destruct (proj1 (Startup_kit.rw_cells_app img m addr prefix _) cells) as [front tail].
  change (rw_cells img m (addr+Z.of_nat (cells_size prefix)) ([CB 4 pad]++saved)) in tail.
  destruct (proj1 (Startup_kit.rw_cells_app img m _ [CB 4 pad] _) tail) as [cell rest].
  destruct (GzqLocalsP.rw_cells_CB4_C4 img _ _ _ cell) as [old typed]. exists old.
  apply (proj2 (Startup_kit.rw_cells_app img m addr prefix _));split;[exact front|].
  apply (proj2 (Startup_kit.rw_cells_app img m _ [C4 old] _));exact (conj typed rest).
Qed.

Lemma branch {rc:runConstT} resv D T L R m st d lb lib fk lo B p g base n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q :
  let top:=bv_unsigned sp in let sk:=gz_skip g in let saved:=Stack.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> 0<=sk -> bv_unsigned a0=p -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  (forall pad mid b1,Stack.grd_midA mid R top lo (CB 136 pad::saved) ->
    munch [(lo,top)] m mid -> wmono img m mid -> F.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> hand mid d lib p g ->
    evtF img R Q (MS (mkR ra (wz (top-240)) gp tp t0 t1 t2 (wz p) s1 (wz (if sk=?0 then sk else p)) b1 (wz n)
      a3 a4 a5 a6 a7 (wz 0) (wz n) s4 s5 s6 (wz SHB) s8 s9 s10 (wz base) t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gz_read+Native.branch sk)) fc None mid (seg_rom img))) ->
  evtF img R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros top sk saved deep width pending addr pre pinned held next.
  destruct (facts resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep pre held) as [frame _].
  pose proof frame as (_ & _ & geo & area). pose proof (Stack.word_of_unsignedL a0 p addr) as literal;subst a0.
  eapply evtF_cut;[eapply Native.save;exact frame|]. intros cut (pad & mid & -> & changed & cells & valid & stack & wm).
  assert (writes:munch [(lo,top)] m mid).
  { eapply munch_weaken;[|exact changed]. intros a out. destruct geo as (room & _). cbn [outside] in *;unfold top in *;intuition lia. }
  destruct (GzipBulkReadStackAU.run resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g deep pre pinned held writes wm valid)
    as (_ & parent & pin1 & hand1).
  destruct (facts resv D T L R mid st d lb lib fk ra sp tp fc lo B p g deep parent hand1) as (_ & shadow & hfp & block & low & high & floor & skrange & skipcell).
  assert (skfit:0<=sk<2^63) by (unfold gz_s64,sk in *;lia).
  eapply evtF_cut;[exact (Native.choose p n sk top lo R mid ra gp tp t0 t1 t2 s0 s1 (wz base) a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc width skfit ltac:(lia) block hfp geo area shadow skipcell)|].
  intros cut (b1 & ->). eapply next;[exact (conj cells (conj stack (conj valid (conj geo area))))|exact writes|exact wm|exact parent|exact pin1|exact hand1].
Qed.

Theorem clear {rc:runConstT} resv D T L R m st d lb lib fk lo B p g base n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  4368<=D -> 0<n<=32768 -> gz_skip g=0 -> bv_unsigned a0=p ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  (base+n<=lo \/ bv_unsigned sp<=base) -> rw_cells img m base [CB (Z.to_nat n) junk] ->
  (forall mid ms, Head.at_head R mid lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
    F.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> hand mid d lib p g -> rw_cells img mid base [CB (Z.to_nat n) junk] ->
    F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf base n a) lo m st d mid lib fc B R ->
    evtF img R Q ms) ->
  evtF img R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros deep width skip addr pre pinned held away dst next.
  eapply (branch resv D T L R m st d lb lib fk lo B p g base n);[exact deep|exact width|lia|exact addr|exact pre|exact pinned|exact held|].
  intros pad first b1 saved changed wm parent pin1 hand1. rewrite skip. cbn [Native.branch Z.eqb].
  destruct (facts resv D T L R first st d lb lib fk ra sp tp fc lo B p g deep parent hand1) as (_ & _ & hfp & block & low & high & floor & _).
  eapply evtF_cut;[eapply GzipBulkReadSetupAU.start;[lia|exact high|exact (proj1 block)|exact width|exact saved]|].
  intros cut (mid & i0 & i1 & i2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & j1 & j2 & -> & fixed & changed2 & wm2 & valid & stack).
  set (top:=bv_unsigned sp) in *. set (q:=top-240) in *.
  pose proof saved as (_ & _ & _ & geo & area).
  assert (writes:munch [(lo,top)] m mid).
  { eapply munch_trans;[exact changed|]. eapply munch_weaken;[|exact changed2]. intros a out.
    destruct geo as (space & _). cbn [outside] in *;unfold q in *;intuition lia. }
  assert (mono:wmono img m mid) by (eapply wmono_trans;[exact wm|exact wm2]).
  destruct (GzipBulkReadStackAU.run resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g deep pre pinned held writes mono valid)
    as (effect & parent2 & pin2 & hand2).
  assert (dst2:rw_cells img mid base [CB (Z.to_nat n) junk]).
  { eapply rw_cells_transport;[exact dst|exact writes|exact mono|].
    cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by lia. fold top in away;intuition lia. }
  eapply next;[|exact parent2|exact pin2|exact hand2|exact dst2|exact (effect _)].
  pose proof (facts resv D T L R mid st d lb lib fk ra sp tp fc lo B p g deep parent2 hand2) as (_ & _ & _ & block2 & _).
  change (rw_cells img mid q ((Reg.fixed p++[CB 4 j1])++CB 4 j2::Stack.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) in fixed.
  destruct (count_cell mid q _ _ _ fixed) as [old complete].
  exists j1,old,ra,i0,i1,i2,c0,c1,c2,c3,c4,c5,c6,c7,s10,t3,t4,t5,t6,fr.
  split;[reflexivity|]. split;[exact (conj complete (conj stack (conj valid (conj geo area))))|exact (conj block2 (conj hfp floor))].
Qed.
