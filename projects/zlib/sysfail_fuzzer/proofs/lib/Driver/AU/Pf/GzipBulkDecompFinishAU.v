(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkDecompReturnAU GzipBulkDecompOutputAU GzipBulkDecompEffectAU
 GzipBulkProgressAU GzipBulkProgressJoinAU GzipBulkReadStackAU GzipReadHaveStartAU GzipAvailStartAU GzipReadFrameAU GzipDecompUserAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module U:=GzipDecompUserAU. Module Output:=GzipBulkDecompOutputAU.
Module Join:=GzipBulkProgressJoinAU. Module Effect:=GzipBulkDecompEffectAU. Module Walk:=GzipBulkDecompReturnAU.
Module P:=GzipBulkProgressAU. Module Reg:=GzipBulkReadFrameAU. Module Slots:=GzipReadHaveStartAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation k bs:=(Z.of_nat (length bs)).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib). Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Definition writes p (sp:word):=[(p,p+4);(bv_unsigned sp-108,bv_unsigned sp-104);(p+16,p+24);(p+92,p+96)].
Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p h dst got remain bytes code
   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc junk old :
  let top:=bv_unsigned sp in let q:=top-240 in let regs:=GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  U.Run.returned m (tab d lib) p dst remain bytes h -> gz_in_heapA (tab d lib) h lib ->
  0<remain<=32768 -> k bytes<=remain -> 0<dst -> dst+k bytes<2^64 -> (code=0 \/ code= -1) ->
  GzipReadFileHandleA.room (gz_set_have 0 h) (k bytes) -> rw_cells img m q (Slots.saved p junk old regs) ->
  evtF img R (Join.outcome resv D T L R m st d lb lib fk lo B p (gz_set_have 0 h) dst got remain (k bytes) code
     ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (writes p sp))
    (MS (Reg.registers link (wz q) gp tp t0 t1 t2 p got remain (wz code) a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_read+828)) fc None m (seg_rom img)).
Proof.
  intros top q regs depth pre pinned returned owned width fits nonnull ceiling codeok room slots.
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _ & _ & floor & valid & _) (_ & align & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & ground). change (ATOP+4096<=lo) in floor.
  destruct (Output.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h dst remain bytes heap returned) as (blk & fp & band & count).
  destruct (proj1 (GzipAvailStartAU.facts resv D T L R m st d lb lib fk ra sp tp fc lo B pre) 240 top ltac:(lia)
    ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & area).
  assert (stack0:stk img m lo q) by (eapply (proj1 (stk_split _ _ lo q top stack ltac:(unfold q,top in *;lia)))).
  pose proof (proj1 (proj1 (proj2 returned))) as read.
  eapply evtF_cut.
  - exact (Walk.clear p (wz dst) got remain (k bytes) top lo R m link gp tp t0 t1 t2 (wz code) a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
       ltac:(lia) ltac:(lia) blk fp geo area count valid stack0).
  - intros at_spill (m1 & -> & zero & clear & mono1 & valid1 & stack1).
    pose proof (Output.cleared L R m m1 (ModelA.psa_m st) d lb lib fk p h dst remain bytes heap returned owned clear mono1 zero) as hand1.
    assert (envelope1:munch (Effect.writes p sp) m m1) by (eapply munch_weaken;[|exact clear];intros a away;cbn [Effect.writes outside] in *;intuition lia).
    destruct (Effect.restore resv D T L R m m1 st d lb lib fk ra sp tp fc lo B p h dst remain bytes depth pre pinned returned envelope1 mono1 valid1)
      as (post1 & pre1 & pin1).
    assert (slots1:rw_cells img m1 q (Slots.saved p junk old regs)).
    { eapply rw_cells_transport;[exact slots|exact clear|exact mono1|];cbn [disjoint_from];split;[right;unfold q,top in *;lia|exact I]. }
    eapply evtF_cut.
    + exact (Walk.spill p (wz dst) got remain (k bytes) old top lo R m1 link gp tp t0 t1 t2 (wz code) a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
         ltac:(lia) geo area (Slots.amount _ _ _ _ _ _ slots1) valid1 stack1).
    + intros at_progress (m2 & -> & count2 & spill & mono2 & valid2 & _).
      pose proof (Slots.store m1 m2 q p junk old (wz (k bytes)) regs slots1 spill mono2 count2) as slots2.
      assert (in_frame:munch [(lo,top)] m1 m2) by (eapply munch_weaken;[|exact spill];intros a away;cbn [outside] in *;unfold q,top in *;intuition lia).
      destruct (GzipBulkReadStackAU.run resv D T L R m1 m2 st d lb lib fk ra sp tp fc lo B p (gz_set_have 0 h)
        depth pre1 pin1 hand1 in_frame mono2 valid2) as (_ & pre2 & pin2 & hand2).
      eapply evtF_mono.
      * exact (P.run resv D T L R m2 st d lb lib fk lo B p (gz_set_have 0 h) dst got remain (k bytes) code junk ra sp gp tp
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link t0 t1 t2 (wz (k bytes)) a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
         depth pre2 pin2 hand2 read room ltac:(lia) width nonnull ceiling codeok slots2).
      * intros last (postF & preF & pinF & advanced & mono3 & reached).
        assert (merged:munch (writes p sp) m (ms_mem last)).
        { eapply munch_trans;[eapply munch_weaken;[|exact clear]|]. 1:intros a away;cbn [writes outside] in *;tauto.
          eapply munch_trans;eapply munch_weaken;[|exact spill| |exact advanced];intros a away;cbn [writes outside] in *;unfold q,top;intuition lia. }
        assert (envelope:munch (Effect.writes p sp) m (ms_mem last)) by
          (eapply munch_weaken;[|exact merged];intros a away;cbn [Effect.writes writes outside] in *;intuition lia).
        pose proof (wmono_trans _ _ _ _ mono1 (wmono_trans _ _ _ _ mono2 mono3)) as mono.
        pose proof preF as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) _].
        pose proof (proj1 (Effect.restore resv D T L R m (ms_mem last) st d lb lib fk ra sp tp fc lo B p h dst remain bytes
          depth pre pinned returned envelope mono inv)) as final.
        unfold Join.outcome;cbv zeta. exact (conj final (conj preF (conj pinF (conj merged (conj mono reached))))).
Qed.
