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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadHeadAU GzipAvailFrameAU GzipBulkReadStartAU GzipBulkReadSeekSiteAU GzipBulkReadEntryAU GzipBulkReadSetupAU GzipBulkReadFrameAU GzipBulkReadStackAU GzipReadFrameAU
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

Lemma resume {rc:runConstT} resv D T L R m st d lb lib fk lo B p g base n
  ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad :
  let top:=bv_unsigned sp in let q:=top-240 in let link:=wz (AddrAUS.f_gz_read+128) in
  let saved:=Stack.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  Stack.grd_midA m R top lo (CB 136 pad::saved) ->
  evtF img R (fun ms=>exists mf,Head.at_head R mf lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms /\
    munch [(lo,top)] m mf /\ wmono img m mf /\ mem_inv img mf)
    (MS (mkR link (wz q) gp tp t0 t1 t2 (wz p) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
      (wz 0) (wz n) s4 s5 s6 (wz SHB) s8 s9 s10 (wz base) t3 t4 t5 t6)
      fr link fc None m (seg_rom img)).
Proof.
  intros top q link saved deep width parent pinned held slots.
  destruct (GzipBulkReadStartAU.facts resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep parent held)
    as (_ & _ & hfp & block & low & high & above & _).
  pose proof slots as (_ & _ & _ & geo & cover).
  eapply evtF_cut;[eapply GzipBulkReadSeekSiteAU.success;exact cover|]. intros ms ->.
  eapply evtF_mono;[eapply GzipBulkReadSetupAU.start;[lia|exact high|exact (proj1 block)|exact width|exact slots]|].
  intros last (mf & i0 & i1 & i2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & j1 & j2 & -> & fixed & changed & mono & valid & stack).
  assert (writes:munch [(lo,top)] m mf).
  { eapply munch_weaken;[|exact changed]. destruct geo as (room & _). intros a gap;cbn [outside] in *;unfold top,q in *;intuition lia. }
  destruct (GzipBulkReadStackAU.run resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g deep parent pinned held writes mono valid)
    as (_ & pre2 & pin2 & held2).
  pose proof (GzipBulkReadStartAU.facts resv D T L R mf st d lb lib fk ra sp tp fc lo B p g deep pre2 held2) as (_ & _ & _ & block2 & _).
  change (rw_cells img mf q ((Reg.fixed p++[CB 4 j1])++CB 4 j2::saved)) in fixed.
  destruct (GzipBulkReadStartAU.count_cell mf q _ _ _ fixed) as [old complete].
  exists mf;split;[|exact (conj writes (conj mono valid))].
  exists j1,old,link,i0,i1,i2,c0,c1,c2,c3,c4,c5,c6,c7,s10,t3,t4,t5,t6,fr.
  exact (conj eq_refl (conj (conj complete (conj stack (conj valid (conj geo cover)))) (conj block2 (conj hfp above)))).
Qed.
