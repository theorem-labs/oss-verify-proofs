(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzRepsCA GzCallInstSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadHeadA GzipAvailFrameA GzipReadFileLoopEntryA GzipReadFrameA GzipReadEntryA GzipReadBufferedA GzipReadAtSkipBufferWalkA.
Import ListNotations. Local Open Scope Z_scope.
Module Head:=GzipBulkReadHeadA. Module F:=GzipAvailFrameA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Module Gr:=GzipReadFrameA.
Lemma enter {rc:runConstT} resv D T L R m st d lb lib fk lo B p g base n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  let top:=bv_unsigned sp in let saved:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> 0<gz_skip g -> bv_unsigned a0=p ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  (base+n<=lo \/ bv_unsigned sp<=base) -> rw_cells img m base [CB (Z.to_nat n) junk] ->
  (forall mid j b0 b1 b2, Gr.grd_st_preA p mid R top lo (Gr.grd_spill1A j p++saved) ->
    F.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> hand mid d lib p g -> rw_cells img mid base [CB (Z.to_nat n) junk] ->
    F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf base n a) lo m st d mid lib fc B R ->
    evtF img R Q (Gr.grd_ms1A (AddrAS.f_gz_read+260) p (wz base) (wz n) ra gp tp t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mid top)) ->
  evtF img R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros top saved depth width pending addr pre pinned held away dst next.
  destruct (GzipReadFileLoopEntryA.setup_stack_at resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk base
    ltac:(lia) width ltac:(lia) addr pre pinned held away dst) as (entry & recover).
  pose proof entry as (_ & _ & _ & block & _ & _ & geo & cover & apart & _ & hfp).
  pose proof (Gr.word_rangeL a0 p addr) as range.
  eapply evtF_cut;[eapply GzipReadEntryA.gz_read_entry_skip_walkA;[exact entry|lia|exact pending]|].
  intros ms (b0 & b1 & b2 & j & mid & -> & changes & spill & valid & stack & mono).
  pose proof (GzipReadBufferedA.stack_keeps_block p top lo m mid (proj1 range) geo block changes) as block1.
  assert (ready:Gr.grd_st_preA p mid R top lo (Gr.grd_spill1A j p++saved))
    by exact (conj block1 (conj (conj spill (conj stack (conj valid (conj geo cover)))) (conj apart hfp))).
  assert (writes:munch [(lo,top)] m mid).
  { eapply munch_weaken;[|exact changes]. destruct geo as (room & _). intros a gap;cbn [outside] in *;unfold top in *;intuition lia. }
  destruct (recover mid (Gr.grd_spill1A j p++saved) eq_refl writes mono ready) as (parent & pin1 & held1 & dst1 & after).
  exact (next mid j b0 b1 b2 ready parent pin1 held1 dst1 after).
Qed.

Lemma resume R m lo p base n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j link
   t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let saved:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  0<=p -> Gr.grd_st_preA p m R top lo (Gr.grd_spill1A j p++saved) ->
  evtF img R (fun ms=>exists mf,Head.at_head R mf lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms /\
    munch [(lo,top)] m mf /\ wmono img m mf /\ mem_inv img mf)
    (Gr.grd_ms1A (AddrAS.f_gz_read+668) p (wz base) (wz n) link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved low spill. pose proof spill as (_ & (_ & _ & _ & geo & cover) & _).
  eapply evtF_mono;[eapply GzipReadAtSkipBufferWalkA.main;[exact low|exact spill]|].
  intros last (r0 & r1 & r2 & r3 & r4 & r5 & j0 & j8 & j56 & mf & -> & changed & spill1 & mono).
  exists mf. split.
  - exists j0,j8,j56,(wz (shadow_of p)),(wz (shadow_of p+14)),(wz (shadow_of p+11)),link,t0,t1,t2,r0,r1,r2,r3,r4,r5,a6,a7,t3,t4,t5,t6,fr.
    exact (conj eq_refl spill1).
  - split;[|exact (conj mono (proj1 (proj2 (proj2 (proj1 (proj2 spill1))))))].
    eapply munch_weaken;[|exact changed]. destruct geo as (room & _). intros a gap;cbn [outside] in *;unfold top in *;intuition lia.
Qed.
