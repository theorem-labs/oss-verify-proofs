(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzBoundS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipBulkReadFrameAU GzipBulkReadHeadAU GzipReadLoopExitAU
  GzipReadBufferedTransferAU GzipBulkProgressHandleAU GzipAvailFrameAU GzipAvailStartAU GzipRuntimePinAU
  GzipReadBufferLoopFrameAU CharNativeRepresentationAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzipReadBufferedTransferAU. Module Fr:=GzipReadFrameAU. Module Reg:=GzipBulkReadFrameAU.
Module F:=GzipAvailFrameAU. Module H:=GzipBulkProgressHandleAU. Module Exit:=GzipReadLoopExitAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS.
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation step:=GzipReadFileModel.advance.
Definition frame p junk n saved:=Reg.fixed p++CB 4 junk::C4 (wz n)::saved.
Definition finished remain n g:=if remain=?n then step g n else Exit.result (step g n).
Definition stopped remain n code:=(remain=?n) || (code=? -1).
Section Progress.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition outcome D T L R m st d lb lib fk lo B p g dest got remain n code
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc last :=
  let mf:=ms_mem last in
  F.post D sp tp L R lb lib fk (fun a=>p+16<=a<p+96) lo m st d mf lib fc B R /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\
  munch [(p+16,p+24);(p+92,p+96)] m mf /\ wmono img m mf /\
  if stopped remain n code then
    hand mf d lib p (finished remain n g) /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
      last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (got+n)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (ret_pc ra) fc None mf (seg_rom img)
  else hand mf d lib p (step g n) /\
    GzipBulkReadHeadAU.at_head R mf lo p (dest+n) (got+n) (remain-n) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc last.

Theorem run D T L R m st d lb lib fk lo B p g dest got remain n code junk
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let q:=top-240 in let saved:=Fr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  gz_mode g=GZ_READ -> GzipReadFileHandleA.room g n -> 0<=n<=remain -> 0<remain<=32768 -> 0<dest -> dest+n<2^64 ->
  (code=0 \/ code= -1) -> rw_cells img m q (frame p junk n saved) ->
  evtF img R (outcome D T L R m st d lb lib fk lo B p g dest got remain n code ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc)
    (MS (Reg.registers link (wz q) gp tp t0 t1 t2 p got remain (wz code) a1 a2 a3 a4 a5 a6 a7 temp (wz dest) t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gz_read+544)) fc None m (seg_rom img)).
Proof.
  intros top q saved depth pre before held reading bound size width nonnull cap code_ok cells.
  pose proof (proj1 (proj1 held)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    self & fs & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  assert (pos:rw_cells img m (p+16) [C8 (wz (gz_pos g))]) by (exact (GzqRepCellsP.rw_cells_slice img m p _ 3 1 fs)).
  pose proof (GzUngetcRepP.ranges_facts g ranges) as (have & position & sk & [skip _] & _).
  assert (max:gz_pos g+n<2^63) by (unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,GZ_OFF_MAX in bound;unfold gz_u32 in have;lia).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) (_ & align & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack0 & floor).
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre held) as (lower & upper & ground & room & _).
  destruct (proj1 (GzipAvailStartAU.facts resv D T L R m st d lb lib fk ra sp tp fc lo B pre) 240 top ltac:(lia)
    ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & coverage).
  assert (fp:gz_fpA R p) by (exact (CharNativeRepresentationAU.footprint L R (ModelA.psa_m st) m d lb lib fk p g held (proj1 (proj1 pre)))).
  assert (stack:stk img m lo q) by (eapply (proj1 (stk_split _ _ lo q top stack0 ltac:(unfold q,top in *;lia)))).
  assert (count:rw_cells img m (q+132) [C4 (wz n)]) by (exact (GzqRepCellsP.rw_cells_slice img m q _ 17 1 cells)).
  assert (code_word:code=W.status code) by (destruct code_ok as [->| ->];reflexivity).
  assert (stage:forall mf, munch [(p+16,p+24);(p+92,p+96)] m mf -> wmono img m mf -> mem_inv img mf ->
    F.post D sp tp L R lb lib fk (fun a=>p+16<=a<p+96) lo m st d mf lib fc B R /\
    F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp).
  { intros mf writes mono ok. replace (p+96) with (p+16+80) by ring.
    eapply (H.field_effect resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g 16 80);first [eassumption|lia|idtac].
    eapply munch_weaken;[|exact writes];intros address away;cbn [outside] in *;intuition lia. }
  rewrite code_word at 2. eapply evtF_cut.
  - apply (W.advance_from p dest (gz_pos g) code got remain n top lo R m link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc);
      first [assumption|unfold gz_s64 in position;lia].
  - intros last (b3 & b4 & b5 & b6 & mf & -> & advanced & writes & mono & valid1 & stack1).
    assert (held1:hand mf d lib p (step g n)) by (eapply (H.represented resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n);first [assumption|lia]).
    assert (cells1:rw_cells img mf q (frame p junk n saved)).
    { eapply rw_cells_transport;[exact cells|exact writes|exact mono|]. cbn [disjoint_from];split;[right;unfold q,top in *;lia|exact I]. }
    assert (one:munch [(p+16,p+24);(p+92,p+96)] m mf).
    { eapply munch_weaken;[|exact writes];intros address away;cbn [outside] in *;tauto. }
    destruct (stage mf one mono valid1) as (effect1 & pre1 & pinned1).
    pose proof (proj1 (proj1 held1)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & block1).
    assert (saved1:rw_cells img mf (q+136) saved) by (exact (GzqRepCellsP.rw_cells_slice img mf q _ 18 13 cells1)).
    destruct (Z.eqb_spec remain n) as [full|short].
    + unfold W.next,W.destination;rewrite full,Z.eqb_refl.
      eapply evtF_mono;[eapply W.restore;first [exact geo|exact coverage|exact saved1]|].
      intros last ->;unfold outcome,stopped,finished;cbv zeta;rewrite Z.eqb_refl.
      cbn [orb];fold top;replace (wz top) with sp by (unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity).
      split;[exact effect1|]. split;[exact pre1|]. split;[exact pinned1|]. split;[exact one|]. split;[exact mono|].
      split;[exact held1|]. do 15 eexists;reflexivity.
    + unfold W.next,W.destination;rewrite (proj2 (Z.eqb_neq _ _) short).
      destruct code_ok as [->| ->].
      * change (if 0=?0 then 376 else 1064) with 376. apply evtF_done.
        unfold outcome,stopped;cbv zeta;rewrite (proj2 (Z.eqb_neq _ _) short);cbn [orb].
        split;[exact effect1|]. split;[exact pre1|]. split;[exact pinned1|]. split;[exact one|]. split;[exact mono|].
        split;[exact held1|]. unfold GzipBulkReadHeadAU.at_head;cbv zeta;fold top q. exists junk,(wz n).
        do 18 eexists. split;[reflexivity|]. split;[|split;[exact block1|split;[exact fp|lia]]].
        exact (conj cells1 (conj stack1 (conj valid1 (conj geo coverage)))).
      * change (if -1=?0 then 376 else 1064) with 1064.
        assert (locals:Reg.locals q p mf).
        { replace q with (q+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice img mf q _ 0 16 cells1). }
        eapply evtF_mono.
        -- eapply (Exit.return_from resv D T L R mf st d lb lib fk ra sp gp tp fc lo B p (step g n) (got+n) (remain-n) temp (wz (dest+n)) link
           t0 t1 t2 (wz (W.status (-1))) (wz (dest+n)) (wz n) b3 b4 b5 b6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr);
           first [exact depth|exact pre1|exact held1|exact reading|exact block1|exact fp|exact geo|exact coverage|exact locals|exact saved1|exact valid1|exact stack1].
        -- intros last (result_word & final & -> & held2 & marks & mono2 & valid2 & _).
           assert (both:munch [(p+16,p+24);(p+92,p+96)] m final).
           { eapply munch_trans;[exact one|]. eapply munch_weaken;[|exact marks];intros address away;cbn [outside] in *;tauto. }
           pose proof (wmono_trans _ _ _ _ mono mono2) as totalmono.
           destruct (stage final both totalmono valid2) as (effect & after & finalpin).
           unfold outcome,finished,stopped;cbv zeta;rewrite (proj2 (Z.eqb_neq _ _) short);cbn [orb].
           split;[exact effect|]. split;[exact after|]. split;[exact finalpin|]. split;[exact both|]. split;[exact totalmono|].
           split;[exact held2|]. do 15 eexists;reflexivity.
Qed.
End Progress.
