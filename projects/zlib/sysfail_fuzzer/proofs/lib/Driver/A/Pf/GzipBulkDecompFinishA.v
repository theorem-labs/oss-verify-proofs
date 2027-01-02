(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA GzipBulkDecompOutputA GzipBulkDecompEffectA GzipBulkProgressJoinA
 GzipAvailStartA GzipReadFrameA GzipReadUpdateA GzipReadFetchA GzipReadEntryA GzipReadPrefixUpdateA GzipReadPrefixFinishA
 GzipReadFileErrorFinishA GzipReadBufferLoopEndA GzipDecompUserA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameA. Module C:=GzCallInstSA. Module U:=GzipDecompUserA. Module Output:=GzipBulkDecompOutputA.
Module Join:=GzipBulkProgressJoinA. Module Effect:=GzipBulkDecompEffectA. Module Fr:=GzipReadFrameA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib). Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Definition writes p:=[(p,p+4);(p+16,p+24);(p+92,p+96)].
Definition next remain k code:=if remain=?k then 1928 else if code=? -1 then 1876 else 848.
Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p h dst got remain bytes code
   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v4 v9 link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc j0 j8 j56 :
  let top:=bv_unsigned sp in let q:=top-272 in let regs:=Fr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in let k:=len bytes in
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  U.Run.returned m (tab d lib) p dst remain bytes h -> gz_in_heapA (tab d lib) h lib ->
  0<remain<=32768 -> k<=remain -> (code=0 \/ code= -1) -> GzipReadFileHandleA.room (gz_set_have 0 h) k ->
  rw_cells img m q (Fr.grd_spill2A j0 j8 j56 p++regs) ->
  evtF img R (Join.outcome resv D T L R m st d lb lib fk lo B p (gz_set_have 0 h) dst got remain k code
     ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (writes p))
    (Fr.grd_ms2A (AddrAS.f_gz_read+1420) p v2 (wz dst) v4 (wz remain) (wz got) v9 link gp tp t0 t1 t2 (wz code) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top q regs k depth pre pinned returned owned width fits codes space slots.
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _ & _ & floor & valid & _) (_ & align & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & ground). change (ATOP+4096<=lo) in floor.
  destruct (Output.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h dst remain bytes heap returned) as (blk & fp & band & count).
  destruct (proj1 (GzipAvailStartA.facts resv D T L R m st d lb lib fk ra sp tp fc lo B pre) 272 top ltac:(lia)
    ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & cover).
  assert (stack0:stk img m lo q) by (eapply (proj1 (stk_split _ _ lo q top stack ltac:(unfold q,top in *;lia)))).
  set (saved:=Fr.grd_spill2A j0 j8 j56 p++regs).
  assert (apart:p+248<=top-272) by (unfold top in *;lia).
  assert (slots0:Fr.grd_st_preA p m R top lo saved)
    by (exact (conj blk (conj (conj slots (conj stack0 (conj valid (conj geo cover)))) (conj (or_introl apart) fp)))).
  set (clear:=gz_set_have 0 h). set (moved:=GzipReadFileModel.advance clear k).
  assert (read:gz_mode clear=GZ_READ) by exact (proj1 (proj1 (proj2 returned))).
  assert (effect:forall mf,munch (writes p) m mf -> wmono img m mf -> mem_inv img mf ->
    F.post D sp tp L R lb lib fk (fun a=>p<=a<p+96) lo m st d mf lib fc B R /\ F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp).
  { intros mf changes mono inv. eapply (Effect.restore resv D T L R m mf st d lb lib fk ra sp tp fc lo B p h dst remain bytes);
      first [assumption|idtac]. eapply munch_weaken;[|exact changes];intros probe away;cbn [Effect.writes writes outside] in *;intuition lia. }
  eapply evtF_cut;[eapply GzipReadFetchA.gz_read_decomp_ret_walkA;[exact slots0|exact count|unfold k;lia]|].
  intros at_update (a1x & m1 & -> & zero & changed & mid).
  pose proof mid as (slots1 & valid1 & stack1 & mono1).
  assert (frame1:Fr.grd_st_preA p m1 R top lo saved) by (eapply GzipReadPrefixUpdateA.frame;[exact slots0|exact mid|exact changed|
    intros probe off;cbn [outside];intuition lia]).
  pose proof (Output.cleared L R m m1 (ModelA.psa_m st) d lb lib fk p h dst remain bytes heap returned owned changed mono1 zero) as handle1;fold clear in handle1.
  assert (w1:munch (writes p) m m1) by (eapply munch_weaken;[|exact changed];intros probe away;cbn [writes outside] in *;tauto).
  destruct (effect _ w1 mono1 valid1) as (_ & pre1 & pin1).
  pose proof (proj1 (proj1 handle1)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & handle_cells & _).
  assert (position:rw_cells img m1 (p+16) [C8 (wz (gz_pos clear))]) by exact (GzqRepCellsP.rw_cells_slice img m1 p _ 3 1 handle_cells).
  assert (prepared:Fr.grd_upd_preA p k remain (gz_pos clear) m1 R top lo saved) by (split;[exact frame1|];split;[exact position|unfold k;lia]).
  eapply evtF_cut with (P:=fun ms=>exists r9 b1 b2 mf,
    ms=Fr.grd_ms2A (AddrAS.f_gz_read+next remain k code) p v2 (wz (dst+k)) v4 (wz (remain-k)) (wz (got+k)) r9
      link gp tp t0 t1 t2 (wz code) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf top /\ Fr.grd_upd_postA p k (gz_pos clear) m1 mf top lo saved).
  - unfold next;destruct (Z.eqb_spec remain k) as [full|short].
    + eapply GzipReadUpdateA.gz_read_update_done_walkA;[exact prepared|lia].
    + destruct codes as [->| ->].
      * eapply GzipReadUpdateA.gz_read_update_more_walkA with (a0:=wz 0);[exact prepared|lia].
      * eapply GzipReadUpdateA.gz_read_update_stop_walkA with (a0:=wz (-1));[exact prepared|lia].
  - intros last (r9 & b1 & b2 & mf & -> & pos & advanced & restored). pose proof restored as (slots2 & inv & stack2 & mono2).
    assert (frame2:Fr.grd_st_preA p mf R top lo saved) by (eapply GzipReadPrefixUpdateA.frame;[exact frame1|exact restored|exact advanced|
      intros probe off;cbn [outside];intuition lia]).
    assert (both:munch (writes p) m mf) by (eapply munch_trans;[exact w1|];eapply munch_weaken;[|exact advanced];intros probe away;cbn [writes outside] in *;tauto).
    pose proof (wmono_trans _ _ _ _ mono1 mono2) as mono.
    destruct (effect _ both mono inv) as (post2 & pre2 & pin2).
    pose proof (GzipReadFileErrorFinishA.handle_advance L R st d lb lib fk m1 mf p clear top k (proj1 (proj1 pre1)) handle1 read space
      ltac:(unfold top in *;lia) ltac:(unfold k;lia) advanced mono2 pos) as handle2;fold moved in handle2.
    unfold next;destruct (Z.eqb_spec remain k) as [full|short].
    + destruct (Fr.grd_spill2_mergeA _ _ _ _ _ _ _ slots2) as (pad & merged).
      eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj merged (conj stack2 (conj inv (conj geo cover))))|].
      intros last (-> & _);unfold Join.outcome,Join.stopped,Join.finished;cbv zeta;rewrite (proj2 (Z.eqb_eq _ _) full);cbn [orb].
      split;[exact post2|]. split;[exact pre2|]. split;[exact pin2|]. split;[exact both|]. split;[exact mono|]. split;[exact handle2|].
      unfold top;rewrite Z_to_bv_bv_unsigned;do 15 eexists;reflexivity.
    + destruct codes as [->| ->].
      * apply evtF_done. unfold Join.outcome,Join.stopped;cbv zeta;rewrite (proj2 (Z.eqb_neq _ _) short);cbn [orb].
        split;[exact post2|]. split;[exact pre2|]. split;[exact pin2|]. split;[exact both|]. split;[exact mono|]. split;[exact handle2|].
        exists j0,j8,j56,v2,v4,r9,link,t0,t1,t2,(wz 0),b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;exact (conj eq_refl frame2).
      * destruct (GzipReadBufferLoopEndA.fields mf _ p moved (proj1 (proj1 handle2)) read) as (_ & eof & past & _ & _ & _ & signed & _).
        eapply evtF_mono.
        -- exact (GzipReadPrefixFinishA.tail p lo (gz_eof moved) (gz_past moved) R j0 j8 j56 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc mf v2 (wz (dst+k)) v4 (wz (remain-k)) (wz (got+k)) r9 link (wz (-1)) b1 b2 a3 a4 a5 frame2 eof past signed).
        -- intros last (c1 & c2 & c3 & c4 & c5 & final & -> & mark & changes & wm & validF & _).
           assert (all:munch (writes p) m final) by (eapply munch_trans;[exact both|];eapply munch_weaken;[|exact changes];intros probe away;cbn [writes outside] in *;tauto).
           pose proof (wmono_trans _ _ _ _ mono wm) as totalmono. destruct (effect _ all totalmono validF) as (postF & preF & pinF).
           pose proof (GzipReadBufferLoopEndA.restored resv D T L R mf final st d lb lib fk ra sp tp fc lo B p moved depth pre2 handle2 read changes wm mark) as final_handle.
           unfold Join.outcome,Join.stopped,Join.finished;cbv zeta;rewrite (proj2 (Z.eqb_neq _ _) short);cbn [orb].
           split;[exact postF|]. split;[exact preF|]. split;[exact pinF|]. split;[exact all|]. split;[exact totalmono|]. split;[exact final_handle|].
           do 15 eexists;reflexivity.
Qed.
