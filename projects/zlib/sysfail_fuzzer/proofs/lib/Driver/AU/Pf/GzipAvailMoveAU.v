(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU
  ArmStmtSAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailInputAU GzipAvailFrameAU
  GzAvailLoadWalkPfAU GzAvailCopyWalkPfAU WriterAreasAU WriterDirectAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzAvailLoadWalkPfAU. Module K:=GzAvailCopyWalkPfAU. Module I:=GzipAvailInputAU.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte).

Lemma prefix bs off n : (off+n<=length bs)%nat ->
  firstn n (K.fwd_copyB bs off 0 n)=firstn n (skipn off bs).
Proof.
  set (vals:=map bv_unsigned bs). assert (encoded:map (Z_to_bv 8) vals=bs).
  { unfold vals. rewrite map_map. induction bs as [|b tl IH];[reflexivity|]. cbn [map]. rewrite IH. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small,bv_unsigned_in_range. }
  intros fits. rewrite <-encoded,K.fwd_copyB_map,firstn_map,skipn_map,firstn_map. f_equal.
  apply GzReadFacts.fwd_copy_firstn0. unfold vals;now rewrite length_map.
Qed.

Definition compact bs ai off :=
  if (ai=?0) || (off=?0) then bs else K.fwd_copyB bs (Z.to_nat off) 0 (Z.to_nat ai).

Section Move.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Theorem call D T L R m st d lb lib fk p lo B (obj:AsanCtrl.aptr*Z*Z) (bs:list byte) err ai nin off
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (f:bvmap 5 word) (fc:bv 32) :
  let base:=ab3_addr obj in let q:=bv_unsigned sp-80 in
  let joined:=(fun u0 u1 u2 u3:word=>W.gav_join_postAU p ra sp gp tp u0 u1 u2
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 t4 t5 t6 f fc) in
  80<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  W.gav_load_preAU a0 sp p err ai nin base m R lo ->
  In obj lib -> AddrAUS.img_hi<=base -> count bs<=ab3_size obj -> base+ab3_size obj<=ATOP ->
  0<count bs -> 0<=off -> 0<=ai -> off+ai<=count bs -> (0<ai -> nin=base+off) ->
  rw_cells psegsAUS m base [CB (length bs) bs] -> shz psegsAUS m base (count bs) /\ amem_rng base (count bs) ->
  evtF psegsAUS R (fun ms=>let mf:=ms_mem ms in
    (exists u0 u1 u2 u3,joined u0 u1 u2 u3 mf lo ms) /\
    (exists bs',bs'=compact bs ai off /\ length bs'=length bs /\ firstn (Z.to_nat ai) bs'=firstn (Z.to_nat ai) (skipn (Z.to_nat off) bs) /\
      rw_cells psegsAUS mf base [CB (length bs) bs']) /\
    munch [(q,bv_unsigned sp);(base,base+ai)] m mf /\ wmono psegsAUS m mf)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros base q join depth before raw member above fits below size off0 ai0 interval cursor cell [shadow app].
  pose proof (proj1 (proj2 (proj2 raw))) as count_range.
  assert (start0:0<base) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
  pose proof before as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_hi rc) as high. pose proof (@ATOP_lo rc) as low.
  assert (buffer:forall m',munch [(q,bv_unsigned sp)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' base [CB (length bs) bs]).
  { intros m' mu wm. eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r. unfold q;intuition lia. }
  assert (without:(ai=0 \/ off=0) -> (forall ms, join t0 t1 t2 t3 m lo ms ->
    let mf:=ms_mem ms in (exists u0 u1 u2 u3,join u0 u1 u2 u3 mf lo ms) /\
      (exists bs',bs'=compact bs ai off /\ length bs'=length bs /\ firstn (Z.to_nat ai) bs'=firstn (Z.to_nat ai) (skipn (Z.to_nat off) bs) /\
        rw_cells psegsAUS mf base [CB (length bs) bs']) /\
      munch [(q,bv_unsigned sp);(base,base+ai)] m mf /\ wmono psegsAUS m mf)).
  { intros same ms (a1' & a2' & a3' & a4' & a5' & a6' & a7' & j & m' & -> & saved & mu & valid & stack & wm).
    cbv zeta. split.
    - exists t0,t1,t2,t3. unfold join,W.gav_join_postAU.
      do 7 eexists. exists j,m'. split;[reflexivity|].
      exact (conj saved (conj (munch_refl _ _) (conj valid (conj stack (wmono_refl _ _))))).
    - split.
      + exists bs. split.
        { unfold compact. destruct same as [empty|front];rewrite ?empty,?front,Z.eqb_refl,?Bool.orb_true_r;reflexivity. }
        split;[reflexivity|]. split;[destruct same as [empty|front];rewrite ?empty,?front;reflexivity|exact (buffer m' mu wm)].
      + split;[eapply munch_weaken;[|exact mu];intros x left;cbn [outside] in *;tauto|exact wm]. }
  destruct (Z.eq_dec ai 0) as [empty|nonempty].
  - eapply evtF_mono;[eapply W.gz_avail_load_head0_walkAU;rewrite empty in raw;exact raw|exact (without (or_introl empty))].
  - specialize (cursor ltac:(lia)). destruct (Z.eq_dec nin base) as [same|move].
    + eapply evtF_mono;[eapply W.gz_avail_load_headq_walkAU;[rewrite same in raw;exact raw|exact nonempty|lia]|apply without;right;lia].
    + eapply evtF_cut;[eapply K.gz_avail_copy_head_walkAU;[exact raw|exact nonempty|exact move|lia|lia]|].
      intros ms (j & m' & -> & saved & mu & valid & stack & wm).
      assert (after:F.pre resv D T L R m' st d lb lib fk ra sp tp fc lo B).
      { eapply (C.gzc_pre_frameA AI ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv));
        [exact before|exact space|exact valid|split;[exact wm|]].
        intros x out;apply mu;cbn [outside];unfold q,HIGHMEM_LO,SHB in *;intuition lia. }
      destruct after as [(heap & _) _].
      assert (sh:shz psegsAUS m' base (count bs)).
      { eapply GzLeafStateAU.shz_agreeA;[lia|exact shadow| |].
        all: try (intros x band);apply mu;cbn [outside];rewrite wa_unsigned;
          match goal with |- context [shadow_of ?x] =>
            pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 x ltac:(lia)) end;
          unfold q,HIGHMEM_LO,SHB in *;intuition lia. }
      pose proof (WriterAreasAU.destination L R _ lb lib fk m' obj 0 (count bs) (count bs) heap member ltac:(lia)
        ltac:(lia) ltac:(lia) ltac:(lia) fits below (conj sh app)) as (_ & dfp & clean).
      rewrite Z.add_0_r in dfp,clean. destruct (clean size) as (cs & win & sfp).
      assert (alloc_stack:base+count bs<=bv_unsigned sp + -80) by lia.
      assert (heap_stack:base+count bs<=lo) by lia.
      assert (stack_lo:lo<=bv_unsigned sp + -80) by lia.
      pose proof (K.gav_copy_facts_introAU m' R base (length bs) bs (bv_unsigned sp + -80) _ lo (bv_unsigned sp + -80) (buffer m' mu wm)
        (or_intror (conj cs (conj win (conj sfp dfp)))) size saved (or_intror alloc_stack) stack
        (or_intror heap_stack) stack_lo valid) as ready.
      remember (Z.to_nat ai) as k eqn:kcount. destruct k as [|k];[lia|].
      assert (ak:ai=Z.of_nat (S k)) by lia.
      eapply evtF_mono.
      * rewrite ak. eapply (K.gz_avail_copy_loop_walkAU k);first [exact ready|lia].
      * intros ms (a1' & a2' & a3' & a4' & a5' & u0 & u1 & u2 & u3 & mf & -> & post & stores & wm').
        pose proof (K.gav_copy_facts_cellAU _ _ _ _ _ _ _ _ post) as result.
        destruct post as (_ & _ & _ & _ & _ & saved' & _ & stk' & _ & _ & valid').
        cbv zeta. split.
        -- exists u0,u1,u2,u3. unfold join,W.gav_join_postAU.
           do 7 eexists. exists j,mf. split;[reflexivity|].
           exact (conj saved' (conj (munch_refl _ _) (conj valid' (conj stk' (wmono_refl _ _))))).
        -- split.
           ++ replace (nin-base) with off in result by lia. rewrite Z.sub_diag in result. cbn [Z.to_nat] in result.
              eexists;split.
              { unfold compact. rewrite (proj2 (Z.eqb_neq ai 0) nonempty),(proj2 (Z.eqb_neq off 0) ltac:(lia)).
                cbn [orb]. rewrite <-kcount. reflexivity. }
              split;[apply K.fwd_copyB_length|]. split;[apply prefix;lia|].
              rewrite K.fwd_copyB_length in result. exact result.
           ++ split;[|eapply wmono_trans;eassumption]. eapply munch_trans.
              ** eapply munch_weaken;[|exact mu]. intros x out;cbn [outside] in *;tauto.
              ** eapply munch_weaken;[|exact stores]. intros x out;cbn [outside] in *;intuition lia.
Qed.
End Move.
