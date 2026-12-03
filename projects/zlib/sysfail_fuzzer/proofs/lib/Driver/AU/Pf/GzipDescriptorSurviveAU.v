(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module U := GzOpenWalkU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Survive.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


#[local] Abbreviation ablk3 := (AsanCtrl.aptr*Z*Z)%type.
Lemma ptrs L R st lb lbl fk m : H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m ->
  List.NoDup (map (fun k:ablk3=>fst (fst k)) lbl).
Proof.
  intros heap. pose proof (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI L R st lb lbl fk m heap) as unique.
  rewrite map_app in unique. revert unique. induction (map (fun k:ablk3=>fst (fst k)) lb) as [|h tl IH]; [auto|].
  cbn [app]. intros unique. apply NoDup_cons_iff in unique as [_ rest]. now apply IH.
Qed.
Lemma listed lb lbl fk k : In k lbl -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lbl fk).
Proof. intros inside;apply in_or_app;left;apply in_map;apply in_or_app;now right. Qed.
Lemma block D T L R R' m m' st st' d d' lb lbl fk ra sp tp fc fc' lo B b fresh x k :
  let lbl':=lremA b (DState.d_blocks d) lbl in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun a=>ab3_addr fresh<=a<ab3_addr fresh+ab3_size fresh) lo m st' d' m' lbl' fc' B R' ->
  bmapA (DState.d_blocks d) lbl b=Some fresh -> x<>b -> bmapA (DState.d_blocks d) lbl x=Some k ->
  0<=ab3_addr k /\ DrvAgree.magree psegsAUS (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) m m' /\
  (forall a, ab3_addr k<=a<ab3_addr k+ab3_size k -> m' (wa (shadow_of a))=m (wa (shadow_of a))).
Proof.
  intros lbl' [(heap & rel & nd & _) (thread & _)] [(_ & _ & _ & _ & heap' & _ & pres & _) _] atb diff atx.
  assert (next : bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) lbl' x=Some k)
    by (unfold lbl';rewrite bmapA_rem by assumption;exact atx).
  pose proof (listed lb lbl fk _ (bmapA_In _ _ _ _ atb)) as live_b.
  pose proof (listed lb lbl fk _ (bmapA_In _ _ _ _ atx)) as live_k.
  pose proof (listed lb lbl' fk _ (bmapA_In _ _ _ _ next)) as kept_k.
  pose proof (ptrs _ _ _ _ _ _ _ heap) as unique.
  pose proof (Permutation_map (fun k:ablk3=>fst (fst k)) (Permutation_sym (lremA_perm b _ _ _ rel atb))) as perm.
  apply (Permutation_NoDup perm) in unique. cbn [map] in unique. apply NoDup_cons_iff in unique as [missing _].
  assert (ne : GzCallAU.to_ablockS k<>GzCallAU.to_ablockS fresh).
  { intros eq. destruct k as [[pk a] n],fresh as [[pf z] t];injection eq as pid _ _. apply missing.
    cbn [fst] in pid|-*. rewrite <-pid. change pk with ((fun k:ablk3=>fst (fst k)) (pk,a,n)).
    apply in_map. exact (bmapA_In _ _ _ _ next). }
  pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live_k live_b ne) as apart.
  change (ab3_addr k+ab3_size k<=ab3_addr fresh \/ ab3_addr fresh+ab3_size fresh<=ab3_addr k) in apart.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live_k) as (low & nz & high).
  change (ABase.AIMG_HI<=ab3_addr k) in low. unfold ABase.AIMG_HI in low.
  split;[lia|]. split.
  - intros a bound hit. eapply (C.gzc_apres_clientA AI _ _ _ m m' a pres);[exact bound| |].
    + right;right;left. exists (GzCallAU.to_ablockS k);exact (conj live_k hit).
    + intros [temp|system];[lia|]. rewrite thread in system. pose proof (C.gzc_xsys_imgA _ system). unfold ABase.AIMG_HI in *;lia.
  - intros a hit. destruct k as [[pk z] t]. eapply (GzFreeStepSAU.gz_blk_shadow_sameA AI);eassumption.
Qed.

Lemma handle D T L R R' m m' st st' d d' lb lbl fk ra sp tp fc fc' lo B b fresh self path_id path gm fd start p :
  let g:=GzStateS.gz_opened self path_id path gm fd start in let index:=bmapA (DState.d_blocks d) lbl in
  let lbl':=lremA b (DState.d_blocks d) lbl in let index':=bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) lbl' in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun a=>ab3_addr fresh<=a<ab3_addr fresh+ab3_size fresh) lo m st' d' m' lbl' fc' B R' ->
  index b=Some fresh -> self<>b -> path_id<>b ->
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m index p g -> gz_in_heapA index g lbl ->
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m' index' p g /\ gz_in_heapA index' g lbl'.
Proof.
  intros g index lbl' index' entry free tmp ne_state ne_path
    (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
     (ks & ks_at & ks_addr & ks_size) & state & p1 & p2 & z1 & z2 & ranges &
     ( (kp & kp_at & kp_addr & kp_size) & copied & clean & msg & buf & strm) & buffers & legal & apart & (aligned & plain & amem))
    (nodup & live & inj).
  change (index self=Some ks) in ks_at. change (index path_id=Some kp) in kp_at.
  change (Z.of_nat (length path)+1<=ab3_size kp) in kp_size.
  pose proof entry as [(_ & rel & nd & _) _]. assert (owned : GzStateS.gz_blks g=[self;path_id]) by reflexivity.
  assert (look : forall x, In x (GzStateS.gz_blks g) -> index' x=index x).
  { intros x member;unfold index',index,lbl';apply bmapA_rem;[exact nd|rewrite owned in member;destruct member as [<-|[<-|[]]];assumption|exact rel]. }
  destruct (block D T L R R' m m' st st' d d' lb lbl fk ra sp tp fc fc' lo B b fresh self ks entry free tmp ne_state ks_at) as (pos & data & sh).
  destruct (block D T L R R' m m' st st' d d' lb lbl fk ra sp tp fc fc' lo B b fresh path_id kp entry free tmp ne_path kp_at) as (posp & datap & shp).
  split.
  - exists pa,ma,ia,oa,nx,stz,jk,hw,ef,rs,fn,ni,no,ao,pad1,pad2,zr1,zr2.
    split;[exists ks;change (index' self=Some ks /\ ab3_addr ks=p /\ 248<=ab3_size ks);rewrite look by (rewrite owned;now left);auto|].
    split.
    + eapply DrvAgree.rw_cells_magree;[exact data|exact state|]. cbn [GzStateP.gz_cells GzStateP.c4 GzStateP.c8 cells_size csize]. lia.
    + do 5 (split;[assumption|]). split.
      * split;[exists kp;change (index' path_id=Some kp /\ ab3_addr kp=pa /\ Z.of_nat (length path)+1<=ab3_size kp);
        rewrite look by (rewrite owned;now right;left);auto|].
        split;[eapply DrvAgree.rw_cells_magree;[exact datap|exact copied|cbn [cells_size csize];change (GzStateS.gz_path g) with path;lia]|].
        split;[eapply GzStateAU.blk_shA_agree;[lia|exact clean|apply shp;lia|intros a band;change (GzStateS.gz_path g) with path in band;apply shp;lia]|].
        split;[exact msg|]. split;[intros dead;discriminate|exact I].
      * split;[exact buffers|]. split;[exact legal|]. split.
        -- intros x k member atx; apply apart with (b:=x);[exact member|]. rewrite <-look;[exact atx|now right].
        -- split;[exact aligned|]. split;[|exact amem]. eapply GzStateAU.shz0_agreeA;[lia|lia|exact plain|intros a band;apply sh;lia].
  - split;[exact nodup|]. split.
    + intros x member. destruct (live x member) as (k & atx & _). exists k. rewrite look by assumption.
      split;[exact atx|]. apply (bmapA_In (ZHooksD.blk_remove b (DState.d_blocks d)) lbl' x k);fold index';rewrite look by assumption;exact atx.
    + intros x y k1 k2 hx hy atx aty eq. rewrite look in atx,aty by assumption;eapply inj;eassumption.
Qed.
End Survive.
