(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenAfterAU GzipOpenFreeAU GzipOpenReturnAU GzipOpenDeniedAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorRunAU GzipDescriptorRejectAU GzipDescriptorGrantedAU GzipDescriptorPostAU GzipDescriptorSurviveAU GzipDescriptorWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF GzOwnKeepF GzDopenM.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module U := GzOpenWalkU.
Module Desc := GzipDescriptorWalkAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section DescriptorReturn.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation result := (@GzOpenSAU.gz_open_post_atA rc (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation index d lbl := (LibBlkMapA.bmapA (DState.d_blocks d) lbl).
Context (D T : Z) (L : ABase.alayout) (R : footprint) (m : word->option byte) (st : ModelA.PStateA) (d : DS)
  (lb lbl : list (AsanCtrl.aptr*Z*Z)) (fk : list ABase.ablock) (lo B fd : Z) (mode : list Z)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew : word) (F : bvmap 5 word) (fc : bv 32).
#[local] Abbreviation b := (Z.to_N (DState.d_alloc_n d)).
#[local] Abbreviation q := (bv_unsigned sp-32).
#[local] Abbreviation path := (GzDopenM.gzdopen_path fd).
#[local] Abbreviation n := (Z.of_nat (length (mode++[0]))).
#[local] Abbreviation out := (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d).
Lemma finish r dx sx Rx ms :
  32976<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzipDescriptorRunAU.ready D L R m d lb lbl fk lo B fd ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew F r dx sx Rx ms ->
  ImplA.implMDA Rx (GzipOpenFreeAU.model resv b r dx) sx out ms.
Proof.
  intros deep entry locale (fresh & addr & p & mx & lblx & Fx & fcx & u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 &
    -> & original & atb & ak & sk & fresh0 & mask & bk & carry & sched & cfg & ticks & frame & rep & floats).
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) (_ & _ & even & _ & _ & _ & _ & count0 & _ & _ & ids & _ & rows & _)].
  destruct (GzipOpenAfterAU.next resv D T D 0 L R Rx m st d lb lbl fk ra sp tp fc lo B sx dx mx lblx fcx ra
    entry locale original ltac:(lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  pose proof current as [(heap & rel & nd & _) _].
  destruct (GzipOpenReturnAU.ranges resv 32 D T L R Rx m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry (proj1 (proj1 original))) as (space & upper & low & image & stack).
  assert (below : bv_unsigned (wz p)<=q).
  { unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
    destruct r as [g|].
    - destruct rep as ((pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & (ks & mapks & ads & szs) & _) & _).
      pose proof (GzipDescriptorSurviveAU.listed lb lblx fk ks (LibBlkMapA.bmapA_In _ _ _ _ mapks)) as live.
      pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (min & _ & max).
      change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr ks) in min. change (LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks<=ATOP) in max.
      unfold ABase.AIMG_HI in min. rewrite unsigned_lit;lia.
    - subst p;change (bv_unsigned (wz 0)) with 0;lia. }
  assert (row : In [ABase.AFREE_PC;Desc.PC_GZD_FRET] (ABase.al_U L)).
  { apply ArmStmtSAU.atraces_inA;[exact rows|]. unfold ArmStmtSAU.ATRACES_A. repeat first [left;reflexivity|right]. }
  destruct fresh as [[pid base] cap];change (base=addr) in ak;change (cap=19) in sk;subst base cap.
  apply GzipInitHeadAU.gziA_implMDA_prefix. do 3 zstep. apply evtF_done.
  pose proof (GzipOpenFreeAU.release resv r b D 0 Desc.PC_GZD_FRET 32 [C8 s2;C8 s1;C8 s0;C8 ra] ra sp gp tp u0 u1 u2 (wz p) fdw
    c1 c2 c3 c4 c5 c6 c7 (wz addr) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 Fx fcx L Rx mx sx dx lb lblx fk lo B pid addr 19
    ltac:(lia) eq_refl ltac:(unfold ABase.AFREE_STACK;lia) eq_refl ltac:(U.zlit) ltac:(discriminate) row below current atb frame) as released.
  unfold ImplA.implMDA in released |-*. eapply SysStepF.implF_epost_evtF;[exact released|].
  intros [v sz] Rz msz;cbn [fst snd]. intros (-> & w0 & w1 & w2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & mz & -> & free & framez).
  set (lblz:=LibBlkMapA.lremA b (DState.d_blocks dx) lblx) in *.
  assert (kept : forall k, In k lbl -> In k lblz).
  { intros k member. pose proof (Permutation_in k (Permutation_sym (LibBlkMapA.lremA_perm _ _ _ _ rel atb)) (carry _ member)) as [bad|ok].
    - subst k;contradiction.
    - exact ok. }
  pose proof (GzipDescriptorPostAU.finish resv D T L R Rx Rz m st d lb lbl lblx lblz fk ra sp tp fc lo B sx dx mx (pid,addr,19) fcx sz _ mz fcx
    ltac:(lia) entry mask kept original free) as total.
  destruct (GzipOpenReturnAU.ranges resv 32 D T L R Rz m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry (proj1 (proj1 total))) as (spacez & upperz & lowz & imagez & stackz).
  replace (ret_pc (wz Desc.PC_GZD_FRET)) with (wz Desc.PC_GZD_FRET) by (apply bv_eq;vm_compute;reflexivity).
  do 7 zstep. replace (q+32) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned. apply evtF_done.
  exists w0,w1,w2,y1,y2,y3,y4,y5,y6,y7,w3,w4,w5,w6,mz,lblz,p,Fx,fcx.
  split;[reflexivity|]. split;[exact total|]. split.
  - intros x e old. destruct (bk x e old) as [same|dead];[left|now right]. cbn [DState.d_blocks DState.sd_blocks].
    rewrite GzZeroLiftF.okF_lookup_remove_ne;[exact same|].
    intros ->. destruct ids as [bounded _]. rewrite Forall_forall in bounded.
    pose proof (GzOwnKeepF.okF_lookup_some_in _ _ _ old) as found. apply in_map_iff in found as [pair [eq inp]].
    pose proof (bounded pair inp) as lt. cbv beta in lt. rewrite eq,Z2N.id in lt by lia;lia.
  - split;[intros x e k old end0 lk;apply kept;eapply LibBlkMapA.bmapA_In;exact lk|]. split;[|exact floats].
    destruct r as [g|];[|exact rep]. destruct rep as (physical & owned & pathok & self & id & gm & fd' & offset & -> & ne1 & ne2).
    destruct (GzipDescriptorSurviveAU.handle resv D 0 L Rx Rz mx mz sx sz dx _ lb lblx fk ra sp tp fcx fcx lo B b (pid,addr,19) self id path gm fd' offset p
      current free atb ne1 ne2 physical owned) as [physical' owned']. exact (conj physical' (conj owned' pathok)).
Qed.

Lemma descriptor c slot room t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  32976<=D -> 3<=T -> bv_signed fdw=fd -> -2^31<=fd<2^31 -> bv_unsigned modew<>0 ->
  pin m tp -> GzipPrintShadowAU.prefix_clean m -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+n<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) st out
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 fdw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros deep ticks signed fdok nonzero locale prefix entry fake alg low high bytes chars shadow.
  destruct (Z_lt_ge_dec fd 0) as [negative|positive].
  - eapply GzipDescriptorRejectAU.negative;first [eassumption|lia].
  - assert (live : In (ABase.mkABlock (ABase.ABFake c) slot room) (GzCallAU.gz_blocksA lb lbl fk)) by (apply in_or_app;now right).
    pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (_ & _ & cap). cbn [ABase.ab_addr ABase.ab_size] in cap.
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & height). unfold GzCallAU.GZA_PAGE in floor.
    assert (below : bv_unsigned modew<=q) by (rewrite length_app in high;cbn in high;lia).
    destruct (GzipOpenDeniedAU.denied d) eqn:denial.
    + eapply (GzipOpenDeniedAU.descriptor resv D T L R st d lb lbl fk lo B mode fd);first [eassumption|unfold ABase.AMALLOC_STACK;lia].
    + eapply (GzipDescriptorGrantedAU.descriptor resv D T L R st d lb lbl fk lo B fd mode);first [eassumption|lia|idtac].
      intros d1 st1 R1 ms formatted. eapply (GzipDescriptorRunAU.run resv D T L R m st d lb lbl fk lo B fd mode
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew F fc c slot room);first [eassumption|lia|idtac].
      intros r dx sx Rx my stopped; eapply finish;eassumption.
Qed.
End DescriptorReturn.
