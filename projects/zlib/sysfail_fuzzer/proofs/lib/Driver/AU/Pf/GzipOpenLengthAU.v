(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzDpostSeqAU StackA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AMallocTailI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReturnAU GzipOpenStringAU GzipModeTableAU
  GzipModeFinishAU GzErrorCaseDPathSAU GzErrorMsgRouteKit2SAU GzErrorMsgPre2SAU GzErrorStrlenKitSAU GzErrPathBr2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_mnBrB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a GlobRelroHeapA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module U := GzOpenWalkU.
Module Table := GzipModeTableAU.
Module Finish := GzipModeFinishAU.
Module Str := GzipOpenStringAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Length.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma range L R1 st1 blocks m1 pid base capacity a n :
  H.AHEAP AI L R1 st1 blocks m1 -> In (ABase.HB pid base capacity) blocks ->
  0<n -> base<=a -> a+n<=base+capacity ->
  exists slack, bytes_at psegsAUS m1 (a+n) slack /\ Z.of_nat (length slack)=(-(a+n)) mod 8 /\
    rng R1 a (n+Z.of_nat (length slack)) /\ shz psegsAUS m1 a n /\
    Callee6a.asan_win m1 a n /\ CalleeF6a.win_shad_rng R1 a n.
Proof.
  intros heap1 live positive start end0. pose proof (@ATOP_hi rc) as top.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 live) as (base_lo & _ & base_hi).
  cbn [ABase.ab_addr ABase.ab_size] in base_lo,base_hi.
  destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap1 live) as (_ & (ab & _ & _ & alignment) & _ & _ & blockshadow & _).
  pose proof (GzErrPathBr2AU.ablock_upto8A AI AMallocTailI.AI_SA_tail8 L R1 _ _ m1 pid base capacity (a+n)
    heap1 live ltac:(lia)) as (slack & bytes_tail & size & data).
  pose proof (GzErrPathBr2AU.hblk_winA AI L R1 _ _ m1 pid base capacity capacity heap1 live ltac:(lia))
    as (window & shadowrange).
  assert (window1 : Callee6a.asan_win m1 a n).
  { destruct window as (legal & sz & l & h & la & ha & left & right & wr).
    split; [unfold amem_rng in *;destruct legal;[left|right];lia|]. split;[lia|].
    exists l,h. repeat (split;[first [eassumption|lia]|]); exact wr. }
  assert (shadowrange1 : CalleeF6a.win_shad_rng R1 a n).
  { unfold CalleeF6a.win_shad_rng in shadowrange |- *. eapply rng_sub;[exact shadowrange| |].
    all: unfold AsanEmbed.shad;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
  assert (sh : shz psegsAUS m1 a n).
  { eapply (ShzHeapA.shz_of_ablock_any _ _ base capacity); [exact blockshadow| |lia| |exact start|exact end0|lia].
    - unfold ABase.AIMG_HI in base_lo;lia.
    - Z.div_mod_to_equations;lia. }
  exists slack. repeat (split; [first [eassumption|solve [eapply rng_sub; [exact data|lia|lia]]]|]).
  exact shadowrange1.
Qed.

Lemma heap D T L R R1 m m1 st st1 d d1 lb lbl fk ra sp tp fc lo B fresh pid base capacity a path :
  let q:=bv_unsigned sp-176 in let str:=map (Z_to_bv 8) path in let n:=Z.of_nat (length str)+1 in
  176+ABase.AMALLOC_STACK<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc B R1 ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) -> base<=a -> a+n<=base+capacity ->
  bytes_at psegsAUS m a (str++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) path ->
  exists slack, A_strlenA.strlen_okA R1 m1 q a str slack.
Proof.
  intros q str n depth entry cp member start end0 bytes chars.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  pose proof cp as [(fpk & inv & stack & _ & heap1 & _ & _ & _ & _ & _ & _ & rt & _ & zero & writable) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  destruct (GzipOpenReturnAU.ranges resv (176+ABase.AMALLOC_STACK) D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AMALLOC_STACK in depth |- *;lia) entry fpk) as (room1 & upper & imglo & img & full).
  pose proof (@ATOP_hi rc) as top. pose proof (@ATOP_lo rc) as bottom. unfold GzCallAU.GZA_PAGE in floor.
  assert (live : In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { unfold GzCallAU.gz_blocksA in *. rewrite map_app in member |- *. cbn [map]. rewrite <-app_assoc in member |- *.
    apply in_app_or in member as [x|x];apply in_or_app; [left;assumption|right;now right]. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 live) as (base_lo & _ & base_hi).
  cbn [ABase.ab_addr ABase.ab_size] in base_lo,base_hi.
  destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap1 live) as (_ & (ab & _ & _ & alignment) & _ & _ & blockshadow & _).
  assert (bytes1 : bytes_at psegsAUS m1 a (str++[Z_to_bv 8 0])).
  { eapply (Str.bytes resv) with (bk:=ABase.HB pid base capacity); [exact entry|exact cp|exact member|exact start| |exact bytes].
    cbn [ABase.ab_addr ABase.ab_size]. rewrite length_app, Nat2Z.inj_add. exact end0. }
  destruct (range L R1 _ _ m1 pid base capacity a n heap1 live ltac:(unfold n;lia) start end0)
    as (slack & bytes_tail & size & data & sh & window1 & shadowrange1).
  assert (stack_zero : StackA.stk_shz0 psegsAUS m1 q Callee6a.AM_STK).
  { apply (proj1 (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp-D) D (q-Callee6a.AM_STK) Callee6a.AM_STK
      (conj zero writable) ltac:(lia) ltac:(unfold q,Callee6a.AM_STK,ABase.AMALLOC_STACK in *;lia)
      ltac:(unfold Callee6a.AM_STK;lia) ltac:(unfold q;lia))). }
  exists slack. eapply GzErrorMsgRouteKit2SAU.gemr_strlen_okA.
  all: first [exact bytes1|exact (GzErrorCaseDPathSAU.gecdo_zb_nonulA _ chars)|solve [replace (a+Z.of_nat (length str)+1) with (a+n) by (unfold n;ring);exact bytes_tail]|rewrite <-size;lia|
    exact sh|exact window1|exact (proj1 rt)|exact rt|exact (GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ heap1)|exact inv|
    exact stack_zero|exact img|exact shadowrange1|idtac].
  all: first [solve [apply (A_mnBrB.mapped_of_stk m1 lo q);
      [eapply (proj1 (stk_split _ _ lo q _ stack ltac:(unfold q,ABase.AMALLOC_STACK in *;lia)))| | |exact imglo];
      unfold q,Callee6a.AM_STK,ABase.AMALLOC_STACK in *;lia]
    |exact data
    |solve [eapply rng_sub;[exact full|unfold q,Callee6a.AM_STK,ABase.AMALLOC_STACK in *;lia|unfold q;lia]]
    |solve [left;pose proof (Z.mod_pos_bound (-(a+n)) 8 ltac:(lia));unfold q,n,Callee6a.AM_STK,ABase.AMALLOC_STACK in *;lia]
    |solve [pose proof (Z.mod_pos_bound (-(a+n)) 8 ltac:(lia));unfold q,n,HIGHMEM_LO,Callee6a.AM_STK,ABase.AMALLOC_STACK,ABase.AIMG_HI in *;lia]].
Qed.

Definition alloc_regs q gp tp p last fd path g n ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR (wz (AddrAUS.f_gz_open+0x408)) (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (wz (U.oflag_base g))
    (wz ret) a1 a2 a3 a4 a5 a6 a7 (wz (p+24)) fd path (wz last) (wz p) (wz n)
    (wz SHB) (wz (U.gm_flags g)) (wz Table.jt_base) (wz 7247) t3 t4 t5 t6.

Lemma walk R (Q : machine_state->Prop) m q lo gp tp p last fd a gm x1 x2 scratch F fc str slack :
  A_strlenA.strlen_okA R m q a str slack -> lo<=q-Callee6a.AM_STK ->
  (forall t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1,
    munch [(lo,q)] m m1 -> wmono psegsAUS m m1 -> (forall x, m x<>None -> m1 x<>None) -> mem_inv psegsAUS m1 ->
    evtF psegsAUS R Q (MS (alloc_regs q gp tp p last fd (wz a) gm (Z.of_nat (length str)+1) (Z.of_nat (length str)+1)
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz AddrAUS.f_tramp_malloc) fc None m1 (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (Finish.final_regs q gp tp p last fd (wz a) gm x1 x2 scratch) F
      (wz (AddrAUS.f_gz_open+0x3f0)) fc None m (seg_rom psegsAUS)).
Proof.
  intros call room next. pose proof call as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & high & upper & zero & _ & _ & img & _).
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold HIGHMEM_LO,Callee6a.AM_STK in *;lia).
  unfold Finish.final_regs. do 3 zstep.
  eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s:=a) (str:=str) (slack:=slack).
  - now rewrite wordq.
  - reflexivity.
  - intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 kept.
    rewrite wordq in kept. pose proof (GzErrorMsgPre2SAU.gea_strlen_chgA m m1 lo q Callee6a.AM_STK kept zero
      (Z.le_refl _) room high upper) as chg.
    pose proof (GzErrorCaseDPathSAU.gecdo_chg_munchA _ _ _ _ chg) as writes.
    replace (ret_pc (wz (AddrAUS.f_gz_open+0x3fc))) with (wz (AddrAUS.f_gz_open+0x3fc)) by (apply bv_eq;vm_compute;reflexivity).
    do 3 zstep. eapply next;[exact writes|exact (proj1 chg)|exact (proj1 (proj2 (proj2 kept)))|exact (proj2 (proj2 (proj2 kept)))].
Qed.
End Length.
