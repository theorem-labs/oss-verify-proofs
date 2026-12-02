(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzCallA GzOpenSA
  GzDpostSeqA GzDpostMonoA GzMallocCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA Callee6a CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenAfterA GzipOpenReturnA GzipOpenStringA
  GzipModeFinishA Gz_initProofSA GzipOpenLengthA GzipOpenAllocateA GzErrPathBr2A GzErrorCaseDPathSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module Str := GzipOpenStringA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Len := GzipOpenLengthA.
Module Alloc := GzipOpenAllocateA.
Section Second.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
#[local] Abbreviation site := (AddrAS.f_gz_open+0x408).
#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Lemma consecutive D sp tp L R R1 R2 lb lbl lbl1 lbl2 fk lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 :
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  post D sp tp L R1 lb lbl1 fk (fun _=>False) lo m1 st2 d2 m2 lbl2 fc2 B R2 ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m2 lbl2 fc2 B R2.
Proof.
  intros first second. eapply (GzDpostMonoA.gz_call_post_monoA psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_apres_monoA AI)).
  - exact (GzDpostSeqA.gz_call_post_transA psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA
    C.gzc_glob_shzA (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI) (C.gzc_apres_listA AI)
    D sp tp L R R1 R2 lb lbl lbl1 lbl2 fk _ _ lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 first second).
  - tauto.
Qed.

Lemma state_block L R st (blocks : list ABase.ablock) m pid p : H.AHEAP AI L R st blocks m ->
  In (ABase.HB pid p 248) blocks -> gz_blkA m p /\ gz_fpA R p.
Proof.
  intros heap listed. pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (low & _ & high).
  cbn [ABase.ab_addr ABase.ab_size] in low,high. unfold ABase.AIMG_HI in low. pose proof (@ATOP_hi rc).
  destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap listed) as (_ & (region & _ & _ & a16) & data & _ & shadow & _).
  assert (a8 : p mod 8=0) by (Z.div_mod_to_equations;lia).
  destruct (GzErrPathBr2A.hblk_winA AI _ _ _ _ _ _ _ _ 248 heap listed ltac:(lia)) as [(am & _) shbuf].
  split.
  - refine (conj a8 (conj _ _)).
    + apply GlobShzA.shz0_of_shz8A; first [eassumption|reflexivity|lia|idtac].
      eapply (ShzHeapA.shz_of_ablock_any _ _ p 248); first [eassumption|lia].
    + unfold amem_rng in *;destruct am;[left|right];lia.
  - split;[exact data|]. rewrite nshz_248 by lia.
    unfold CalleeF6a.win_shad_rng in shbuf. eapply rng_sub; [exact shbuf| |].
    all: unfold shadow_of,AsanEmbed.shad,SHB,AsanEmbed.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia;
      change (2^3) with 8;cbn;Z.div_mod_to_equations;lia.
Qed.

Definition returned D sp gp tp F fc fd path gm last n p L R m lb lbl fk lo B R1 st1 d1 fresh fields frame
    (v : option (Prog.blk*(Z->Z))*DSA) st2 R2 ms :=
  let '(alloc,d2) := v in let q:=bv_unsigned sp-176 in
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m2 lbl2 a mlen,
    ms=MS (Len.alloc_regs q gp tp p last fd path gm n a t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      F (wz site) fc None m2 (seg_rom psegsAS) /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 mlen (fresh::lbl) fc B R1 /\
    post D sp tp L R1 lb (fresh::lbl) fk (fun _=>False) lo mlen st2 d2 m2 lbl2 fc B R2 /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m2 lbl2 fc B R2 /\
    GzCallA.gz_bkeepA d1 d2 (fresh::lbl) (fun _=>False) /\ GzCallA.gz_lkeepA d1 d2 (fresh::lbl) lbl2 /\
    GzMallocCalleeSA.malloc_resA n d1 (fresh::lbl) alloc a d2 lbl2 m2 /\
    gz_blkA m2 p /\ gz_fpA R2 p /\ rw_cells psegsAS m2 p fields /\ rw_cells psegsAS m2 q frame.

Lemma allocate D T L R R1 m m1 st st1 d d1 lb lbl fk lo B fresh p pid base capacity a path fdw gm last x1 x2 scratch
    ra sp gp tp F fc fields frame :
  let q:=bv_unsigned sp-176 in let n:=Z.of_nat (length path)+1 in
  176+ABase.AMALLOC_STACK<=D -> 2<=T -> n<=ABase.AREQMAX ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc B R1 ->
  DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
  DState.d_alloc_n d1=DState.d_alloc_n d+1 ->
  LibBlkMapA.ab3_addr fresh=p -> LibBlkMapA.ab3_size fresh=248 ->
  In (ABase.HB pid base capacity) (GzCallA.gz_blocksA lb lbl fk) -> base<=a -> a+n<=base+capacity ->
  bytes_at psegsAS m a (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) path ->
  rw_cells psegsAS m1 p fields -> Z.of_nat (cells_size fields)=248 ->
  rw_cells psegsAS m1 q frame -> Z.of_nat (cells_size frame)=176 ->
  ImplA.implMDA R1 (Alloc.model resv n d1) st1
    (returned D sp gp tp F fc fdw (wz a) gm last n p L R m lb lbl fk lo B R1 st1 d1 fresh fields frame)
    (MS (GzipModeFinishA.final_regs q gp tp p last fdw (wz a) gm x1 x2 scratch) F
      (wz (AddrAS.f_gz_open+0x3f0)) fc None m1 (seg_rom psegsAS)).
Proof.
  intros q n deep ticks size entry locale prior sched config timer address cap pathlive low high bytes chars fields1 field_len frame1 frame_len.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) (_ & _ & even & _ & _ & _ & _ & older & limit & _ & _ & _ & rows & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof prior as [(_ & _ & stack & _ & heap1 & _) _].
  assert (self : In (GzCallA.to_ablockS fresh) (GzCallA.gz_blocksA lb (fresh::lbl) fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 self) as (pmin & _ & ptop).
  change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr fresh) in pmin.
  change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=ATOP) in ptop.
  rewrite address,cap in ptop. rewrite address in pmin. unfold GzCallA.GZA_PAGE in floor.
  destruct (Len.heap resv D T L R R1 m m1 st st1 d d1 lb lbl fk ra sp tp fc lo B fresh pid base capacity a path deep entry prior pathlive low
    ltac:(rewrite length_map;exact high) bytes chars) as (slack & call).
  pose proof (@ATOP_lo rc) as atoplo. pose proof (@ATOP_hi rc) as atophi.
  assert (imglo : AddrAS.img_hi<=lo) by (unfold ABase.AIMG_HI in pmin;lia).
  apply Gz_initProofSA.gziA_implMDA_prefix. eapply Len.walk with (lo:=lo);[exact call|unfold q,Callee6a.AM_STK,ABase.AMALLOC_STACK in *;lia|].
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mx writes writable defined inv. rewrite length_map.
  assert (stackx : stk psegsAS mx lo (bv_unsigned sp)) by (eapply GzErrorCaseDPathSA.gecdo_stk_definedA;eassumption).
  assert (priorx : post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 mx (fresh::lbl) fc B R1).
  { eapply GzipOpenAfterA.written; [exact entry|exact prior|unfold ABase.AMALLOC_STACK in deep;lia|exact writes|exact writable|exact inv|exact stackx|].
    intros x off. cbn [outside] in *;unfold q;lia. }
  destruct (GzipOpenAfterA.next resv D T D 1 L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 mx
    (fresh::lbl) fc ra entry locale priorx ltac:(unfold ABase.AMALLOC_STACK in deep;lia) even sched config ltac:(lia) ltac:(lia)) as [current _].
  assert (framex : rw_cells psegsAS mx q frame).
  { eapply rw_cells_transport; [exact frame1|exact writes|exact writable|cbn [disjoint_from];lia]. }
  assert (fieldsx : rw_cells psegsAS mx p fields).
  { eapply rw_cells_transport; [exact fields1|exact writes|exact writable|cbn [disjoint_from];lia]. }
  assert (bound_reg : bv_unsigned (wz (GzOpenWalkU.gm_flags gm))<=q).
  { assert (small : 0<=GzOpenWalkU.gm_flags gm<=526336) by (unfold GzOpenWalkU.gm_flags;
      destruct (GzStateS.gm_cloexec gm),(GzStateS.gm_nonblock gm);split;apply Z.leb_le;reflexivity).
    rewrite unsigned_lit by lia;unfold q,ABase.AMALLOC_STACK in *;lia. }
  apply evtF_done. eapply ImplAKit.implMDA_mono.
  - unfold Len.alloc_regs. eapply (Alloc.pushed resv n 176 D 1 _ _ _ _ _ _ _ _ _ site ra).
    all: first [exact current|exact deep|exact (proj1 (stk_split _ _ lo q _ stackx ltac:(unfold q,ABase.AMALLOC_STACK in *;lia)))
      |exact inv|apply munch_refl|apply wmono_refl|solve [split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity]
      |reflexivity|discriminate|solve [unfold n;lia]|idtac].
    exists []. split; [apply ABase.uc_stop;lia|]. split; [cbn;lia|]. apply ArmStmtSA.atraces_inA;[exact rows|vm_compute;tauto].
  - intros [v d2] st2 R2 ms2 (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m2 & lbl2 & va &
        -> & inner & bk2 & lk2 & res).
    destruct (GzipOpenReturnA.caller resv 176 D 1 L R1 R2 mx mx m2 st1 st2 d1 d2 lb (fresh::lbl) lbl2 fk
      ra sp tp fc fc lo B frame ltac:(lia) eq_refl deep frame_len current (munch_refl _ _) (wmono_refl _ _) framex inner) as [frame2 cpost].
    assert (fields2 : rw_cells psegsAS m2 p fields).
    { eapply (Str.cells resv) with (bk:=GzCallA.to_ablockS fresh); [exact current|exact cpost|exact self| | |exact fieldsx].
      - change (LibBlkMapA.ab3_addr fresh<=p);lia.
      - change (p+Z.of_nat (cells_size fields)<=LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh);lia. }
    pose proof cpost as [(_ & _ & _ & _ & heap2 & _ & _ & _ & _ & _ & keep & _) _].
    destruct (keep fresh (or_introl eq_refl)) as [listed|impossible]; [|exfalso;apply (impossible p);rewrite address,cap;lia].
    assert (hb : In (ABase.HB (fst (fst fresh)) p 248) (GzCallA.gz_blocksA lb lbl2 fk)).
    { rewrite <-address,<-cap. change (In (GzCallA.to_ablockS fresh) (GzCallA.gz_blocksA lb lbl2 fk)).
      apply in_or_app;left;apply in_map;apply in_or_app;right;exact listed. }
    destruct (state_block _ _ _ _ _ _ _ heap2 hb) as [block2 fp2].
    exists u0,u1,u2,c1,c2,c3,c4,c5,c6,c7,u3,u4,u5,u6,m2,lbl2,va,mx.
    replace (ret_pc (wz site)) with (wz site) by (apply bv_eq;vm_compute;reflexivity).
    repeat (split; [first [reflexivity|eassumption|exact (consecutive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ priorx cpost)]|]).
    exact frame2.
Qed.
End Second.
