(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzMallocCalleeSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzMallocCalleePfAU GlobalShadowAU GzRdOpsNrPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_tmallocF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Heap := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Allocation.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation base f := (f (Heap.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (Heap.AHEAP AI)
  C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
#[local] Abbreviation cpost := (@GzMallocCalleeSAU.cpostA rc (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Definition model n (d : DSA) :=
  ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk n) d.

Definition outcome n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m (d : DSA) lb lbl fk lo B
  (result : option (Prog.blk * (Z -> Z)) * DSA) st' R' ms' :=
  let '(r,d') := result in
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m' lbl' a,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz a) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ cpost ABase.AMALLOC_STACK sp tp L R lb lbl fk (fun _=>False) lo m st' d' m' lbl' fc B R'
    /\ GzCallAU.gz_bkeepA d d' lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d' lbl lbl'
    /\ GzMallocCalleeSAU.malloc_resA n d lbl r a d' lbl' m'.

Lemma entry_frame frame D T L R st d lb lbl fk lo B ra sp tp fc m :
  0 <= frame <= D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp) /\ lo+frame<=bv_unsigned sp /\ bv_unsigned sp<=2^47
  /\ AddrAUS.img_hi<=lo /\ rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)
  /\ rng R (bv_unsigned sp-frame) frame /\ shbase_ok psegsAUS m.
Proof.
  intros inside [(_ & _ & _ & _ & lower & sys & _ & _ & page & inv & rt & _ & _ & _ & fp & _)
    (_ & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & top & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  destruct fp as (all & _ & image & _). pose proof GzRdOpsNrPfAU.atop_geoA as (_ & floor).
  unfold GzCallAU.GZA_PAGE in page.
  refine (conj inv (conj stack (conj _ (conj _ (conj _ (conj image (conj _ (C.gzc_rt_shbase_lawA _ rt)))))))).
  all: first [lia |eapply rng_sub; [exact all|lia|lia]].
Qed.

Local Lemma allocator : base (@GzMallocCalleeSAU.malloc_spec_sAU_stmt rc) resv ABase.AMALLOC_STACK.
Proof.
  eapply GzMallocCalleePfAU.malloc_spec_of_trampAU.
  all: first [exact GlobalShadowAU.gs_frame_AI_SA |apply A_tmallocF.tramp_mallocA_ok
    |apply Z.le_refl |solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]
    |solve [rewrite AInstanceFSAU.AI_SA_aci; split; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]].
Qed.

Lemma pushed n frame D T L R st (d : DSA) lb lbl fk lo B site ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m m1 :
  let q := bv_unsigned sp-frame in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  frame + ABase.AMALLOC_STACK <= D -> 0 <= frame -> frame mod 16 = 0 -> 1 <= T ->
  4096 <= site < 2^47 -> site mod 2 = 0 -> site <> ABase.AMALLOC_PC -> 1 <= n <= ABase.AREQMAX ->
  bv_unsigned s0 <> q+8 ->
  munch [(q,bv_unsigned sp)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 -> stk psegsAUS m1 lo q ->
  (exists tr, ABase.uchain m1 (ABase.al_top L) ABase.AMALLOC_PC q (bv_unsigned s0) ABase.UDEPTH tr
    /\ (length tr <= 28)%nat /\ In (ABase.AMALLOC_PC :: site :: tr) (ABase.al_U L)) ->
  ImplA.implMDA R (model n d) st
    (outcome n (wz site) (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m1 d lb lbl fk lo B)
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_tramp_malloc) fc None m1 (seg_rom psegsAUS)).
Proof.
  intros q orig enough pos aligned tick pc even distinct valid separate changed mono inv stack (tr & chain & len & row).
  pose proof orig as [(_ & _ & _ & _ & lower & sys & _ & _ & page & _ & _ & _ & _ & _ & fp & _)
    (_ & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & top & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & space).
  pose proof GzRdOpsNrPfAU.atop_geoA as (_ & floor). unfold GzCallAU.GZA_PAGE in page.
  assert (address : bv_unsigned (wz q)=q) by (apply unsigned_lit; unfold q,ABase.AMALLOC_STACK in *; lia).
  assert (ret : bv_unsigned (wz site)=site) by (apply unsigned_lit; lia).
  assert (inner : pre ABase.AMALLOC_STACK 1 L R m1 st d lb lbl fk (wz site) (wz q) tp fc lo B).
  { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI)
        C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)
        (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T).
    - exact orig.
    - apply Z.ltb_lt; reflexivity.
    - unfold q; lia.
    - unfold q; lia.
    - unfold ABase.AMALLOC_STACK, q in *; lia.
    - replace (bv_unsigned sp-q) with frame by (unfold q;ring). exact aligned.
    - exact tick.
    - now rewrite ret.
    - split; [exact mono|]. intros x off. apply changed. split; [tauto|exact I].
    - exact inv.
    - exact stack. }
  eapply allocator; [apply unsigned_lit; unfold ABase.AREQMAX in valid;lia|exact valid| | | | |exact inner].
  - exists tr. left. rewrite address,ret. split; [unfold q;lia|]. exact (conj chain (conj len (conj row (proj1 fp)))).
  - now rewrite address.
  - rewrite ret; lia.
  - now rewrite ret.
Qed.
End Allocation.
