(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU ArmStmtSAU GzOpenSAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseKitAU LookFreeNullAU GzipOpenFreeAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Release.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Definition pointer b (d : DSA) lbl addr n : Prop :=
  match b with
  | Some id => exists pid, LibBlkMapA.bmapA (DState.d_blocks d) lbl id=Some (pid,addr,n)
  | None => addr=0
  end.

Lemma allocated n d lbl r a d' lbl' m' :
  GzMallocCalleeSAU.malloc_resA n d lbl r a d' lbl' m' ->
  pointer (option_map fst r) d' lbl' a n.
Proof.
  destruct r as [[id bytes]|];[|intros (zero & _);exact zero].
  intros (_ & _ & _ & _ & [[pid base] size] & junk & -> & base_eq & size_eq & -> & _).
  change (base=a) in base_eq. change (size=n) in size_eq. subst base size.
  exists pid. cbn [DState.d_blocks DState.sd_t DState.sd_blocks DState.sd_alloc_n LibBlkMapA.bmapA].
  rewrite N.eqb_refl. reflexivity.
Qed.

Local Lemma lookup_member bl lbl b k : LibBlkMapA.bmapA bl lbl b=Some k -> In b (map fst bl).
Proof.
  revert lbl; induction bl as [|[x pn] bl ih]; intros [|head rest] have;try discriminate.
  cbn [LibBlkMapA.bmapA] in have. cbn [map fst].
  destruct (N.eqb_spec x b) as [eq|ne];[left;exact eq|right;exact (ih rest have)].
Qed.

Lemma earlier n d lbl r a d' lbl' m' b k :
  LibBlkMapA.bmapA (DState.d_blocks d) lbl b=Some k ->
  GzMallocCalleeSAU.malloc_resA n d lbl r a d' lbl' m' ->
  List.NoDup (map fst (DState.d_blocks d')) ->
  LibBlkMapA.bmapA (DState.d_blocks d') lbl' b=Some k.
Proof.
  intros before. destruct r as [[id bytes]|];[|intros (_ & -> & ->) _;exact before].
  intros (_ & _ & _ & _ & block & junk & -> & base & size & -> & _) unique.
  cbn [DState.d_blocks DState.sd_t DState.sd_blocks DState.sd_alloc_n map fst] in unique.
  apply NoDup_cons_iff in unique as [fresh _].
  cbn [DState.d_blocks DState.sd_t DState.sd_blocks DState.sd_alloc_n LibBlkMapA.bmapA].
  destruct (N.eqb_spec id b) as [->|ne];[exfalso;apply fresh;exact (lookup_member _ _ _ _ before)|exact before].
Qed.

Definition after b (d : DSA) := match b with
  | Some id=>DState.sd_blocks d (ZHooksD.blk_remove id (DState.d_blocks d))
  | None=>d end.
Definition labels b (d : DSA) lbl := match b with
  | Some id=>LibBlkMapA.lremA id (DState.d_blocks d) lbl
  | None=>lbl end.
Definition window (b : option N) addr n x := match b with
  | Some _ => addr<=x<addr+n | None=>False end.

Lemma release b addr n D T site frame cells ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B :
  let q := bv_unsigned sp-frame in
  0<=frame -> frame mod 16=0 -> frame+ABase.AFREE_STACK<=D -> Z.of_nat (cells_size cells)=frame ->
  4096<=site<2^47 -> site<>ABase.AFREE_PC -> In [ABase.AFREE_PC;site] (ABase.al_U L) ->
  bv_unsigned s0<=q -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pointer b d lbl addr n ->
  rw_cells psegsAUS m q cells ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk => GzReadM.gz_free_opt hk b) d) st
    (fun result st' R' ms' => result=(tt,after b d) /\
      exists u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 m',
        ms'=MS (mkR (wz site) (wz q) gp tp u0 u1 u2 s0 s1 c0 c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          u3 u4 u5 u6) F (ret_pc (wz site)) fc None m' (seg_rom psegsAUS)
      /\ post D sp tp L R lb lbl fk (window b addr n) lo m st' (after b d) m' (labels b d lbl) fc B R'
      /\ rw_cells psegsAUS m' q cells)
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz addr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)).
Proof.
  intros q framepos align depth size ra_range other row unwind entry live saved.
  destruct b as [id|].
  - destruct live as (pid & lookup).
    apply (GzCloseKitAU.gzk_run_eqAU resv R _
      (fun hk => ZIface.sbind (ZHooksS.gh_free hk id) (fun _=>ZIface.sret tt))).
    + reflexivity.
    + exact (GzipOpenFreeAU.release resv tt id D T site frame cells ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B pid addr n
        framepos align depth size ra_range other row unwind entry lookup saved).
  - change (addr=0) in live. subst addr.
    eapply ImplAKit.implMDA_mono.
    + exact (LookFreeNullAU.release resv D T site frame cells ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B
        framepos align depth size ra_range other row unwind entry saved).
    + intros result st' R' ms (-> & -> & -> & ret). exact (conj eq_refl ret).
Qed.
End Release.
