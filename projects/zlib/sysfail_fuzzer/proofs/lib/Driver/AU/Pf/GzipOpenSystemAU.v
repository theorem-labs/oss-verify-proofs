(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzDpostSeqAU TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzCloseRInstAU SAU_S09_E_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeIF6a.
Import ListNotations.
Local Open Scope Z_scope.
Module Sys := TrampSysStmt2SAU.
Module P := TrampSysStmt.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section System.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).



Lemma inside D T depth L R st d lb lbl fk lo B ra sp tp fc m site :
  176+depth<=D -> 0<depth -> 0<=T -> 0<=site<2^47 -> site mod 2=0 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  pre depth 0 L R m st d lb lbl fk (wz site) (wz (bv_unsigned sp-176)) tp fc lo B.
Proof.
  intros deep positive ticks bounds even entry.
  pose proof entry as [(_ & _ & _ & _ & _ & sy & _ & _ & floor & inv & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy) as (_ & stack & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)
    (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T).
  all: first [exact entry|assumption|solve [rewrite unsigned_lit by lia;assumption]|solve [replace (bv_unsigned sp-(bv_unsigned sp-176)) with 176 by ring;reflexivity]
    |solve [split; [apply wmono_refl|reflexivity]]|solve [apply (proj1 (stk_split _ _ lo (bv_unsigned sp-176) _ stack ltac:(lia)))]|lia].
Qed.

Lemma interceptor D T L R st d lb lbl fk lo B ra sp tp fc m :
  0<D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  Sys.sys_icpt_preA D m R sp lo /\
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) /\ rng R lo (bv_unsigned sp-lo) /\
  rng R (C.gzc_errno_addrA tp) 4 /\ amem_rng (C.gzc_errno_addrA tp) 4.
Proof.
  intros pos [(heap & _ & _ & _ & sb & sy & _ & _ & floor & _ & rt & glob & zero & _ & (stack & _ & image & shade) & _)
    (thread & alg & _ & _ & B47 & _ & _ & _ & _ & _ & _ & upper & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy) as (_ & _ & room). pose proof (@ATOP_lo rc).
  unfold GzCallAU.GZA_PAGE in floor. split.
  - refine (conj _ (conj _ (conj _ (conj alg (conj zero (conj _ (conj _ _))))))).
    + lia.
    + unfold HIGHMEM_LO;lia.
    + lia.
    + first [exact rt|exact (proj1 rt)].
    + eapply SAU_S09_E_proof.rt_imem_of_aheapSAU;exact heap.
    + apply SAU_S09_E_proof.sys_asan_ofSAU; first [assumption|
        destruct glob as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys_zero & _) & _);exact sys_zero].
  - split;[exact image|]. split;[eapply rng_sub;[exact stack|lia|lia]|]. rewrite thread.
    split;[eapply rng_sub;[exact image|apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity]|].
    apply C.gzc_errno_amemA;first [apply Z.leb_le;reflexivity|split;apply Z.leb_le;reflexivity].
Qed.

Lemma strip_shadow_writes sp dep m m' W :
  0<=bv_unsigned sp-dep -> 0<dep -> bv_unsigned sp<=2^47 ->
  stk_shz0 psegsAUS m (bv_unsigned sp) dep -> stk_shz0 psegsAUS m' (bv_unsigned sp) dep ->
  munch (Sys.stk_shadow_ivlA sp dep::W) m m' -> munch W m m'.
Proof.
  intros low pos high clean clean' writes x out.
  unfold Sys.stk_shadow_ivlA in writes. set (p:=bv_unsigned sp-dep) in *.
  set (a:=shadow_of p) in *. set (n:=nshz p dep) in *.
  destruct (Z_lt_ge_dec (bv_unsigned x) a) as [before|after]; [apply writes;cbn [outside app] in *;intuition lia|].
  destruct (Z_lt_ge_dec (bv_unsigned x) (a+Z.of_nat n)) as [here|beyond]; [|apply writes;cbn [outside app] in *;intuition lia].
  unfold stk_shz0,shz0,u8ro in clean,clean'. fold p a n in clean,clean'.
  destruct clean as (_ & _ & at0). destruct clean' as (_ & _ & at1).
  set (i:=Z.to_nat (bv_unsigned x-a)).
  assert (iz : Z.of_nat i=bv_unsigned x-a) by (apply Z2Nat.id;lia).
  assert (iv : (i<length (repeat (Z_to_bv 8 0) n))%nat) by (rewrite repeat_length;lia).
  specialize (at0 i iv). specialize (at1 i iv).
  replace (a+Z.of_nat i) with (bv_unsigned x) in at0,at1 by lia.
  unfold wa in at0,at1. rewrite Z_to_bv_bv_unsigned in at0,at1.
  assert (off : bv_unsigned x+1<=AddrAUS.img_lo \/ AddrAUS.img_hi<=bv_unsigned x).
  { right. unfold a,shadow_of,SHB in *. rewrite Z.shiftr_div_pow2 in * by lia;change (2^3) with 8 in *;Z.div_mod_to_equations;lia. }
  rewrite (ref_mrd_overlay m x off) in at0. rewrite (ref_mrd_overlay m' x off) in at1. congruence.
Qed.

Lemma strip_shadow sp dep tp m m' :
  0<=bv_unsigned sp-dep -> 0<dep -> bv_unsigned sp<=2^47 ->
  stk_shz0 psegsAUS m (bv_unsigned sp) dep -> stk_shz0 psegsAUS m' (bv_unsigned sp) dep ->
  munch ([(bv_unsigned sp-dep,bv_unsigned sp);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);
    Sys.stk_shadow_ivlA sp dep]++[P.errno_ivl tp]) m m' ->
  munch [(bv_unsigned sp-dep,bv_unsigned sp);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);P.errno_ivl tp] m m'.
Proof.
  intros low pos high clean clean' writes. eapply strip_shadow_writes;[exact low|exact pos|exact high|exact clean|exact clean'|].
  intros x out;apply writes;unfold Sys.stk_shadow_ivlA,P.errno_ivl in *;cbn [outside app] in *;tauto.
Qed.

Lemma restore D T dep L R st d lb lbl fk lo B ra sp tp fc m m' q sy en :
  0<dep -> lo<=q-dep -> q<=bv_unsigned sp ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  munch [(q-dep,q);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);P.errno_ivl tp] m m' ->
  wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
  C.gzc_sys_cellsA m' sy -> rw_cells psegsAUS m' (C.gzc_errno_addrA tp) [C4 (wz en)] ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st
    (DState.sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy) en)) m' lbl fc B R.
Proof.
  intros pos room ceiling entry writes writable inv stack cells errno.
  eapply (GzCloseRInstAU.gzc_sys_postA AI AInstanceIshzSAU.AI_SA_free_ishz ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)) with (ra:=ra) (T:=T) (s':=sy) (e':=en).
  all: first [eassumption|reflexivity|exact GlobalShadowAU.gs_frame_AI_SA
    |solve [rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]
    |solve [rewrite AInstanceFSAU.AI_SA_aci;split;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|idtac].
  constructor; [left;cbn;lia|]. constructor;[right;right;left;split;[apply Z.ltb_lt;reflexivity|auto]|].
  constructor;[right;right;right;split;reflexivity|constructor].
Qed.
End System.
