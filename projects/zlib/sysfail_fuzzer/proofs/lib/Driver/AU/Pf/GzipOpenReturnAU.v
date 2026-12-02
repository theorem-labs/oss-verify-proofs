(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzMallocCalleeSAU GzDpostSeqAU GzStateKeepAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Heap := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Return.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (Heap.AHEAP AI)
  C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
#[local] Abbreviation cpost := (@GzMallocCalleeSAU.cpostA rc (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma caller_with_effect callee X frame D T L R R' m m1 m2 st st' d d' lb lbl lbl' fk ra sp tp fc fc' lo B cells :
  let q := bv_unsigned sp-frame in
  0 < frame -> frame mod 16 = 0 -> 0 < callee -> callee mod 8 = 0 -> frame+callee <= D -> Z.of_nat (cells_size cells)=frame ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  munch [(q,bv_unsigned sp)] m m1 -> wmono psegsAUS m m1 -> rw_cells psegsAUS m1 q cells ->
  (forall a, q<=a<bv_unsigned sp -> ~ X a) ->
  (forall a, bv_unsigned sp-D<=a<bv_unsigned sp -> ~ X (shadow_of a)) ->
  cpost callee (wz q) tp L R lb lbl fk X lo m1 st' d' m2 lbl' fc' B R' ->
  rw_cells psegsAUS m2 q cells /\ cpost D sp tp L R lb lbl fk X lo m st' d' m2 lbl' fc' B R'.
Proof.
  intros q pos alg depthpos calign deep size entry mu wm saved outside shadow inner.
  pose proof entry as [(_ & _ & _ & _ & low & sys & _ & _ & page & _ & _ & _ & zero & writable & _ & _)
    (rtp & alignment & _ & _ & upper & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  pose proof GzRdOpsNrPfAU.atop_geoA as (high & image).
  unfold GzCallAU.GZA_PAGE,ABase.AMALLOC_STACK in *.
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  assert (chg : GzCallAU.gz_stk_chgA psegsAUS q (bv_unsigned sp) m m1)
    by (eapply (GzEntryKitAU.gz_chg_of_munchA m m1 q (bv_unsigned sp) frame); [unfold q;lia|lia|exact mu|exact wm]).
  assert (preserve : forall a, q<=a<bv_unsigned sp ->
    m2 (wa a)=m1 (wa a) /\ (wview psegsAUS m1 (wa a)<>None -> wview psegsAUS m2 (wa a)<>None)).
  { intros a inside.
    apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
      callee (wz q) tp L R R' lb lbl lbl' fk X lo B m1 m2 st' d' fc' a inner).
    - rewrite wordq; lia.
    - lia.
    - exact (outside a inside).
    - rewrite rtp. intros changed. pose proof (C.gzc_xsys_belowA _ changed). unfold q in *;lia. }
  assert (restored : rw_cells psegsAUS m2 q cells).
  { eapply GzStateKeepAU.rw_cells_agree_wkA; [exact saved| |]; intros a range; rewrite size in range.
    - apply (proj2 (preserve a ltac:(unfold q in *;lia))).
    - apply (proj1 (preserve a ltac:(unfold q in *;lia))). }
  split; [exact restored|]. pose proof inner as ((_ & inv & _) & _).
  assert (block : stk psegsAUS m2 q (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cells)) by (rewrite size;unfold q;ring).
    exact (stk_of_rw_cells psegsAUS m2 q cells restored). }
  assert (sh1 : GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sp-D) D).
  { eapply (GzDpostSeqAU.shok_chgA psegsAUS q (bv_unsigned sp) m m1).
    all: first [exact chg|exact (conj zero writable)|unfold q;lia]. }
  assert (expanded : cpost (D-frame) (wz q) tp L R lb lbl fk X lo m1 st' d' m2 lbl' fc' B R').
  { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI)
      (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA (D-frame) callee).
    all: rewrite ?wordq.
    - lia.
    - lia.
    - unfold q. Z.div_mod_to_equations;lia.
    - unfold q;lia.
    - unfold q;lia.
    - exact rtp.
    - intros large. eapply GzDpostSeqAU.shok_sub; [exact sh1| | | | ]; unfold q in *;lia.
    - exact inner.
    - intros a inside. apply shadow;unfold q in *;lia. }
  apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) (C.gzc_aclientA AI)
    (C.gzc_aheap_frameA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI)
    C.gzc_rauxv_frameA C.gzc_sched_frameA C.gzc_rt_frameA C.gzc_glob_frameA C.gzc_sys_pre_lawA
    (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI)
    (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
    D (D-frame) T L R m st d lb lbl fk ra sp (wz q) tp fc fc' lo B m1 m2 m2
    X X st' d' lbl' R' entry); rewrite ?wordq.
  all: first [exact chg|exact expanded|exact inv|exact block|tauto|solve [intros a inside;apply shadow;unfold q in *;lia]|solve [unfold q;lia]
    |solve [unfold q;Z.div_mod_to_equations;lia]|solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.

Lemma caller frame D T L R R' m m1 m2 st st' d d' lb lbl lbl' fk ra sp tp fc fc' lo B cells :
  let q := bv_unsigned sp-frame in
  0 < frame -> frame mod 16 = 0 -> frame+ABase.AMALLOC_STACK <= D -> Z.of_nat (cells_size cells)=frame ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  munch [(q,bv_unsigned sp)] m m1 -> wmono psegsAUS m m1 -> rw_cells psegsAUS m1 q cells ->
  cpost ABase.AMALLOC_STACK (wz q) tp L R lb lbl fk (fun _=>False) lo m1 st' d' m2 lbl' fc' B R' ->
  rw_cells psegsAUS m2 q cells /\ cpost D sp tp L R lb lbl fk (fun _=>False) lo m st' d' m2 lbl' fc' B R'.
Proof.
  intros q pos aligned enough size entry changed mono saved result.
  eapply caller_with_effect with (callee:=ABase.AMALLOC_STACK);
    first [eassumption|apply Z.ltb_lt;reflexivity|reflexivity|tauto].
Qed.

Lemma ranges frame D T L R R' m st d lb lbl fk ra sp tp fc lo B :
  0 <= frame <= D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  AFpZone.fpk L R R' ->
  lo+frame <= bv_unsigned sp /\ bv_unsigned sp <= 2^47 /\ AddrAUS.img_hi <= lo
  /\ rng R' AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) /\ rng R' (bv_unsigned sp-frame) frame.
Proof.
  intros room [(_ & _ & _ & _ & low & sys & _ & _ & page & _ & _ & _ & _ & _ & memory & _)
    (_ & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & top & _)] footprint.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & below).
  unfold GzCallAU.GZA_PAGE in page. pose proof GzRdOpsNrPfAU.atop_geoA as (_ & floor).
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R R' lo
    ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) ltac:(lia) footprint memory)
    as (stack & _ & image & _).
  refine (conj _ (conj _ (conj _ (conj image _)))); first [lia|eapply rng_sub;[exact stack|lia|lia]].
Qed.
End Return.
