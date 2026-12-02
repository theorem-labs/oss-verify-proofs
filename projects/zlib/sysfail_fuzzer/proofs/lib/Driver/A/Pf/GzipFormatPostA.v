(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzRclientLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section FormatPost.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.

  #[local] Abbreviation cpostF :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  Hypothesis NONCLIENT : GzRclientLawsA.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis FRESH : GzRclientLawsA.GZA_ACLIENT_FRESH AHEAPS aclientS.

  Lemma after_block D L R R' (m stored finished : mem) st st' d' LB LBL LBL' FK fresh
    (sp tp : word) lo B (fc fc' : bv 32) (X : Z -> Prop) :
    (exists extra, Permutation (GzCallA.gz_blocksA LB LBL' FK)
      (GzCallA.to_ablockS fresh :: extra ++ GzCallA.gz_blocksA LB LBL FK)) ->
    AHEAPS L R (ModelA.psa_m st) (GzCallA.gz_blocksA LB LBL FK) m ->
    tp = Z_to_bv 64 RATPA -> ATOP + GzCallA.GZA_PAGE <= lo -> lo <= bv_unsigned sp - D ->
    0 <= D -> bv_unsigned sp <= B -> bv_unsigned sp <= 2^47 ->
    cpostF D sp tp L R LB LBL FK X lo m st' d' stored LBL' fc B R' ->
    munch [(lo,bv_unsigned sp);(LibBlkMapA.ab3_addr fresh, LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh)]
      stored finished -> wmono psegsAS stored finished ->
    mem_inv psegsAS finished -> stk psegsAS finished lo (bv_unsigned sp) -> frm0 fc' ->
    cpostF D sp tp L R LB LBL FK X lo m st' d' finished LBL' fc' B R'.
  Proof.
    intros [extra perm] heap0 thread floor room depth top ceiling ((fp & inv & stack & aux & heap & relation & keep & sys & errno &
      sched & retained & runtime & glob & zero & range) & flags & distinct & ids) stores writable inv' stack' flags'.
    set (old := GzCallA.gz_blocksA LB LBL FK) in *.
    set (current := GzCallA.gz_blocksA LB LBL' FK) in *.
    set (block := GzCallA.to_ablockS fresh) in *.
    assert (live : In block current).
    { apply (Permutation_in block (Permutation_sym perm)). now left. }
    pose proof (AMalloc_iface.AI_blocks_nodup AI L R' _ current stored heap) as unique.
    pose proof (Permutation_NoDup perm unique) as all_unique. apply NoDup_cons_iff in all_unique as [new_block _].
    pose proof (AMalloc_iface.AI_block_bounds AI L R' _ current stored block heap live) as (_ & nz & limit).
    change (LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= ATOP) in limit.
    assert (outside : forall a, LibBlkMapA.ab3_addr fresh <= a < LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh ->
        ~ aclientS old (bv_unsigned sp) a).
    { intros a inside. apply (FRESH L L R R' _ _ old current m stored fresh (bv_unsigned sp) a heap0 heap live inside); [|unfold GzCallA.GZA_PAGE in floor; lia].
      intros (b & member & at_b).
      assert (kept_b : In b (extra++old)) by (apply in_or_app;now right).
      assert (b_live : In b current) by (apply (Permutation_in b (Permutation_sym perm)); now right).
      assert (diff : block <> b) by (intros ->; exact (new_block kept_b)).
      pose proof (AMalloc_iface.AI_blocks_disjoint AI L R' _ current stored block b heap live b_live diff) as sep.
      change (LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= ABase.ab_addr b \/
                ABase.ab_addr b + ABase.ab_size b <= LibBlkMapA.ab3_addr fresh) in sep. lia. }
    assert (windows : GzCallA.gz_wr_okA current lo (bv_unsigned sp)
        [(lo,bv_unsigned sp);(LibBlkMapA.ab3_addr fresh,LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh)]).
    { constructor; [left; cbn; lia|]. constructor; [|constructor]. right. exists fresh. split; [exact live|cbn; lia]. }
    assert (frame : apresS old (bv_unsigned sp) (fun a => X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a) stored finished).
    { eapply NONCLIENT with (X := fun a => LibBlkMapA.ab3_addr fresh <= a < LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh).
      - eapply (W_APRES old lo (bv_unsigned sp) _ _ stored finished).
        + unfold GzCallA.GZA_PAGE in floor. lia.
        + intros b member. exact (proj2 (proj2 (AMalloc_iface.AI_block_bounds AI L R _ old m b heap0 member))).
        + exact stores.
        + exact writable.
        + constructor; [left; cbn; lia|]. constructor; [right; auto|constructor].
      - intros a changed. right. exact (outside a changed). }
    split; [|exact (conj flags' (conj distinct ids))].
    split; [exact fp|]. split; [exact inv'|]. split; [exact stack'|].
    split; [exact (W_RAUXV _ _ _ _ _ _ _ _ _ _ aux heap floor ceiling top stores writable windows)|].
    split; [exact (W_AHEAP _ _ _ _ _ _ _ _ _ heap floor ceiling stores writable windows)|].
    split; [exact relation|]. split; [exact (A_TRANS _ _ _ _ _ _ keep frame)|].
    split; [exact (W_SYS _ _ _ _ _ _ _ _ _ _ sys heap floor ceiling stores writable windows)|].
    split; [exact (W_ERRNO _ _ _ _ _ _ _ _ _ _ _ errno heap floor ceiling thread stores writable windows)|].
    split; [exact (W_SCHED _ _ _ _ _ _ _ _ _ _ sched heap floor ceiling stores writable windows)|].
    split; [exact retained|]. split; [exact (W_RT _ _ _ _ _ _ _ _ _ runtime heap floor ceiling stores writable windows)|].
    split; [exact (W_GLOB _ _ _ _ _ _ _ _ _ glob heap floor ceiling stores writable windows)|].
    exact (W_STKSH _ _ _ _ _ _ _ _ _ _ zero range heap floor ceiling room stores writable windows).
  Qed.

  Lemma after_format D L R R' (m stored finished : mem) st st' d' LB LBL FK fresh
    (sp tp : word) lo B (fc fc' : bv 32) (X : Z -> Prop) :
    AHEAPS L R (ModelA.psa_m st) (GzCallA.gz_blocksA LB LBL FK) m ->
    tp = Z_to_bv 64 RATPA -> ATOP + GzCallA.GZA_PAGE <= lo -> lo <= bv_unsigned sp - D ->
    0 <= D -> bv_unsigned sp <= B -> bv_unsigned sp <= 2^47 ->
    cpostF D sp tp L R LB LBL FK X lo m st' d' stored (fresh :: LBL) fc B R' ->
    munch [(lo,bv_unsigned sp);(LibBlkMapA.ab3_addr fresh, LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh)]
      stored finished -> wmono psegsAS stored finished ->
    mem_inv psegsAS finished -> stk psegsAS finished lo (bv_unsigned sp) -> frm0 fc' ->
    cpostF D sp tp L R LB LBL FK X lo m st' d' finished (fresh :: LBL) fc' B R'.
  Proof.
    intros. eapply (after_block D L R R' m stored finished st st' d' LB LBL (fresh::LBL) FK fresh sp tp lo B fc fc' X);
      try eassumption.
    exists []. unfold GzCallA.gz_blocksA. rewrite !map_app. cbn [map app]. rewrite <- !app_assoc.
    apply Permutation_sym, Permutation_middle.
  Qed.
End FormatPost.
