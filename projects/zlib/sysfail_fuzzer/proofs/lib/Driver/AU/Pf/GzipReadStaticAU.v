(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzReadSAU GzRepsCAU GzStateAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferSourceAU GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation image := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation buffer := (GzReadSAU.buf_preA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA).

Section Static.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun l => AMalloc_iface.aresv_ok l resv) depth ticks).

Local Notation io := AddrAUS.d_sc_io.
Local Lemma off_runtime x : io<=x<io+32769 ->
  ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (wz GzCallInstSAU.gzc_RATPA) x.
Proof.
  intros within. exact (GzArmCallFsAU.xoffb_ok io 32769 x eq_refl within).
Qed.



Lemma arguments_at L R m st d lb lib fk ra sp tp fc lo B p g offset n remaining bytes :
  let len:=Z.of_nat n in let dest:=io+offset in
  pre L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  rw_cells image m dest [CB remaining bytes] ->
  0<=offset -> 0<len -> offset+len<=32769 -> (n<=remaining)%nat ->
  buffer p g dest len m (bmapA (DState.d_blocks d) lib) tp /\
  (forall x,dest<=x<dest+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) /\
  rng R dest len /\ Callee6a.asan_win m dest len /\ CalleeF6a.win_shad_rng R dest len.
Proof.
  cbv zeta. intros orig hand cells width pos room_size fits.
  pose proof orig as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & _ & _ & globals & _ & _ & (_ & _ & img_range & shad) & _) (thread & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as top.
  pose proof (BufferSourceAU.image_geometry_at false R m offset (Z.of_nat n) width pos room_size img_range shad globals) as (clean & win & fr & wr).
  change (BufferSourceAU.ptr false) with io in *.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  destruct hand as [[rep _] owned].
  pose proof rep as (pa & ma & ia & oa & nx & s0 & jk & hw & ef & rs & fn & ni & no & ao
        & pad & pad2 & zr1 & zr2 & (self & sm & loc & sz) & _).
  assert (above:forall b k,In b (gz_blks g) -> lm b=Some k -> io+32769<=ab3_addr k).
  { intros b k member mapped.
    pose proof (GzStateAU.gz_in_heapA_blk lm g lib b k owned member mapped) as listed.
    assert (present:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp present) as (img & _).
    change (ABase.AIMG_HI<=ab3_addr k) in img. assert (io+32769<=ABase.AIMG_HI) by (apply Z.leb_le;reflexivity). lia. }
  split.
  - split.
    + rewrite Nat2Z.id. exists (firstn n bytes). apply (proj1 (ArmLocalKitSA.rw_cells_CB_split3LK m (io+offset) remaining n 0 bytes ltac:(lia) cells)).
    + split;[intros _;split;[exact clean|left;unfold SHB;lia]|]. intros x inside.
      change (io+offset<=x<io+offset+Z.of_nat n) in inside. split;[|rewrite thread;apply off_runtime;lia].
      intros [state|(b & k & member & _ & mapped & within)].
      * specialize (above _ _ (or_introl eq_refl) sm);lia.
      * specialize (above _ _ member mapped);lia.
  - split;[intros x inside;left;lia|]. exact (conj fr (conj win wr)).
Qed.

Lemma arguments F L R m st d lb lib fk ra sp tp fc lo B p g n :
  let len:=Z.of_nat n in
  pre L R m st d lb lib fk ra sp tp fc lo B -> ArmStmtSAU.fpA F R ->
  ArmStmtSAU.sbufs_cellsA m -> handle m d lib p g -> 0<len<=32769 ->
  buffer p g io len m (bmapA (DState.d_blocks d) lib) tp /\
  (forall x,io<=x<io+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) /\
  rng R io len /\ Callee6a.asan_win m io len /\ CalleeF6a.win_shad_rng R io len.
Proof.
  cbv zeta. intros orig fp ((bytes & cells) & _) hand width.
  pose proof (arguments_at L R m st d lb lib fk ra sp tp fc lo B p g 0 n 32769%nat bytes) as at_base.
  rewrite Z.add_0_r in at_base. apply at_base;try assumption;try lia.
  apply Nat2Z.inj_le. change (Z.of_nat n<=32769). exact (proj2 width).
Qed.
End Static.
