(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzRepsCA GzStateA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSourceA GzipReadModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzErrorS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadTransferA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcRangeA GzipGetcBufferA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation image := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation heap := (H.AHEAP AI).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Section Static.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).

Local Notation io := AddrAS.d_sc_io.
Local Lemma off_runtime x : io<=x<io+32769 ->
  ~ GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (wz C.gzc_RATPA) x.
Proof.
  intros within [sys|[err|[block|ext]]].
  - change (0x652f00<=x<0x754b58) in sys. lia.
  - assert (io+32769<=C.gzc_errno_addrA (wz C.gzc_RATPA)) by (apply Z.leb_le;reflexivity). lia.
  - change (0x652ee8<=x<0x652ee8+24) in block. lia.
  - change (0x651ee4<=x<0x651ee4+4096) in ext. lia.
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
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as top.
  pose proof (BufferSourceA.image_geometry_at false R m offset (Z.of_nat n) width pos room_size img_range shad globals) as (clean & win & fr & wr).
  change (BufferSourceA.ptr false) with io in *.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  destruct hand as [[rep _] owned].
  pose proof rep as (pa & ma & ia & oa & nx & s0 & jk & hw & ef & rs & fn & ni & no & ao
        & pad & pad2 & zr1 & zr2 & (self & sm & loc & sz) & _).
  assert (above:forall b k,In b (gz_blks g) -> lm b=Some k -> io+32769<=ab3_addr k).
  { intros b k member mapped.
    pose proof (GzStateA.gz_in_heapA_blk lm g lib b k owned member mapped) as listed.
    assert (present:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp present) as (img & _).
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
  pre L R m st d lb lib fk ra sp tp fc lo B -> ArmStmtSA.fpA F R ->
  ArmStmtSA.sbufs_cellsA m -> handle m d lib p g -> 0<len<=32769 ->
  buffer p g io len m (bmapA (DState.d_blocks d) lib) tp /\
  (forall x,io<=x<io+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) /\
  rng R io len /\ Callee6a.asan_win m io len /\ CalleeF6a.win_shad_rng R io len.
Proof.
  cbv zeta. intros orig fp ((bytes & cells) & _) hand width.
  pose proof (arguments_at L R m st d lb lib fk ra sp tp fc lo B p g 0 n 32769%nat bytes) as at_base.
  rewrite Z.add_0_r in at_base. apply at_base;try assumption;try lia.
  apply Nat2Z.inj_le. change (Z.of_nat n<=32769). exact (proj2 width).
Qed.
Theorem read F L R m st d lb lib fk lo B p g n fuel skip_fuel fetch_fuel inflate_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let len:=Z.of_nat n in
  4368<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> ArmStmtSA.fpA F R ->
  ArmStmtSA.sbufs_cellsA m -> bv_unsigned a0=p -> handle m d lib p g ->
  gz_mode g=GZ_READ -> gz_skip g=0 -> 0<len<=gz_have g -> len<=32769 ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel len g) d) st
    (GzipReadModelA.returned st d R m lib p g io len lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom image)).
Proof.
  cbv zeta. intros deep orig fp buffers file hand mode skip take width.
  destruct (arguments F L R m st d lb lib fk ra sp tp fc lo B p g n orig fp buffers hand ltac:(lia))
    as (dst & outside & region & win & shadow).
  eapply GzipReadModelA.read; eassumption.
Qed.
End Static.
