(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzipReadBufferedPrefix GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallA GzCallInstSA GzRepsCA GzWriteSA GzStateA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticCallA GzipGetcReadTraceA GzipUngetcCallA
  GzipReadInputsA BufferSourceA GzHeapWriteA GzipReadBufferPostA GzipReadPrefixHandleA GzipReadPrefixOutputA GzipReadBufferedPrefixA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Module Handle := GzipReadPrefixHandleA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tick := GzReadPW2.GZREAD_TICKS_W.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Theorem at_handle {rc:runConstT} resv D g n :
  4368<=D -> 0<n<=32768 -> gz_skip g=0 -> 0<gz_have g<n -> GzipReadBufferedPrefix.stops g ->
  GzipReadStaticCallA.at_handle resv D g n.
Proof.
  intros depth width skip short stops p address word size f sf fuel skips L R d st lb lib fk m ra sp gp tp
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    (file & -> & ->) pre rep owned (rh & wq & ui & msg & wb & copy & _) state (buffer & _) frame client.
  assert (positive:(0<GzReadM.GZ_RD_FUEL)%nat) by
    (assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia);lia).
  destruct f as [|f];[lia|].
  set (out:=GzipBufferedRead.bytes g (gz_have g)).
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (out,Handle.returned g) d st).
  { cbn [fst snd]. rewrite Handle.model_result. apply GzipReadBufferedPrefix.read;first [assumption|lia]. }
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  assert (owned':gz_in_heapA lm g lib).
  { destruct owned as (uniq & listed & ids). split;[exact uniq|]. split;[|exact ids].
    intros id inside;destruct (listed id inside) as (k & hit & _);exists k;split;[exact hit|eapply bmapA_In;exact hit]. }
  assert (hand:handle m d lib p g).
  { eapply (GzipGetcReadTraceA.returned_handle d lib m p [] g);[exact (conj (conj rep rh) (conj wq (conj ui copy)))|exact owned'|exact wb]. }
  pose proof (proj1 rh) as mode.
  pose proof pre as [(heap & map & ids & aux & cap & sys & errno & sched & floor & mi & runtime & glob & shz & wr & fp & ef)
                     (thread & _ & _ & frm & B47 & _ & _ & _ & _ & _ & all_ids & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
  pose proof fp as (_ & _ & image & image_shadow).
  destruct (BufferSourceA.image_geometry false R m (gz_have g) ltac:(change (0<gz_have g<=32769);lia) image image_shadow glob)
    as (clean & win & range & area). change (BufferSourceA.ptr false) with io in *.
  pose proof buffer as ((old & original) & _ & separate).
  assert (dst:GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g io (gz_have g) m lm tp).
  { split;[exists (firstn (Z.to_nat (gz_have g)) old);apply (GzipReadPrefixOutputA.prefix m n (gz_have g) old);[lia|exact original]|].
    split.
    - intros positive_count;split;[exact clean|]. pose proof (proj1 win) as addressable. clear -addressable;unfold amem_rng in *;intuition lia.
    - intros a inside;apply separate. unfold GzReadP.in_buf in *;lia. }
  pose proof (GzipReadInputsA.prepare resv D tick L R m st d lb lib fk ra sp tp fc lo B a0 p g io (Z.to_nat (gz_have g))) as inputs.
  cbv zeta in inputs;rewrite Z2Nat.id in inputs by lia.
  destruct (inputs depth pre file hand mode skip ltac:(lia) dst
    ltac:(intros x within;apply (proj1 (frame x ltac:(unfold GzReadP.in_buf;lia)))) range win area)
    as (cursor & junk & entry & copy_pre & apart & before & count & ptr & offset & error & err_range & have_range).
  pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & eof_word & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  assert (read:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  assert (past:rw_cells psegsAS m (p+92) [C4 (wz (gz_past g))]) by exact (GzipUngetcCallA.field m p _ 92%nat _ cells eq_refl).
  assert (how:rw_cells psegsAS m (p+72) [C4 (wz (gz_how g))]).
  { pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in h;now rewrite read in h. }
  assert (eof:rw_cells psegsAS m (p+88) [C4 (wz (gz_eof g))]).
  { pose proof (GzipUngetcCallA.field m p _ 88%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) eof_word))]) in h;now rewrite read in h. }
  assert (available:rw_cells psegsAS m (p+144) [C4 (wz (gz_avail_in g))]) by exact (GzipUngetcCallA.field m p _ 144%nat _ cells eq_refl).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & how_range & _ & _ & eof_range & _ & _ & _ & _ & _ & _ & _ & avail_range & _).
  assert (bounds:forall id k, In id (gz_blks g) -> lm id=Some k ->
     AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k inside hit. pose proof (GzStateA.gz_in_heapA_blk lm g lib id k owned' inside hit) as listed.
    assert (member:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap member) as (low & _).
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & sz & hi).
    exact (conj low (conj sz hi)). }
  destruct self as (obj & found & location & obj_size).
  pose proof (bounds _ _ (or_introl eq_refl) found) as (above & _ & bound).
  change (ab3_addr obj=p) in location. change (248<=ab3_size obj) in obj_size. rewrite location in above,bound.
  assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
  pose proof (GzipReadBufferedPrefixA.read R p lo io cursor (gz_pos g) (gz_err g) (gz_eof g) (gz_past g) (gz_how g)
    (gz_avail_in g) n (Z.to_nat (gz_have g)) (GzStateP.zbytes out) junk ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5
    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m) as native.
  cbv zeta in native;rewrite Z2Nat.id in native by lia.
  specialize (native entry copy_pre apart (or_introl before) count ptr offset error eof past how available
    err_range eof_range how_range short ltac:(lia) stops).
  eapply evtF_mono;[exact native|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & final & -> &
    data & empty & advanced & position & flag & writes & mono & valid & stack).
  assert (updated:handle final d lib p (Handle.returned g)).
  { eapply (Handle.updated m final d lib p g (bv_unsigned sp) cursor);try solve [assumption|lia].
    intros id k live mapped;exact (bounds id k (or_intror live) mapped). }
  pose proof (GzipBufferedRead.bytes_length g (gz_have g) rh ltac:(lia)) as out_len. fold out in out_len.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,final,lib. split;[cbn [fst];rewrite out_len;reflexivity|]. split.
  - subst tp. eapply (GzipReadBufferPostA.for_handle D L R m final st d lb lib fk sp fc lo B p g n 4368);
      try solve [assumption|lia].
    + unfold GzHeapWriteA.call_pre. repeat first [assumption|exact (proj1 runtime)|split].
    + destruct runtime as [_ [_ [pointer _]]];exact pointer.
    + eapply munch_weaken;[|exact writes]. intros x other;clear -short other;cbn [outside] in *;intuition lia.
  - split;[intros id e k _ _ hit;eapply bmapA_In;exact hit|]. split;[exact (proj2 updated)|].
    split;[intros id e hit;left;exact hit|].
    pose proof (proj1 (proj2 (proj1 updated)) mode) as (rh' & wq' & ui' & wb' & copy').
    split;[exact (conj (conj (proj1 (proj1 updated)) rh') (conj wq' (conj ui' copy')))|].
    split.
    + unfold GzReadSA.buf_bytesA. cbn [fst]. replace (length out) with (Z.to_nat (gz_have g)) by lia;exact data.
    + split;[intros id _ _;reflexivity|]. split;[|cbn [fst];lia].
      exists (GzStateP.zbytes out++skipn (Z.to_nat (gz_have g)) old).
      eapply (GzipReadPrefixOutputA.whole m final n (gz_have g) p (bv_unsigned sp));first [eassumption|lia].
Qed.
