(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem FP Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzReadSAW2 GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzHeapWriteA GzipReadModelA GzipReadBufferPostA GzipReadStaticCallA
  GzipGetcReadTraceA GzipReadStaticStoreA BufferSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Rd := GzipReadModelA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).

Theorem at_handle {rc:runConstT} resv D g n :
  4368<=D -> 0<n<=32768 -> gz_skip g=0 -> n<=gz_have g ->
  GzipReadStaticCallA.at_handle resv D g n.
Proof.
  intros depth width skip take p address word size f sf fuel skips L R d st lb lib fk m ra sp gp tp
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    (file & -> & ->) pre rep owned (rh & wq & ui & msg & wb & copy & _) state (buffer & _) frame client.
  assert (owned':gz_in_heapA (bmapA (DState.d_blocks d) lib) g lib).
  { destruct owned as (uniq & listed & ids). split;[exact uniq|]. split;[|exact ids].
    intros id inside;destruct (listed id inside) as (k & hit & _);exists k;split;[exact hit|eapply bmapA_In;exact hit]. }
  assert (hand:handle m d lib p g).
  { eapply (GzipGetcReadTraceA.returned_handle d lib m p [] g);[exact (conj (conj rep rh) (conj wq (conj ui copy)))|exact owned'|exact wb]. }
  pose proof pre as [(heap & map & ids & aux & cap & sys & errno & sched & floor & mi & runtime & glob & shz & wr & fp & ef)
                     (thread & _ & _ & frm & B47 & _ & _ & _ & _ & _ & all_ids & _)].
  destruct fp as (stack_area & stack_shadow & img & shadow).
  destruct (BufferSourceA.image_geometry false R m n ltac:(change (0<n<=32769);lia) img shadow glob) as (_ & win & rng & area).
  change (BufferSourceA.ptr false) with io in *.
  assert (positive:(0<GzReadM.GZ_RD_FUEL)%nat) by
    (assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia);lia).
  assert (next:S (Nat.pred f)=f) by lia.
  pose proof (Rd.read resv D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib fk lo B p g io (Z.to_nat n)
    (Nat.pred f) sf f f ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc) as native.
  cbv zeta in native. rewrite Z2Nat.id,next in native by lia.
  specialize (native depth pre file hand (proj1 rh) skip ltac:(lia) buffer (fun x within=>proj1 (frame x within)) rng win area).
  eapply ImplAKit.implMDA_mono;[exact native|].
  intros [[bytes g'] dx] sx Rx ms (ident & -> & -> & -> & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7
     & i3 & i4 & i5 & i6 & final & -> & updated & data & writes & wm & valid & stk).
  injection ident as -> ->.
  pose proof (GzipBufferedRead.bytes_length g n rh ltac:(lia)) as count.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,final,lib. split.
  - cbn [fst];rewrite count;reflexivity.
  - split.
    + subst tp. eapply (GzipReadBufferPostA.for_call D L R m final st d lb lib fk sp fc lo B p g n 4368);
        try solve [assumption|lia].
      * unfold GzHeapWriteA.call_pre. repeat first [assumption|exact (proj1 runtime)|split].
      * destruct runtime as [_ [unused [pointer _]]]. exact pointer.
    + split;[intros id e k _ _ hit;eapply bmapA_In;exact hit|]. split;[exact (proj2 updated)|].
      split;[intros id e hit;left;exact hit|].
      pose proof (proj1 (proj2 (proj1 updated)) (proj1 rh)) as (rh' & wq' & ui' & wb' & copy').
      split;[exact (conj (conj (proj1 (proj1 updated)) rh') (conj wq' (conj ui' copy')))|].
      split;[exact data|]. split;[intros id _ _;reflexivity|]. split;[|cbn [fst];lia].
      exists (List.map (Z_to_bv 8) (GzipBufferedRead.bytes g n)). unfold GzReadSA.buf_bytesA in data.
      replace (Z.to_nat n) with (length (GzipBufferedRead.bytes g n)) by lia;exact data.
Qed.
