(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA GzipLookMagicA GzipLookInputA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA.
Local Notation AI:=AInstanceFSA.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAS.
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

Local Notation walk:=GzLookWalkPfA.glk_msA.
Local Notation destination:=GzipLookMagicA.destination.
Definition recognised g:=((3<?gz_avail_in g) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g))%bool.

Theorem decide {rc:runConstT} L R m st bl lb lib fk p g top s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  heap L R st (GzCallA.gz_blocksA lb lib fk) m -> rep m (bmapA bl lib) p g -> GzReadM.gz_rhinv g -> 0<gz_avail_in g ->
  GzLookWalkPfA.glk_rd_preA p m R top ->
  evtF image R (destination (recognised g) p (gz_avail_in g) s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m top)
    (walk (AddrAS.f_gz_look+808) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 (wz (gz_avail_in g)) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros hp physical rh positive ready. unfold recognised.
  destruct (Z.ltb_spec 3 (gz_avail_in g)) as [large|small].
  2:apply GzipLookMagicA.small;[exact ready|lia].
  cbn [andb]. destruct (GzipLookInputA.live L R m st bl lb lib fk p g hp physical rh positive)
    as (base & off & before & after & above & off0 & prefix & count & extent & end_ & bounded & next & input).
  pose proof (GzReadM.gz_rhinv_want _ rh) as (_ & size_bound).
  remember (GzReadM.gz_in_bytes g) as bs;destruct bs as [|z0 [|z1 [|z2 [|z3 rest]]]];cbn [length] in count;try lia.
  set (allbytes:=before++GzStateP.zbytes (z0::z1::z2::z3::rest)++after) in *.
  assert (digit:forall b,In b (z0::z1::z2::z3::rest) -> bv_unsigned (Z_to_bv 8 b)=b).
  { intros b hit;rewrite Forall_forall in bounded;specialize (bounded b hit).
    rewrite Z_to_bv_unsigned;apply bv_wrap_small;unfold bv_modulus;cbn;lia. }
  assert (magic:GzReadM.gz_magic4 [bv_unsigned (Z_to_bv 8 z0);bv_unsigned (Z_to_bv 8 z1);bv_unsigned (Z_to_bv 8 z2);bv_unsigned (Z_to_bv 8 z3)]=
     GzReadM.gz_magic4 (z0::z1::z2::z3::rest)).
  { repeat rewrite digit by (cbn;tauto);reflexivity. }
  assert (at_live:forall i,0<=i -> nth_error allbytes (Z.to_nat (base+off+i-base))=
     nth_error (GzStateP.zbytes (z0::z1::z2::z3::rest)++after) (Z.to_nat i)).
  { intros i nonneg;unfold allbytes;rewrite nth_error_app2 by lia;f_equal;lia. }
  rewrite <-magic;eapply GzipLookMagicA.four with (base:=base)(bs:=allbytes)(ni:=base+off).
  - exact ready.
  - pose proof rh as (_ & _ & _ & _ & _ & range & _);lia.
  - exact next.
  - exact input.
  - lia.
  - lia.
  - replace (base+off-base) with (base+off+0-base) by ring;rewrite at_live by lia;reflexivity.
  - rewrite at_live by lia;reflexivity.
  - rewrite at_live by lia;reflexivity.
  - rewrite at_live by lia;reflexivity.
Qed.
