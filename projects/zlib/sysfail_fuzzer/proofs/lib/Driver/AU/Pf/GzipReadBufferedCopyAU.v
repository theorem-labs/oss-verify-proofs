(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Walk Arr Frame Tac RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU GzipBulkReadFrameAU GzipReadBufferedTransferAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Module W:=GzipReadBufferedTransferAU. Module F:=GzipBulkReadFrameAU. Module N:=GzRdOpsNrLeafPfAU.
Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)).
Local Notation regs:=F.registers.
Local Notation after_copy ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6 :=
  (regs ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of (p+8))) (wz dest) t3 t4 t5 t6).

Definition writes q dest n:list (Z*Z):=[(dest,dest+n);(q-4096,q)].

Definition input {rc:runConstT} R m q dest cursor (n:nat) (bs junk:list byte) :=
  let k:=Z.of_nat n in
  bytes_at image m cursor bs /\ length bs=n /\ rw_cells image m dest [CB n junk] /\
  shz image m cursor k /\ shz image m dest k /\ Callee6a.asan_win m cursor k /\ Callee6a.asan_win m dest k /\
  RtCellsA.rt_cellsA m /\ stk_shz0 image m q 4096 /\ MemRel.mapped m (q-4096) 4096 /\ rng R (q-4096) 4096 /\
  rng R cursor k /\ rng R dest k /\ CalleeF6a.win_shad_rng R cursor k /\ CalleeF6a.win_shad_rng R dest k.

Definition separation p top dest cursor k:Prop:=
  let q:=top-240 in amem_rng dest k /\ 0<cursor /\ cursor+k<2^64 /\ (dest+k<=cursor \/ cursor+k<=dest) /\
  (dest+k<=p \/ p+248<=dest) /\ (dest+k<=q-4096 \/ top<=dest) /\ cursor+k<=q-4096 /\ p+248<=q-4096 /\ HIGHMEM_LO<=q-4096.

Theorem copied {rc:runConstT} R m p got remain dest cursor top lo n bs junk
    gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let q:=top-240 in let k:=Z.of_nat n in
  N.nrl_geoA 240 top lo -> N.nrl_fpA R 240 top -> gz_blkA m p -> stk image m lo q -> mem_inv image m ->
  0<k -> input R m q dest cursor n bs junk -> separation p top dest cursor k ->
  evtF image R (fun ms=>exists i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mf,
    ms=MS (after_copy W.link (wz q) gp tp i0 i1 i2 p got remain (wz dest) b1 b2 b3 b4 b5 b6 b7 dest i3 i4 i5 i6)
      fr (pc 452) fc None mf (seg_rom image) /\
    rw_cells image mf dest [CB n bs] /\ munch (writes q dest k) m mf /\ wmono image m mf /\
    mem_inv image mf /\ stk image mf lo q /\ gz_blkA mf p /\
    (forall a cs,(p<=a /\ a+Z.of_nat (cells_size cs)<=p+248 \/ q<=a /\ a+Z.of_nat (cells_size cs)<=top) ->
       rw_cells image m a cs -> rw_cells image mf a cs))
    (MS (after_copy W.link (wz q) gp tp t0 t1 t2 p got remain (wz dest) (wz cursor) (wz k) a3 a4 a5 a6 a7 dest t3 t4 t5 t6)
      fr (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom image)).
Proof.
  intros q k (floor & aligned & upper & shstack & img) [rom stackfp] block stack valid positive
    (src & length_ok & dst & szsrc & szdst & winsrc & windst & rt & shstk & mapped & callfp & srcfp & dstfp & sinsrc & sinsdst)
    (address & cur & cap & apart & hsafe & dsafe & csafe & below & high).
  fold q in dsafe,csafe,below,high. fold k in address,cap,apart,hsafe,dsafe,csafe. assert (bounds:0<=dest /\ dest+k<2^64) by (unfold amem_rng,HIGHMEM_LO,SHB in address;lia).
  eapply evtF_mono.
  - unfold regs. eapply BufferNativeCopyAU.copy with (junk:=junk)(lo:=lo)(SP:=q)(bs:=bs)(n:=n)(src:=cursor)(dst:=dest);
      first [reflexivity|eassumption|unfold q,k in *;lia].
  - intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> & changes & wm & mi & data & unused & st).
    exists i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,mf. split.
    + replace (ret_pc W.link) with (pc 452) by (apply bv_eq;vm_compute;reflexivity). reflexivity.
    + split;[exact data|]. split;[exact changes|]. split;[exact wm|]. split;[exact mi|]. split;[exact st|].
      split.
      * eapply gz_blkA_munch with (W:=writes q dest k);[| |exact block|exact changes].
        -- destruct block as (_ & _ & range);unfold amem_rng,HIGHMEM_LO in range;lia.
        -- intros x shadow. unfold writes;cbn [outside fst snd];unfold amem_rng in address;intuition lia.
      * intros a cs region before. eapply rw_cells_transport;[exact before|exact changes|exact wm|].
        fold k. unfold writes;cbn [disjoint_from fst snd];intuition lia.
Qed.
