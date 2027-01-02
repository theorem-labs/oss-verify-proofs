(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells PropExec MState Mem Step ZBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU GzipLookCopyDataAU.
Import ListNotations. Local Open Scope Z_scope.
Module Copy:=BufferNativeCopyAU.
Module Data:=GzipLookCopyDataAU.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).

Lemma win_after_store m m' a n :
  wmono image m m' -> Callee6a.asan_win m a n -> Callee6a.asan_win m' a n.
Proof.
  intros mono (band & width & k & l & low & high & fits & limit & cell).
  split;[exact band|]. split;[exact width|]. exists k,l.
  split;[exact low|]. split;[exact high|]. split;[exact fits|]. split;[exact limit|].
  exact (wr_at_transport image _ _ _ _ cell mono).
Qed.

Theorem native {rc:runConstT} R m m1 lo q p n src dst oldptr bytes old ra gp tp t0 t1 t2 s0 s1 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Data.buffers m R p n src dst oldptr bytes old ->
  AddrAUS.img_hi<=p -> amem_rng p 248 -> ATOP<=lo -> lo<=q-4096 -> q<=2^47 ->
  RtCellsA.rt_cellsA m -> stk_shz0 image m q 4096 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (q-4096) 4096 ->
  munch [(p+8,p+16)] m m1 -> wmono image m m1 -> stk image m1 lo q -> mem_inv image m1 ->
  evtF image R
    (Copy.result ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc m1 lo q dst (length bytes) bytes)
    (MS (mkR ra (wz q) gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz n) b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f___asan_memcpy) fc None m1 (seg_rom image)).
Proof.
  intros [positive len input output space apart source_sep destination_sep source_pointer destination_pointer old_cursor data full rs rd
    (ss & sw & ws) (ds & dw & wd)] address handle page room high rt stack_sh imgfp stackfp store mono stack valid.
  assert (image_positive:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  assert (below:AddrAUS.img_hi<=ATOP) by (pose proof ATOP_lo;apply Z.le_trans with (m:=0x7fff7f800000);[apply Z.leb_le;reflexivity|assumption]).
  assert (ceiling:ATOP<2^47) by (pose proof ATOP_hi;lia).
  assert (app:HIGHMEM_LO<=lo) by (pose proof ATOP_lo;unfold HIGHMEM_LO;lia).
  assert (safe:forall x,SHB<=x<HIGHMEM_LO -> outside [(p+8,p+16)] x).
  { intros x range;clear -range handle;unfold amem_rng in handle;cbn [outside];intuition lia. }
  destruct (Data.parts m dst old (length bytes) ltac:(lia) full) as [prefix tail].
  assert (read:bytes_at image m1 src bytes).
  { eapply bytes_at_transport;[exact data|exact store|cbn [disjoint_from];intuition lia]. }
  assert (write:rw_cells image m1 dst [CB (length bytes) (firstn (length bytes) old)]).
  { eapply rw_cells_transport;[exact prefix|exact store|exact mono|cbn [cells_size csize disjoint_from];rewrite Nat.add_0_r;intuition lia]. }
  assert (rt1:RtCellsA.rt_cellsA m1).
  { eapply A_dkitF.rt_cellsA_hiW;[exact rt|exact store|exact mono|]. constructor;[|constructor].
    eapply Z.le_trans with (m:=AddrAUS.img_hi);[apply Z.leb_le;reflexivity|cbn [fst];lia]. }
  assert (stack_clean:stk_shz0 image m1 q 4096).
  { eapply A_u32.shz0_munch;[unfold HIGHMEM_LO in app;lia|lia|lia|exact safe|exact stack_sh|exact store]. }
  assert (stack_map:=ZdDeflRepA.mapped_of_stkA m1 lo q (q-4096) 4096 stack room ltac:(lia) ltac:(lia)).
  eapply Copy.copy with (junk:=firstn (length bytes) old)(src:=src).
  all: rewrite ?len;first [reflexivity|assumption|eapply win_after_store;[exact mono|eassumption]|
    eapply A_u32.shz_munch;[lia|lia|lia|exact safe|eassumption|exact store]|lia].
Qed.
