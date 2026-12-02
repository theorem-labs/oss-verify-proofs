(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzRepsCA GzWriteSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeBufferA WriterBufferInputA WriterAppendHandleA WriterCommitA GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Import ListNotations.
Open Scope Z_scope.

Section Buffer.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation wz z:=(Z_to_bv 64 z).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc+ofs))).
  Local Notation ev mem ip regs := (evtF psegsAS R Q (MS regs F ip fc None mem (seg_rom psegsAS))).
  Local Notation gd:=GzRepsCA.gz_defrepCA.
  Local Notation gi:=GzRepsCA.gz_infrepCA.
  Local Notation AI:=(@AInstanceFSA.AI_SA rc).
  Lemma route d L heap LB bs FK p g :
    let own:=bmapA (DState.d_blocks d) bs in
    GzWriteSA.gz_whandleA gd gi m d bs p g -> 0<p -> mem_inv psegsAS m -> gz_fpA R p ->
    AMalloc_iface.AHEAP AI L R heap (GzCallA.gz_blocksA LB bs FK) m ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (gz_size g=0 \/ gz_size g<=gzw_haveA g -> forall a0 a1 a2 a3 a4 a5 a6,
       ev m (pc 0x2d8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3 a4 a5 a6 x17 x18 x19 (wz p) x21 x22 (wz SHB)
         x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (forall id s obj m' a7, WriterBufferInputA.input_cells m own p g 1 id s obj ->
       gz_size g<>0 -> gzw_haveA g<gz_size g -> mem_inv psegsAS m' -> wmono psegsAS m m' ->
       munch [(p+136,p+144)] m m' ->
       rw_cells psegsAS m' (p+136) [C8 (wz (gz_ptr_val (ab3_addr obj) (WriterAppendHandleA.next g)))] ->
       ev m' (pc 0x204) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz (p+48)) (wz (p+136))
         (wz (shadow_of (p+144))) (wz (gz_size g)) (wz (gz_avail_in g)) (wz (Z.shiftr (p+136) 3)) a7 x18 x19
         (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x19c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros own WH P MI FP AH RI SLOW FAST.
    pose proof WH as (_ & REP & _ & ((W & _) & _) & (_ & MAP & _)).
    destruct (GzWriteIdlePfA.gzwi_cellsA gd gi m own p g REP) as (_ & SIZE & BLK & RG & _).
    pose proof W as (_ & MIN & MAX & _ & _ & _ & _ & _ & _ & LIVE).
    assert (SZ:0<=gz_size g<2^31) by (destruct (Z.eq_dec (gz_size g) 0) as [->|NZ];[lia|pose proof (proj1 (LIVE NZ));lia]).
    eapply CharNativeBufferA.size_branch;[exact MI|exact P|exact BLK|exact FP|exact SIZE|exact RI| |];
      rewrite USpTac.sx32_small by lia.
    - intro EQ. apply SLOW. left. apply (f_equal bv_unsigned) in EQ. rewrite !wa_unsigned in EQ by lia. exact EQ.
    - intro NE. assert (NZ:gz_size g<>0) by (intro E;rewrite E in NE;contradiction).
      destruct (WriterBufferInputA.from_handle gd gi m d bs p g 1 WH NZ ltac:(lia)) as (id & s & obj & CEL).
      pose proof CEL as (INP & BIND & _ & LEN & _ & HH & FIT & AV & _ & RESET & SAME & ENDN & NEXT & AVAIL & BASE & _).
      pose proof (bufA_copy g 1 W NZ ltac:(lia)) as (HAVE & COPY & EMPTY).
      assert (AVR:0<=gz_avail_in g<2^32) by (unfold gz_ranges,gz_u32 in RG;tauto).
      eapply CharNativeBufferA.avail_branch;[exact MI|exact P|exact BLK|exact FP|exact AVR|exact AVAIL|exact RI| |].
      + intro E. eapply CharNativeBufferA.reset_next;[exact MI|exact P|exact BLK|exact FP|exact BASE|exact NEXT|exact RI|].
        intros m' PN MU WM VALID. eapply FAST;[exact CEL|exact NZ|pose proof (EMPTY E);lia|exact VALID|exact WM|exact MU|].
        now rewrite RESET.
      + intro NEAV. destruct (Z_lt_ge_dec (gzw_haveA g) (gz_size g)) as [ROOM|FULL].
        * eapply FAST;[exact CEL|exact NZ|exact ROOM|exact MI|apply wmono_refl|apply munch_refl|].
          now rewrite SAME.
        * assert (IB:In id (gz_blks g)) by (unfold gz_blks;rewrite INP;cbn;auto).
          destruct (MAP id IB) as (ob & BM & LIST). rewrite BIND in BM. injection BM as <-.
          pose proof (AMalloc_iface.AI_block_bounds AI L R heap _ m _ AH (WriterCommitA.listed LB bs FK obj LIST)) as BND.
          change (ABase.AIMG_HI<=ab3_addr obj /\ 0<=ab3_size obj /\ ab3_addr obj+ab3_size obj<=ATOP) in BND.
          assert (HI:0<ABase.AIMG_HI) by (vm_compute;reflexivity). pose proof (@ATOP_hi rc) as TOP.
          destruct (proj2 (proj2 (LIVE NZ))) as [NX _].
          destruct NX as [[Z0 _]|(off & EQ & OFF & A0 & LIMIT)];[contradiction|].
          rewrite (SAME NEAV),EQ in ENDN. cbn [gz_ptr_val] in ENDN. rewrite EQ in NEXT. cbn [gz_ptr_val] in NEXT.
          eapply CharNativeBufferA.room_branch with (base:=ab3_addr obj) (next:=ab3_addr obj+off);
            [exact MI|exact P|exact BLK|exact FP|lia|lia|lia|lia|lia|exact BASE|exact NEXT|exact RI|lia|].
          intros _ temp. apply SLOW;right;lia.
  Qed.
End Buffer.
