(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzWriteSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeBufferAU WriterBufferInputAU WriterAppendHandleAU WriterCommitAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge InitMem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzLeafKeepAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeHandleAU WriterAreasAU WriterDirectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
Import ListNotations.
Open Scope Z_scope.

Section Buffer.
  Local Notation writer := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m0 m:word->option byte).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation wz z:=(Z_to_bv 64 z).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).
  Local Notation ev mem ip regs := (evtF psegsAUS R Q (MS regs F ip fc None mem (seg_rom psegsAUS))).
  Local Notation gd:=GzRepsCAU.gz_defrepCA.
  Local Notation gi:=GzRepsCAU.gz_infrepCA.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Lemma append d L heap LB bs FK p g id s obj c :
    let own:=bmapA (DState.d_blocks d) bs in let base:=ab3_addr obj in let dst:=base+gzw_haveA g in
    writer m0 d bs p g -> WriterBufferInputAU.input_cells m0 own p g 1 id s obj ->
    AMalloc_iface.AHEAP AI L R heap (GzCallAU.gz_blocksA LB bs FK) m0 ->
    gz_size g<>0 -> gzw_haveA g<gz_size g -> gz_pos g+gz_skip g+gz_have g+1<=GZ_OFF_MAX ->
    0<p -> -2^31<=c<2^31 -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    mem_inv psegsAUS m -> wmono psegsAUS m0 m -> munch [(p+136,p+144)] m0 m ->
    rw_cells psegsAUS m (p+136) [C8 (wz (gz_ptr_val base (WriterAppendHandleAU.next g)))] ->
    (forall m' v12 v14 v15 v16 v23,writer m' d bs p (G_putc_model.putc_g' g c) ->
      mem_inv psegsAUS m' -> wmono psegsAUS m0 m' -> munch [(p+136,p+148);(p+16,p+24);(dst,dst+1)] m0 m' ->
      ev m' (pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (c mod 256)) (wz (gz_pos g+1)) v12 (wz (shadow_of (p+144))) v14 v15 v16 x17 x18 (wz c) (wz p) x21 x22 v23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x20c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz (shadow_of (p+144))) (wz (gz_size g)) (wz (gz_avail_in g)) (wz (Z.shiftr (p+136) 3)) x17 x18 (wz c) (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros own base dst WH CEL AH NZ ROOM SUM P C FP IMG MI WM MU PN K.
    pose proof WH as (_ & REP & EMPTY & ((W & _) & _) & (_ & MAP & INJ)).
    destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi m0 own p g REP) as (_ & _ & BK & RG & _).
    pose proof BK as (_ & _ & PA).
    pose proof CEL as (INP & B & _ & LEN & SEP & H & FIT & AV & _ & ZERO & SAME & ENDN &
                       _ & AC & IC & _ & PO & (junk & JC) & SH).
    destruct (CharNativeHandleAU.write_one g c W NZ ROOM) as [ONE _]. rewrite ONE in FIT,AV,JC.
    change (rw_cells psegsAUS m0 dst [CB 1 junk]) in JC.
    assert (JL:length junk=1%nat) by exact (proj1 (proj1 (proj1 JC))).
    destruct junk as [|old [|extra rest]];try discriminate.
    assert (BC:rw_cells psegsAUS m0 dst [C1 old]).
    { eapply rw_cells_recast;[exact JC|cbn;tauto|reflexivity|reflexivity]. }
    assert (MEM:forall b ob,In b (gz_blks g)-> own b=Some ob -> In ob bs).
    { intros b ob ib bm. destruct (MAP b ib) as (k & bm' & member). change (own b=Some k) in bm'. congruence. }
    assert (IB:In id (gz_blks g)) by (unfold gz_blks;rewrite INP;cbn;auto).
    pose proof (MEM id obj IB B) as OB.
    assert (BOUNDS:forall k, In k bs -> ABase.AIMG_HI<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
    { intros k member. exact (AMalloc_iface.AI_block_bounds AI L R heap _ m0 _ AH (WriterCommitAU.listed LB bs FK k member)). }
    pose proof (BOUNDS obj OB) as BMAX. pose proof (@ATOP_hi rc) as CE.
    assert (IMAGE:0<ABase.AIMG_HI) by (vm_compute;reflexivity).
    fold base in BMAX,SEP,ENDN,ZERO,SAME,IC,PN. fold dst in K.
    assert (LIMIT:p+248<=ATOP).
    { destruct (WriterDirectAU.gwdA_self_blk gd gi 0 0 0 0 0 0 0 0 ltac:(vm_compute;reflexivity) m0 d LB bs FK p g
                (WriterDirectAU.gwdA_wc _ _ m0 d bs p g WH)) as (self & member & A & size).
      pose proof (AMalloc_iface.AI_block_bounds AI L R heap _ m0 _ AH member) as bd.
      change (ABase.AIMG_HI<=ab3_addr self /\ 0<=ab3_size self /\ ab3_addr self+ab3_size self<=ATOP) in bd. lia. }
    assert (BKN:gz_blkA m p).
    { eapply gz_blkA_munch;[lia| |exact BK|exact MU]. intros a A. cbn [outside]. unfold amem_rng in PA;intuition lia. }
    assert (GAP:dst+1<=p \/ p+248<=dst) by (unfold dst,base in *;lia).
    destruct (WriterAreasAU.destination L R heap LB bs FK m0 obj (gzw_haveA g) 1 (zlen s) AH OB
      ltac:(unfold base in *;lia) H ltac:(lia) FIT LEN (proj2 (proj2 BMAX)) SH) as (AM & RD & AREA).
    fold base dst in AM,RD,AREA. destruct (AREA ltac:(lia)) as (CLEAN & _ & SRANGE).
    assert (D0:0<=dst<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in AM;lia).
    destruct (shz_read psegsAUS m0 dst 1 dst ltac:(lia) ltac:(lia) ltac:(lia) CLEAN ltac:(lia)) as (marker & READ & SAFE).
    assert (RD1:ov_read_bytes psegsAUS m (wa (shadow_of dst)) 1=Some [Z_to_bv 8 marker]).
    { rewrite ov_rdn,rdn_unfold. unfold mrd in READ |- *. rewrite (WriterAreasAU.normalize_shadow m0 m p PA MU dst D0),READ. reflexivity. }
    assert (SR:rng R (shadow_of dst) 1).
    { eapply rng_sub;[exact SRANGE| |]; unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;
      rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8;Z.div_mod_to_equations;lia. }
    assert (AV0:0<=gz_avail_in g) by (unfold gz_ranges,gz_u32 in RG;tauto || intuition lia).
    assert (NEXT:base<=gz_ptr_val base (WriterAppendHandleAU.next g)).
    { destruct (Z.eq_dec (gz_avail_in g) 0) as [Z0|NE];[now rewrite ZERO|].
      pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & live).
      destruct (proj2 (proj2 (live NZ))) as [[[Z0 _]|(off & eq & off0 & _)] _];[contradiction|].
      rewrite (SAME NE),eq;cbn [gz_ptr_val];lia. }
    eapply (CharNativeHandleAU.in_room gd gi
      (GzLeafKeepAU.gz_defrep_frame_of_keepA _ GzRepsCKeepAU.gz_defrepCA_keepA)
      (GzLeafKeepAU.gz_infrep_frame_of_keepA _ GzRepsCKeepAU.gz_infrepCA_keepA))
      with (m0:=m0) (b:=id) (bytes:=s) (blk:=obj) (ceiling:=ATOP) (old:=old) (marker:=marker);
      cbv zeta;fold base dst;try solve [eassumption|unfold base in *;lia].
    - intros i ob owned diff mapped. assert (member:In i (gz_blks g)) by (right;exact owned).
      assert (distinct:GzCallAU.to_ablockS ob<>GzCallAU.to_ablockS obj).
      { intro eq. apply diff. eapply (INJ i id ob obj member IB mapped B). unfold GzCallAU.to_ablockS in eq;congruence. }
      pose proof (AMalloc_iface.AI_blocks_disjoint AI L R heap _ m0 _ _ AH
        (WriterCommitAU.listed LB bs FK ob (MEM i ob member mapped)) (WriterCommitAU.listed LB bs FK obj OB) distinct) as gap.
      change (ab3_addr ob+ab3_size ob<=base \/ base+ab3_size obj<=ab3_addr ob) in gap;lia.
    - intros i ob member mapped. pose proof (BOUNDS ob (MEM i ob member mapped));lia.
    - exact (proj1 (proj2 RG)).
    - pose proof W as (_ & _ & _ & _ & skip & _). unfold GZ_OFF_MAX in SUM;lia.
    - unfold addr_ok in SAFE;lia.
    - unfold addr_ok in SAFE;lia.
    - eapply rw_cells_transport;[exact IC|exact MU|exact WM|cbn [disjoint_from cells_size csize c8];lia].
    - eapply rw_cells_transport;[exact AC|exact MU|exact WM|cbn [disjoint_from cells_size csize c4];lia].
    - eapply rw_cells_transport;[exact PO|exact MU|exact WM|cbn [disjoint_from cells_size csize c8];lia].
    - eapply rw_cells_transport;[exact BC|exact MU|exact WM|cbn [disjoint_from cells_size csize];lia].
  Qed.
End Buffer.
