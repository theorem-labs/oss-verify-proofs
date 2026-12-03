(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState PropExec AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeFastAU CharNativeBufferAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterAppendHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterAppendAU WriterBufferCellsAU.
Import ListNotations.
Open Scope Z_scope.

Section Character.
  Local Notation mem := (word -> option byte).
  Local Notation block := (AsanCtrl.aptr * Z * Z)%type.
  Variables (defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
            (infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop).
  Hypothesis DF : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME defrep.
  Hypothesis IF_ : GzLeafStateAU.GZA_INFREP_HEAP_FRAME infrep.
  Local Notation handle := (GzWriteSAU.gz_whandleAU defrep infrep).
  Local Notation mapping d blocks := (bmapA (DState.d_blocks d) blocks).
  Lemma write_one g c :
    gz_wok g -> gz_size g<>0 -> gzw_haveA g<gz_size g ->
    gzw_copyA g 1=1 /\ gzw_bstepA g [c mod 256] 1=G_putc_model.putc_g' g c.
  Proof.
    intros W SIZE ROOM. destruct (bufA_copy g 1 W SIZE ltac:(lia)) as (HAVE & COPY & EMPTY).
    rewrite Z.min_r in COPY by lia. split;[exact COPY|].
    rewrite bufA_bstep_append_eq by (rewrite COPY;change (0<=1<=1);lia).
    rewrite COPY. unfold G_putc_model.putc_g',G_putc_model.putc_have,G_putc_model.putc_ni,gzw_haveA,gzw_g1A.
    destruct (gz_avail_in g=?0);reflexivity.
  Qed.
  Lemma after_append m m' d blocks p g b bytes blk ceiling c :
    let own:=mapping d blocks in let base:=ab3_addr blk in let dst:=base+gzw_haveA g in
    handle m d blocks p g -> gz_size g<>0 -> gz_in g=Some (b,bytes) -> own b=Some blk ->
    gzw_haveA g<gz_size g -> gz_pos g+gz_skip g+gz_have g+1<=GZ_OFF_MAX ->
    (forall id other, In id (gz_owned g) -> id<>b -> own id=Some other ->
       ab3_addr other+ab3_size other<=base \/ base+zlen bytes<=ab3_addr other) ->
    (forall id obj,In id (gz_blks g) -> own id=Some obj ->
        0<=ab3_addr obj /\ ab3_addr obj<=ceiling /\ ab3_addr obj+ab3_size obj<=ceiling) ->
    0<=p -> p+248<=ceiling -> ceiling<2^47 -> amem_rng p 248 -> amem_rng dst 1 ->
    wmono psegsAUS m m' -> munch [(p+136,p+148);(p+16,p+24);(dst,dst+1)] m m' ->
    rw_cells psegsAUS m' (p+16) [c8 (gz_pos g+1)] ->
    rw_cells psegsAUS m' (p+136) [c8 (gz_ptr_val base (WriterAppendHandleAU.next g))] ->
    rw_cells psegsAUS m' (p+144) [c4 (gz_avail_in g+1)] ->
    rw_cells psegsAUS m' dst [C1 (Z_to_bv 8 c)] ->
    handle m' d blocks p (G_putc_model.putc_g' g c).
  Proof.
    cbv zeta. intros H NZ INP BK ROOM MAX DI PB P0 PC CE PH DA WM MU POS PTR AV BYTE.
    destruct (write_one g c (proj1 (proj1 (proj1 (proj2 (proj2 (proj2 H)))))) NZ ROOM) as [COPY MODEL].
    rewrite <- MODEL. eapply (WriterAppendHandleAU.after_copy defrep infrep DF IF_ m m' d blocks p g ceiling b bytes blk
       [c mod 256] 1);cbv zeta;try rewrite COPY;try solve [eassumption|lia|change (1<=1);lia].
    - unfold byte_list. constructor;[apply Z.mod_pos_bound;lia|constructor].
    - intros a A. apply MU. rewrite wa_unsigned by (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      cbn [outside fst snd]. unfold amem_rng,HIGHMEM_LO,shadow_of,SHB in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
    - intros a A A1 A2 A3. apply MU. rewrite wa_unsigned by lia. cbn [outside fst snd]. intuition lia.
    - change (rw_cells psegsAUS m' (ab3_addr blk+gzw_haveA g) [CB 1 [Z_to_bv 8 (c mod 256)]]).
      replace (Z_to_bv 8 (c mod 256)) with (Z_to_bv 8 c) by
        (apply bv_eq;rewrite !Z_to_bv_unsigned;unfold bv_wrap,bv_modulus;change (2^Z.of_N 8) with 256;rewrite Z.mod_mod by lia;reflexivity).
      eapply rw_cells_recast;[exact BYTE|cbn;tauto|reflexivity|reflexivity].
  Qed.
End Character.

Section Commit.
  Local Notation mem := (word -> option byte).
  Local Notation block := (AsanCtrl.aptr * Z * Z)%type.
  Variables (defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
            (infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop).
  Hypothesis DF : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME defrep.
  Hypothesis IF_ : GzLeafStateAU.GZA_INFREP_HEAP_FRAME infrep.
  Local Notation handle := (GzWriteSAU.gz_whandleAU defrep infrep).
  Local Notation mapping d blocks := (bmapA (DState.d_blocks d) blocks).
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  #[local] Abbreviation wz z := (Z_to_bv 64 z).
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).

  Lemma in_room m0 m d blocks p g b bytes blk ceiling c marker old :
    let own:=mapping d blocks in let base:=ab3_addr blk in let have:=gzw_haveA g in
    let next:=gz_ptr_val base (WriterAppendHandleAU.next g) in let dst:=base+have in
    handle m0 d blocks p g -> gz_size g<>0 -> gz_in g=Some (b,bytes) -> own b = Some blk ->
    have<gz_size g -> gz_pos g+gz_skip g+gz_have g+1<=GZ_OFF_MAX ->
    (forall id other, In id (gz_owned g) -> id<>b -> own id=Some other ->
       ab3_addr other+ab3_size other<=base \/ base+zlen bytes<=ab3_addr other) ->
    (forall id obj,In id (gz_blks g) -> own id=Some obj ->
        0<=ab3_addr obj /\ ab3_addr obj<=ceiling /\ ab3_addr obj+ab3_size obj<=ceiling) ->
    0<p -> p+248<=ceiling -> ceiling<2^47 -> 0<base -> 0<=gz_avail_in g -> base<=next -> dst<2^47 ->
    gz_s64 (gz_pos g) -> gz_pos g<2^63-1 -> -2^31<=c<2^31 ->
    gz_blkA m p -> gz_fpA R p -> amem_rng dst 1 -> (dst+1<=p \/ p+248<=dst) ->
    0<=marker<=7 -> (marker=0 \/ dst mod 8<marker) ->
    mem_inv psegsAUS m -> wmono psegsAUS m0 m -> munch [(p+136,p+144)] m0 m ->
    rw_cells psegsAUS m (p+48) [C8 (wz base)] -> rw_cells psegsAUS m (p+136) [C8 (wz next)] ->
    rw_cells psegsAUS m (p+144) [C4 (wz (gz_avail_in g))] -> rw_cells psegsAUS m (p+16) [C8 (wz (gz_pos g))] ->
    rw_cells psegsAUS m dst [C1 old] -> ov_read_bytes psegsAUS m (wa (shadow_of dst)) 1=Some [Z_to_bv 8 marker] ->
    rng R dst 1 -> rng R (shadow_of dst) 1 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m' v12 v14 v15 v16 v23,handle m' d blocks p (G_putc_model.putc_g' g c) ->
      mem_inv psegsAUS m' -> wmono psegsAUS m0 m' -> munch [(p+136,p+148);(p+16,p+24);(dst,dst+1)] m0 m' ->
      ev m' (pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (c mod 256)) (wz (gz_pos g+1)) v12 (wz (shadow_of (p+144))) v14 v15 v16 x17 x18 (wz c) (wz p) x21 x22 v23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x20c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz (shadow_of (p+144))) (wz (gz_size g)) (wz (gz_avail_in g)) (wz (Z.shiftr (p+136) 3)) x17 x18 (wz c) (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros H NZ INP BK ROOM MAX DI PB P0 P1 CE BASE AV NX DST POS POSMAX CHAR BLK FP DA GAP MARK SAFE MI WM0 MU0 B N AC OFF BYTE READ RD SR RI K.
    pose proof (proj1 (proj2 (proj2 (proj2 H)))) as [WOK INV]. pose proof (proj1 WOK) as W.
    destruct (write_one g c W NZ ROOM) as [COPY _].
    destruct (WriterAppendHandleAU.buffered_input g [c mod 256] 1 b bytes WOK NZ INP ltac:(lia) ltac:(change (1<=1);lia)) as (HV & LIVE & AJ & SIZE).
    rewrite COPY in AJ. pose proof W as (_ & WANT & MAXW & _ & _ & _ & _ & _ & _ & SIZES).
    pose proof (proj1 (SIZES NZ)) as GS. pose proof (bufA_copy g 1 W NZ ltac:(lia)) as (HR & _).
    assert (END:gz_ptr_val (ab3_addr blk) (WriterAppendHandleAU.next g)+gz_avail_in g=ab3_addr blk+gzw_haveA g).
    { unfold WriterAppendHandleAU.next in *. destruct (Z.eqb_spec (gz_avail_in g) 0) as [E|NE].
      - cbn [gz_ptr_val ptr_off] in *. lia.
      - destruct (LIVE NE) as [off EN]. rewrite EN in *. cbn [gz_ptr_val ptr_off] in *. lia. }
    eapply CharNativeBufferAU.room_branch with (base:=ab3_addr blk) (next:=gz_ptr_val (ab3_addr blk) (WriterAppendHandleAU.next g));[exact MI|exact P0|exact BLK|exact FP|lia|exact AV|lia|lia|lia|exact B|exact N|exact RI| |].
    - intros FIT temp. rewrite END. replace (ab3_addr blk+gzw_haveA g-ab3_addr blk) with (gzw_haveA g) by lia.
      eapply CharNativeFastAU.append with (marker:=marker) (old:=old) (pos:=gz_pos g) (avail:=gz_avail_in g);[exact P0|exact BLK|exact FP|exact BASE|lia|exact DST|lia|unfold gz_s64 in POS;lia|exact CHAR|exact DA|exact GAP|exact MARK|exact SAFE|exact MI|exact BYTE|exact AC|exact OFF|exact READ|exact RD|exact SR|exact RI|].
      intros m3 v12 v14 v15 v23 I3 W3 M3 D3 C3 O3.
      assert (WM:wmono psegsAUS m0 m3) by (intros a A;apply W3,WM0,A).
      assert (MU:munch [(p+136,p+148);(p+16,p+24);(ab3_addr blk+gzw_haveA g,ab3_addr blk+gzw_haveA g+1)] m0 m3).
      { intros a OA. cbn [outside fst snd] in OA. destruct OA as (NA & NP & ND & _). transitivity (m a).
        - apply M3. cbn [outside fst snd]. split;[exact ND|]. split;[clear -NA;lia|]. exact (conj NP I).
        - apply MU0. cbn [outside fst snd]. split;[clear -NA;lia|exact I]. }
      eapply K;try eassumption.
      eapply (after_append defrep infrep DF IF_ m0 m3 d blocks p g b bytes blk ceiling c);
        cbv zeta;[exact H|exact NZ|exact INP|exact BK|exact ROOM|exact MAX|exact DI|exact PB|lia|exact P1|exact CE|exact (proj2 (proj2 BLK))|exact DA|exact WM|exact MU|exact O3| |exact C3|exact D3].
      eapply rw_cells_transport;[exact N|exact M3|exact W3|cbn [disjoint_from fst snd cells_size csize c8];clear -GAP;intuition lia].
    - lia.
  Qed.
End Commit.
