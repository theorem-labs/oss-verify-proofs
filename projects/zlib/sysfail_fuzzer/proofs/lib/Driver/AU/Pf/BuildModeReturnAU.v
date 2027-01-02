(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeFinishAU BuildModeFrameAU BuildModeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeMemoryAU.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeFrameAU.
Module Scan := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeFinishAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
Section Done.
  Variables (R:footprint) (Q:machine_state->Prop) (a mode rw lo sp:Z) (v:vmc) (payload:list byte) (m0:word->option byte).
  Variables (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Variables r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 : word.
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation output := (Store.output a mode lo sp v m0 rw).
  #[local] Abbreviation ev m p regs := (evtF segs R Q (MS regs F p fc None m (seg_rom segs))).
  #[local] Abbreviation encode := (map (Z_to_bv 8)).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  Definition returned m := forall u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31:word,ev m (ret_pc r1) (mkR r1 (wz (sp+112)) x3 x4 u5 u6 u7 r8 r9 u10 u11 u12 u13 u14 u15 u16 u17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 u28 u29 u30 u31).
  Definition entry_regs (n:Z) := mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz rw) (wz mode) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.

  Lemma done m pc n body old rest prev k junk :
    Store.layout a mode lo sp v payload -> Store.scalar_layout a mode lo sp rw ->
    n=Z.of_nat (length body) -> n<=7 -> Forall (fun c=>0<c<256) body ->
    state pc (encode body++old::rest) m -> rw_cells segs m0 rw [C4 prev] ->
    bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0] -> bytes_at segs m0 (shadow_of rw) [Z_to_bv 8 k] ->
    (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) ->
    image_range -> rng R mode 16 -> rng R (shadow_of mode) 1 -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    sp+112<=2^47 -> rng R sp 112 ->
    disjoint_from (Store.all_writes a mode sp rw) sp 112 ->
    rw_cells segs m0 sp (Frame.saved junk [r27;r26;r25;r24;r23;r22;r21;r20;r19;r18;r9;r8;r1]) ->
    (forall m',output pc (encode body++Z_to_bv 8 0::rest) (wz (ZArmsD.gz_rw body)) m' ->
       stk segs m' lo (sp+112) -> returned m') ->
    ev m (wz (AddrAUS.f_build_mode+0x1a8)) (entry_regs n).
  Proof.
    intros L scalar size lim chars active rw0 sh0 sr0 accepted image buf shade field rw_s top stack_range apart frame K.
    pose proof L as [pre va pa ba sa pos align dv dp ds vs room ai bi si cut].
    pose proof scalar as [rw_ok rw_al separate rv rs].
    pose proof (Store.kept_scalar _ _ _ _ _ _ _ _ _ _ _ _ L scalar active rw0) as cell.
    pose proof (Store.kept_shadow _ _ _ _ _ _ _ _ _ _ mode _ L active
      ltac:(unfold amem_rng,SHB,HIGHMEM_LO in ba;lia) sh0) as sz.
    pose proof (Store.kept_shadow _ _ _ _ _ _ _ _ _ _ rw _ L active
      ltac:(unfold amem_rng,SHB,HIGHMEM_LO in rw_ok;lia) sr0) as sw.
    pose proof active as [bound len vm inv program clearv protected stack bytes change wm].
    assert (cap:Z.of_nat (length (encode body++old::rest))<=16) by lia.
    unfold entry_regs.
    eapply Scan.scan_string with (body:=body) (old:=old) (rest:=rest) (previous:=prev) (k:=k);
      try eassumption.
    intros mx idx bs word written mono mem.
    assert (finished:output pc (encode body++Z_to_bv 8 0::rest) (wz (ZArmsD.gz_rw body)) mx).
    { eapply Store.finish;[exact L|exact scalar|exact active|exact bs|exact word|exact written|exact mono|exact mem]. }
    pose proof finished as [final_vm out_buf out_word final_stack footprint monotone memory].
    assert (saved:rw_cells segs mx sp (Frame.saved junk [r27;r26;r25;r24;r23;r22;r21;r20;r19;r18;r9;r8;r1])).
    { eapply rw_cells_transport;[exact frame|exact footprint|exact monotone|exact apart]. }
    pose proof (Frame.leave R Q (sp+112) lo mx F fc x1 x3 x4 (wz 0) x6 x7 (wz rw) (wz mode) (wz 0) (wz (shadow_of rw)) idx (wz 113) (wz 97) (wz (Z.land rw 7+3)) (wz 114) (wz 119) x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 junk r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27) as release.
    replace (sp+112-112) with sp in release by lia.
    apply release;try eassumption;try lia. intro stk'. apply (K mx finished stk').
  Qed.
End Done.
