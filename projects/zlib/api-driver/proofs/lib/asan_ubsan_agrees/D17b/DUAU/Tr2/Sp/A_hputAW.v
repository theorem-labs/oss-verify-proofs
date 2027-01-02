(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (            ,                     ,            's YES       ;           TOOLS         ): retarget_r5 FIXED the
   11-15 image range in hput_at_call and dsl_hput_segA (rng RNG                  -> rng RNG AddrAU.img_lo (AddrAU.img_hi -
   AddrAU.img_lo)); the walk's offsets hold on AU (             api-driver.asan-ubsan dsl_hput@dsl.c equal to 11-15, 63/63).
   ONE edit beyond paths / values (approved       ): the callee dsl_hclear is the AU SITE's proof
   Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof MSETF (         ) in place of 11-15 A_hclearAW.dsl_hclear_segA MSETF
   (as AU_S08_TD), so A_hclearAW is not Required. Nothing else differs. *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* s5 PARTIAL DRAFT r1, UNBUILT, NOT A WHOLE TEXT (          ; lent to Both/, subagent of             ): Section Tail
   of the WALK of dsl_hput on the both image: the statement [dsl_hput_tailA] (seat b6's: the holder
   L5/b6/stage/Both/DUA/Sp/A_hputAW.v         , word for word) written with WHOLE paths, and its proof. Section Head
   (hput_at_call re-stated; dsl_hput_segA) is NOT written yet: it uses b6's Section constants (hslot, hv1, hput_inv,
   hput_kret ..), which reach a W text generalized (hand-over addendum A0), calls dsl_u8_specA and seat A2's
   dsl_hclear_segA. This file stands under draft-partial/, not under stage/: it is not to be laid.
   THE BOTH TAIL, by the listing (                                          l.91067-     ), from dsl_hclear's return
   address A_HPUT_RET = dsl_hput + 0x50 =        ; s0 = n, s1 = p, s2 = the kind, s3 = V, s4 = the slot, s5 = the
   shadow base; two trap checks (the ASan tail has none):
     +0x50 and a0,s3,7 ; bnez -> unimp                                          V 8-aligned (the premise vA mod 8 = 0)
     +0x58 add a0,s3,192 ; sll a1,s4,3 ; sll s4,s4,5 ; sub a1,s4,a1 ; not a2,a0 ; bltu a2,a1 -> unimp     no wrap
     +0x70 add a0,a0,a1 ; srl a1,a0,3 ; add a1,a1,s5 ; lb a1,(a1) ; bnez -> +0xe0                         shadow(h.kind)
     +0x84 sw s2,(a0)                                                           kind
     +0x88 add a1,a0,8 ; srl ; add ; lbu ; bnez -> report ; sd s1,8(a0)         shadow(h.p) ; p
     +0xa0 add a0,a0,16 ; srl ; add ; lbu ; bnez -> report ; sd s0,(a0)         shadow(h.n) ; n
     +0xb8 ld ra,56 ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; ld s5 ; add sp,64 ; ret
   TWO TEMPLATES: the ASan walk (the holder: the shadow reads, the three stores, V's chunks carried by the munch at
   the end) and the UBSan twin              (the two guards: `land7_mod8`, `lxor_ones64` and the no-wrap branch).
   Path count: 2 + 4 + 2 + 1 + 2 + 2 + 1 + 3 + 2 + 1 + 3 + 2 + 1 + 9 = 35 instructions (        ..        ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hputA.
         (* dsl_u8_specA: a callee's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_hclear_segA_r2_proof.   (* RETARGET: 11-15 A_hclearAW.dsl_hclear_segA -> the AU site's proof (         ), as AU_S08_TD *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Tail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* THE STATEMENT (seat b6's: the holder's dsl_hput_tailA, word for word): every name of another text by its whole
     path *)
  Lemma dsl_hput_tailA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA : Z)
      (vv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (slot kind p n lo : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (j8 : list byte)
      (ra s0 s1 s2 s3 s4 s5 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA vv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf vv -> vA mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    0 <= slot < 16 -> 0 <= kind < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + 64 <= sp ->
    vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp + -64)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s5;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s3;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s1;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ra] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_tail_postA ra x3 x4 s0 s1 x16 x17 s2 s3 s4 s5 x22 x23 x24
         x25 x26 x27 x28 x29 x30 x31 F fc sp vA vv slot kind p n lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR
            (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 x5
            x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 vA)
            (Z_to_bv 64 slot) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros V WF AL VR MI SL HK Hp Hn ST LOA LO VLOW FR SZV0 FSTK FV FVS.
    unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (amem_rng_bnd _ _ VR) as [VA0 VA47].
    pose proof (wf_h_len vv WF) as HL. pose proof HL as HL16. unfold NHANDLES in HL16.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64 + 64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    (* V's 81 zero shadow bytes, at the atom SV *)
    pose proof (nshz_alA vA 81 VA0 AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (shadow_topA vA 648 VR ltac:(lia)) as [SV0 SVT]. rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0 in SZV. rewrite N81 in SZV. rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    unfold shadow_of in SZV, FVS, SV0, SVT.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB)
      by (destruct (shadow_side2A vA 648 _ _ _ _ VR SV0 SVT SV0 SVT) as [[? ?]|[? ?]]; [left|right]; lia).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    (* the slot out of the array *)
    pose proof (proj1 (VAT_hsplit psegs m vA vv HL) V) as (VLO & VH & VHI).
    destruct (nth_error (mv_h vv) (Z.to_nat slot)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h vv) (Z.to_nat slot) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (VPRE & VE & VPOST).
    rewrite LPRE, Z2Nat.id in VE, VPOST by lia.
    destruct e as [[kj pj] nj]. unfold hcell in VE. remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    pose proof (munch_refl [(hA, hA + 24); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    clear V VH.
    (* V's other chunks keep symbolic sizes: hidden from the walk kit, carried across by the munch at the end *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET.
    (* +0x50 and a0,s3,7 ; bnez -> unimp: V is 8-aligned (the premise) *)
    zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia. zstep. brF_f K0. clear K0.
    (* +0x58 add a0,s3,192 ; sll a1,s4,3 ; sll s4,s4,5 ; sub a1,s4,a1 *)
    zstep. zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
    replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia.
    (* not a2,a0 ; bltu a2,a1 -> unimp: V + 192 + 24 * slot does not wrap *)
    zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep. brF_f K1. clear K1.
    (* +0x70 add a0,a0,a1 *)
    zstep. replace (vA + 192 + 24 * slot) with hA by exact EhA.
    (* srl ; add ; lb shadow(h.kind) ; bnez *)
    zstep. zstep.
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot) with (vA + 8 * (24 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * slot).
    zstep. zstep. if_false.
    (* +0x84 sw kind *)
    zstep.
    (* +0x88 add a1,a0,8 ; srl ; add ; lbu shadow(h.p) ; bnez *)
    zstep. zstep. zstep.
    assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot + 8) with (vA + 8 * (25 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH8. shz_rd SZV (25 + 3 * slot). zstep. zstep. if_false.
    (* +0x9c sd p,8(a0) *)
    zstep.
    (* +0xa0 add a0,a0,16 ; srl ; add ; lbu shadow(h.n) ; bnez *)
    zstep. zstep. zstep.
    assert (ESH16 : Z.shiftr (hA + 16) 3 + SHB = SV + (26 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot + 16) with (vA + 8 * (26 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH16. shz_rd SZV (26 + 3 * slot). zstep. zstep. if_false.
    (* +0xb4 sd n,0(a0) *)
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    (* +0xb8 epilogue ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_tail_postA. do 10 eexists.
    split; [reflexivity|].
    split. { subst hA. exact MU. }
    split; [exact WM|]. split; [assumption|]. split; [| exact ST].
    assert (HL' : length (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n)) = NHANDLES)
      by (rewrite hput_list_length; [exact HL | lia]).
    lazymatch goal with |- VAT _ ?mx _ _ =>
      apply (proj2 (VAT_hsplit psegs mx vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) HL')) end.
    cbn [mv_h set_h]. rewrite SPLIT, <- LPRE, hput_list_at.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, p, n) post)). rewrite LPRE, Z2Nat.id, <- EhA by lia.
      split; [| split].
      + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM |].
        cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia.
      + unfold hcell. match goal with H : rw_cells _ _ hA _ |- _ => exact H end.
      + (* V lies below the stack here (U's lay above it), so the chunk's end bound is needed *)
        assert (LP : Z.of_nat (length post) = 15 - slot)
          by (pose proof HL16 as H; rewrite SPLIT, length_app in H; cbn [length] in H; lia).
        eapply rw_cells_transport; [exact VPOST | exact MU | exact WM |].
        cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia.
    - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
  Qed.
End Tail.

Section Head.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
            (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (kind p n lo : Z) (m : word -> option byte).
  Hypothesis PRE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 p.
  Hypothesis Hn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 n.
  Hypothesis LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo.
  Hypothesis LO : lo + 4192 <= sp.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis VLOW : vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= lo.
  Hypothesis SEPP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo.
  Hypothesis PLP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v.
  Hypothesis RT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Hypothesis SZV0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis SZP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis VHU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.vhull_ok RNG m vA.
  Hypothesis SZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 64) 4128.
  Hypothesis RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis RP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis VIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA.

  (** at dsl_hclear's entry (ra = A_HPUT_RET, a0 = V, a1 = s4 = the slot): dsl_hclear_segA, each of its exits closed by
      the tail or handed to the caller. RE-STATED for the both code (hand-over addendum A8): a2 .. a5 are what dsl_u8
      left (y12 y13 y14 y15; the ASan head quantified a2, a3 only). b6's Section constants are written with their
      Section arguments (addendum A0; read by `About` on a built copy of A_hputA.v         ). *)
  Lemma hput_at_call : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z) (mc : word -> option byte) (j8 : list byte)
      (y12 y13 y14 y15 : word),
    nth_error (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload)) = Some (k0, p0, n0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc lo (sp + -64) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (sp + -64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv sp vA v payload m mc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    (k0 <> 3 -> k0 <> 4 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kret RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q) ->
    (k0 = 3 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kdtor RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END p0) ->
    (k0 = 4 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kdtor RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END p0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p)
               (Z_to_bv 64 vA) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload))
               y12 y13 y14 y15 x16 x17
               (Z_to_bv 64 kind) (Z_to_bv 64 vA)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload)) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DSL_HCLEAR) fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q k0 p0 n0 mc j8 y12 y13 y14 y15 NTH V1 MI ST FR INV FSTK FIMG FV FVS0 KR KD KI.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (wf_h_len v WF) as HL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot_range sp v payload) as SR.
    pose proof INV as (PB1 & RT1 & SZV1 & SZP1 & SZS1 & MUh & WMh).
    assert (VHU1 : vhull_ok RNG mc vA)
      by (pose proof VHU as [VW VR']; split; [unfold shw in *; eapply wr_at_transport; [exact VW| exact WMh] | exact VR']).
    eapply ((@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof _ MSETF) Q RNG vA
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload) (sp + -64) lo
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 v) k0 p0 n0);
      try eassumption; try (unfold VSIZE in *; lia).
    all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1; apply u8_wf; [exact WF | lia]).
    all: try (eapply rng_sub; [exact FSTK | lia | lia]).
    - (* exit 1: the slot was empty: the tail, then the return *)
      intros E0 m' y10 y11 y12' y13' y14' V' MU' WM' MI' ST'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_band sp vA v payload lo m PRE LOA LO SP47
                    PLP RV RP VIM _ _ _ INV MU' WM'
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.out_K0 sp vA v payload lo PRE LOA LO SP16 VLOW SEPP RV VIM)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.sub_K0 sp vA v payload)) as INV'.
      pose proof INV' as (_ & _ & SZV2 & _ & _ & _ & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.frame_k0 sp vA v payload lo LOA LO VLOW _ _ _ FR
                    eq_refl MU' WM') as FR'.
      replace (ret_pc (Z_to_bv 64 A_HPUT_RET)) with (Z_to_bv 64 A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold A_HPUT_RET; [lia| reflexivity]).
      eapply evtF_cut.
      { eapply (dsl_hput_tailA RNG sp vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 v)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload) kind p n lo m');
          try eassumption; try (unfold VSIZE in *; lia).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1; apply u8_wf; [exact WF | lia]. }
      cbv beta. intros ms' P. unfold hput_tail_postA in P.
      destruct P as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m'' & -> & MU'' & WM'' & MI'' & V'' & ST'').
      eapply (KR ltac:(lia) ltac:(lia)).
      split; [| split; [exact MI''| split; [exact ST''|]]].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hvmc,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 in *.
        cbn [mv_h set_pc] in V''. exact V''.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_band sp vA v payload lo m PRE LOA LO SP47 PLP
                 RV RP VIM _ _ _ INV' MU'' WM''
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.out_T sp vA v payload lo PRE LOA LO SP16 VLOW SEPP RV VIM)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.sub_T sp vA v payload)).
    - (* exit 2: a kind without destructor: the slot cleared, then the tail *)
      intros E1 E3 E4 m' y5 y6 y7 y10 y11 y12' y13' y14' y15' y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_clr sp vA v payload lo m PRE LOA LO SP16 SP47
                    VLOW SEPP PLP RV RP VIM _ _ INV MU' WM' SZS') as INV'.
      pose proof INV' as (_ & _ & SZV2 & _ & _ & _ & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.frame_clr sp vA v payload lo LOA LO SP47 VLOW _ _ _ FR
                    eq_refl MU' WM') as FR'.
      replace (ret_pc (Z_to_bv 64 A_HPUT_RET)) with (Z_to_bv 64 A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold A_HPUT_RET; [lia| reflexivity]).
      assert (WF2 : vmc_wf (set_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 v)
                              (hclear_list (mv_h v) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload))))).
      { apply set_h_wfA; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1; apply u8_wf; [exact WF | lia]
                         | rewrite hclear_list_length; [exact HL | rewrite HL; unfold NHANDLES; lia]
                         | apply hclear_list_wfA; exact (wf_h v WF)]. }
      eapply evtF_cut.
      { eapply (dsl_hput_tailA RNG sp vA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload) kind p n lo m');
          try eassumption; try (unfold VSIZE in *; lia). }
      cbv beta. intros ms' P. unfold hput_tail_postA in P.
      destruct P as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m'' & -> & MU'' & WM'' & MI'' & V'' & ST'').
      eapply (KR E3 E4).
      split; [| split; [exact MI''| split; [exact ST''|]]].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hvmc,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 in *.
        cbn [mv_h set_pc set_h] in V''.
        rewrite hput_after_hclearA in V'' by (rewrite HL; unfold NHANDLES; lia). exact V''.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_band sp vA v payload lo m PRE LOA LO SP47 PLP
                 RV RP VIM _ _ _ INV' MU'' WM''
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.out_T sp vA v payload lo PRE LOA LO SP16 VLOW SEPP RV VIM)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.sub_T sp vA v payload)).
    - (* exit 3: K_DEF *)
      intros E3 m' y5 y6 y7 y11 y12' y13' y14' y15' y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_clr sp vA v payload lo m PRE LOA LO SP16 SP47
                    VLOW SEPP PLP RV RP VIM _ _ INV MU' WM' SZS') as INV'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.frame_clr sp vA v payload lo LOA LO SP47 VLOW _ _ _ FR
                    eq_refl MU' WM') as FR'.
      eapply (KD E3 m'). split; [exact V'| split; [exact MI'| split; [exact ST'| split; [exact FR'| exact INV']]]].
    - (* exit 4: K_INF *)
      intros E4 m' y5 y6 y7 y11 y12' y13' y14' y15' y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_clr sp vA v payload lo m PRE LOA LO SP16 SP47
                    VLOW SEPP PLP RV RP VIM _ _ INV MU' WM' SZS') as INV'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.frame_clr sp vA v payload lo LOA LO SP47 VLOW _ _ _ FR
                    eq_refl MU' WM') as FR'.
      eapply (KI E4 m'). split; [exact V'| split; [exact MI'| split; [exact ST'| split; [exact FR'| exact INV']]]].
  Qed.

  (* THE STATEMENT (seat b6's: the holder's dsl_hput_segA, word for word; its Section constants written with their
     Section arguments, the rule for a head of a split text) *)
  Lemma dsl_hput_segA : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    nth_error (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload)) = Some (k0, p0, n0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    (* the return (the slot was empty, or its kind has no destructor); deflateEnd's entry (K_DEF); inflateEnd's (K_INF) *)
    (k0 <> 3 -> k0 <> 4 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kret RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q) ->
    (k0 = 3 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kdtor RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END p0) ->
    (k0 = 4 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_kdtor RNG x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
       x27 F fc sp vA v payload kind p n lo m Q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END p0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.A_DSL_HPUT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q k0 p0 n0 V PB MI ST NTH FSTK FIMG FV FVS FP FPS KR KD KI.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot_range sp v payload) as SR.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (amem_rng_bnd _ _ RP) as [_ PB47]. pose proof (amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (u8_val_range v payload) as BR.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    (* the head's writes before dsl_hclear's call: V's pc (dsl_u8) and the stack: this frame's 64 and dsl_u8's 16
       (b6's out_W0 / sub_W0 are over this window) *)
    pose proof (munch_refl [(vA + 16, vA + 24); (sp + -80, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -80, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* the payload as it is at entry, hidden from the walk kit (the exits' facts start from m) *)
    assert (PB0 : id (u8ro psegs m (mv_prog v) payload)) by exact PB.
    vat_open V.
    unfold A_DSL_HPUT.
    (* +0x00 add sp,-64 ; sd ra,56 ; sd s0 .. s5 *)
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* +0x20 mv s0,a3 ; mv s1,a2 ; mv s2,a1 ; auipc ; ld GOT ; ld s5 = shadow base ; mv s3,a0 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
      assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP0| exact MU]) end.
    (* the operand byte: dsl_u8 on this frame's sp (sp - 64); its 16 premises, its six footprint premises by the call *)
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -64) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    clear V1. rename PC into V2. rename PC1 into ST2. rename MI0 into MI.
    (* +0x40 and s4,a0,15 ; mv a0,s3 ; mv a1,s4 ; jal dsl_hclear *)
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    replace (u8_val v payload mod 16) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hslot v payload) by reflexivity.
    zstep. zstep. zstep.
    lazymatch type of V2 with VAT _ ?mx _ _ =>
      assert (V1 : VAT psegs mx vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hv1 v)) by exact V2 end.
    (* RETARGET: the stepper's AU return / jump numerals by name (11-15: the 11-15 decimals        /       ) *)
    try (change (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput + 0x50))) with (Z_to_bv 64 A_HPUT_RET)).
    try (change (Z_to_bv 64 (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hclear)) with (Z_to_bv 64 A_DSL_HCLEAR)).
    unfold id in PB0.
    eapply (hput_at_call Q k0 p0 n0); try eassumption.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_band sp vA v payload lo m PRE LOA LO SP47 PLP RV RP
             VIM _ m _
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.hput_inv_m sp vA v payload m RT SZV0 SZP0 SZS PB0) MU WM
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.out_W0 sp vA v payload lo PRE LOA LO SP16 VLOW SEPP RV VIM)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputA.sub_W0 sp vA v payload)).
  Qed.
End Head.
