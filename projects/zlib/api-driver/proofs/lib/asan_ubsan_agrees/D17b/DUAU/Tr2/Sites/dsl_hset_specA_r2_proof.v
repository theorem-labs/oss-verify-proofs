(*                               (sites/au/dsl_hset_specA_r2.TAKEN; reviewer            ): the PROOF of the AU site
                                       , module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hset_specA_r2_proof.
   Port of the 11-15 ASan+UBSan (      Both, replay-free) proof DUA/Sp/A_hsetFW.v dsl_hset_specA by RENAMES only
   (                     Both.DUA.{AddrA, DAImg} -> DUAU.{AddrAU, DAUImg}; Both.DUA.{ShadowA, LayoutA} -> DUAU.Tr2.*; DU/Sp/H_hset
   -> D17b/DU/Tr2/Sp/H_hset (image-free); A_hsetF.{A_DSL_HSETF, dsl_hset_postA} -> the AU site file's), with the walk's one code
   label written AddrAU.f_dsl_hset + 0x2c (dsl_hset bytes equal 53/53, so its offsets carry). RULING      A_flag.v's sxb_small and
   vsh_rd are copied here under their names (the AU A_flag kit,             , is not in       yet); zeros_nthHF / shz_rdHF are
   A_hsetFW.v's own. No callee (dsl_hset makes no call on a returning path). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import dsl_hset_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(**     copy of 11-15 Both A_flag.v l.42-48 (sxb_small), named the same; switch to the AU A_flag kit when       has it *)
Lemma sxb_small : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

(**     copy of 11-15 Both A_flag.v l.76-82 (vsh_rd) *)
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(* the read fact for V's shadow byte at granule k (V's 81 shadow bytes are zero): DUA/Sp/A4_segA's shz_rd *)
Lemma zeros_nthHF : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rdHF H k :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) H
                  (zeros_nthHF n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Section HsetA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Lemma dsl_hset_specA_r2_proof : dsl_hset_specA_r2_stmt.
  Proof.
    unfold dsl_hset_specA_r2_stmt.
    intros until x31. intros V WF AL VP VB HK HO HP HN MI ST LO LOA SEPV SHB0 SZV RV VIM FSTK FIMG FV FVS.
    unfold VSIZE in *. unfold zu64 in HP, HN.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof (munch_refl [(vA + 192, vA + 576); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold A_DSL_HSETF.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 and a5,a0,7 ; +0x0c bnez -> unimp: UBSan check 1, V is 8-aligned *)
    zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f K0. clear K0.
    (* +0x10 li a7,0 ; +0x14 auipc ; +0x18 ld the GOT cell ; +0x1c ld the shadow base ; +0x20 add a5,a0,192 ;
       +0x24 not t0,a5 ; +0x28 li t2,384 *)
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    (* the loop head + 0x2c, at memory m1 (the frame's ra stored) *)
    lazymatch goal with |- evtF _ _ ?Q (MS _ _ _ _ _ ?mm _) => set (POST := Q); rename mm into m1 end.
    assert (LOOP : forall (c : nat) (t : Z) (y6 y15 y28 y29 : word),
      0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat ->
      hset_upd (firstn (Z.to_nat t) (mv_h v)) kind old newp n = None ->
      evtF psegs RNG POST
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) y6 (Z_to_bv 64 384)
                 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) y15
                 (Z_to_bv 64 SHB) (Z_to_bv 64 (24 * t)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrAU.f_dsl_hset + 0x2c))) fc None m1 (seg_rom psegs))).
    { induction c as [|c IH]; intros t y6 y15 y28 y29 T0 TC C1 NONE; [lia|].
      (* slot t out of V's handle array *)
      pose proof V as V1.
      assert (V2 : VAT psegs m1 vA v) by (vat_close; exact V1). clear V1.
      apply (proj1 (VAT_hsplit psegs m1 vA v HL)) in V2. destruct V2 as (VLO & VH & VHI).
      destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] nn]|] eqn:NTH.
      2:{ exfalso. apply nth_error_None in NTH. lia. }
      pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE).
      rewrite EHS in VH.
      apply (proj1 (hcells_split3 psegs m1 (vA + 192) pre (k, p, nn) post)) in VH. destruct VH as (VPRE & VE & VPOST).
      rewrite LPRE, Z2Nat.id in VE, VPOST by lia. unfold hcell in VE.
      replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
      assert (FJ : firstn (Z.to_nat t) (mv_h v) = pre).
      { rewrite EHS, firstn_app, <- LPRE, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity. }
      assert (FJ1 : firstn (Z.to_nat (t + 1)) (mv_h v) = pre ++ [(k, p, nn)]).
      { replace (Z.to_nat (t + 1)) with (S (length pre)) by lia.
        rewrite EHS, firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity. }
      rewrite FJ in NONE.
      pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI V.
      (* +0x2c bltu t0,a7 -> unimp: UBSan check 2, the slot's address does not wrap *)
      zstep. brF_f K1. clear K1.
      (* +0x30 add t1,a0,a7 ; +0x34 add a5,t1,192 ; +0x38 srl t3,a5,3 ; +0x3c add t3,t3,a6 *)
      zstep. zstep. zstep. zstep.
      (* +0x40 lb t3 = shadow(kind) ; +0x44 bnez -> + 0x78 (not taken: the byte is 0) *)
      assert (ESH : Z.shiftr (vA + 24 * t + 192) 3 + SHB = Z.shiftr vA 3 + SHB + (24 + 3 * t)).
      { replace (vA + 24 * t + 192) with (vA + 8 * (24 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH. shz_rdHF SZV (24 + 3 * t).
      zstep. zstep. if_false.
      (* +0x48 lw a5,192(t1) ; +0x4c bne a5,a1 -> + 0x6c *)
      zstep. rewrite (sx32_small k) by lia.
      zstep.
      (* the shared continuation + 0x6c: slot t did not match *)
      assert (NEXT : forall z6 z15 z28 z29 : word, ((k =? kind) && (p =? old))%bool = false ->
        evtF psegs RNG POST
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) z6 (Z_to_bv 64 384)
                   x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) z15
                   (Z_to_bv 64 SHB) (Z_to_bv 64 (24 * t)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 x30 x31)
              F (Z_to_bv 64 (addr! (AddrAU.f_dsl_hset + 0x6c))) fc None m1 (seg_rom psegs))).
      { intros z6 z15 z28 z29 MISS.
        pose proof (hset_upd_snoc_none pre (k, p, nn) kind old newp n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
        (* +0x6c add a7,a7,24 ; +0x70 bne a7,t2 *)
        zstep. zstep.
        destruct c as [|c'].
        - (* t = 15: all 16 slots scanned, no hit: +0x74 j +0xb0 ; +0xb0 ld ra ; add sp,16 ; ret *)
          replace (24 * t + 24) with 384 by lia. brF_f G2. try clear G2. zstep.
          zstep. release_frame FR ST sp. zstep. zstep.
          apply evtF_done. unfold POST, dsl_hset_postA.
          do 12 eexists. split; [reflexivity|].
          split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
          split; [| split; [exact ST| split; [split; [exact GOT| exact SHV]| ]]].
          + unfold hset_vmc. rewrite <- (firstn_all2 (n := Z.to_nat (t + 1)) (mv_h v)) by lia. rewrite NONE1.
            destruct KEEP as (VLO & VPRE & VPOST & VHI).
            apply (proj2 (VAT_hsplit psegs m1 vA v HL)). split; [exact VLO|]. split; [| exact VHI].
            rewrite EHS. apply (proj2 (hcells_split3 psegs m1 (vA + 192) pre (k, p, nn) post)).
            rewrite LPRE, Z2Nat.id by lia.
            split; [exact VPRE|]. split; [| exact VPOST].
            unfold hcell. replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) by lia. exact VE.
          + unfold shz0, VSIZE. rewrite N81. unfold shadow_of. exact SZV.
        - brF_t G2. try clear G2.
          replace (24 * t + 24) with (24 * (t + 1)) by lia.
          apply (IH (t + 1)); [lia | lia | lia | exact NONE1]. }
      destruct (Z.eq_dec k kind) as [EK|NK].
      2:{ brF_t G0. try clear G0. apply NEXT. rewrite (proj2 (Z.eqb_neq k kind) NK). reflexivity. }
      subst k. brF_f G0. try clear G0.
      (* +0x50 add a5,t1,200 ; +0x54 srl t3 ; +0x58 add t3,a6 ; +0x5c lbu t4 = shadow(p) ; +0x60 bnez -> report *)
      zstep. zstep. zstep.
      assert (ESH8 : Z.shiftr (vA + 24 * t + 200) 3 + SHB = Z.shiftr vA 3 + SHB + (25 + 3 * t)).
      { replace (vA + 24 * t + 200) with (vA + 8 * (25 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH8. shz_rdHF SZV (25 + 3 * t).
      zstep. zstep. if_false.
      (* +0x64 ld t4,200(t1) ; +0x68 beq t4,a2 -> + 0x8c *)
      zstep. zstep.
      destruct (Z.eq_dec p old) as [EP|NP].
      2:{ brF_f G1. try clear G1. apply NEXT. rewrite (proj2 (Z.eqb_neq p old) NP), Bool.andb_false_r. reflexivity. }
      subst p. brF_t G1. try clear G1.
      (* the hit at slot t *)
      assert (UPD : hset_upd (mv_h v) kind old newp n = Some (pre ++ (kind, newp, n) :: post)).
      { rewrite EHS, hset_upd_app_none by exact NONE. cbn [hset_upd]. rewrite !Z.eqb_refl. reflexivity. }
      pose proof (munch_refl [(vA + 24 * t + 200, vA + 24 * t + 216)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
      (* +0x8c lbu a0,(t3) = shadow(p) again ; +0x90 bnez -> report ; +0x94 sd a3,200(t1) (p := newp) *)
      zstep. zstep. if_false.
      zstep.
      (* +0x98 add a0,t1,208 ; +0x9c srl a1 ; +0xa0 add a1,a6 ; +0xa4 lbu a1 = shadow(n) ; +0xa8 bnez -> report *)
      zstep. zstep. zstep.
      assert (ESH16 : Z.shiftr (vA + 24 * t + 208) 3 + SHB = Z.shiftr vA 3 + SHB + (26 + 3 * t)).
      { replace (vA + 24 * t + 208) with (vA + 8 * (26 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH16. shz_rdHF SZV (26 + 3 * t).
      zstep. zstep. if_false.
      (* +0xac sd a4,208(t1) (n := n) *)
      zstep.
      (* +0xb0 ld ra,8(sp) ; +0xb4 add sp,16 ; +0xb8 ret *)
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold POST, dsl_hset_postA.
      do 12 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [| split; [exact ST| split; [split; [exact GOT| exact SHV]| ]]].
      + unfold hset_vmc. rewrite UPD.
        assert (HL' : length (pre ++ (kind, newp, n) :: post) = NHANDLES)
          by (unfold NHANDLES; rewrite <- HL, EHS, !length_app; reflexivity).
        destruct KEEP as (VLO & VPRE & VPOST & VHI).
        lazymatch goal with |- VAT _ ?mx _ _ =>
          apply (proj2 (VAT_hsplit psegs mx vA (set_h v (pre ++ (kind, newp, n) :: post)) HL')) end.
        cbn [mv_h set_h]. split; [| split].
        * eapply rw_cells_transport; [exact VLO | exact MU2 | exact WM2 | cbn; lia].
        * apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, newp, n) post)). rewrite LPRE, Z2Nat.id by lia.
          split; [| split].
          -- eapply rw_cells_transport; [exact VPRE | exact MU2 | exact WM2 |].
             cbn. rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia. cbn. lia.
          -- unfold hcell. replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) by lia. exact VE.
          -- eapply rw_cells_transport; [exact VPOST | exact MU2 | exact WM2 | cbn; lia].
        * eapply rw_cells_transport; [exact VHI | exact MU2 | exact WM2 | cbn; lia].
      + unfold shz0, VSIZE. rewrite N81. unfold shadow_of. exact SZV. }
    apply (LOOP 16%nat 0); [lia | reflexivity | lia | reflexivity].
  Qed.
End HsetA.
