(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import dsl_hset_specA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Lemma sxb_small : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

 
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Lemma zeros_nthHF : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rdHF H k :=
  lazymatch type of H with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (B + k)) H
                  (zeros_nthHF n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Section HsetA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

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
    pose proof (munch_refl [(vA + 192, vA + 576); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V.
    unfold A_DSL_HSETF.
     
    zstep. carve_frame 16%nat ST. zstep.
     
    zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f K0. clear K0.
    

    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
     
    lazymatch goal with |- evtF _ _ ?Q (MS _ _ _ _ _ ?mm _) => set (POST := Q); rename mm into m1 end.
    assert (LOOP : forall (c : nat) (t : Z) (y6 y15 y28 y29 : word),
      0 <= t -> t + Z.of_nat c = 16 -> (1 <= c)%nat ->
      hset_upd (firstn (Z.to_nat t) (mv_h v)) kind old newp n = None ->
      evtF psegsAUS RNG POST
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) y6 (Z_to_bv 64 384)
                 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) y15
                 (Z_to_bv 64 SHB) (Z_to_bv 64 (24 * t)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrAUS.f_dsl_hset + 0x2c))) fc None m1 (seg_rom psegsAUS))).
    { induction c as [|c IH]; intros t y6 y15 y28 y29 T0 TC C1 NONE; [lia|].
       
      pose proof V as V1.
      assert (V2 : VAT psegsAUS m1 vA v) by (vat_close; exact V1). clear V1.
      apply (proj1 (VAT_hsplit psegsAUS m1 vA v HL)) in V2. destruct V2 as (VLO & VH & VHI).
      destruct (nth_error (mv_h v) (Z.to_nat t)) as [[[k p] nn]|] eqn:NTH.
      2:{ exfalso. apply nth_error_None in NTH. lia. }
      pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE).
      rewrite EHS in VH.
      apply (proj1 (hcells_split3 psegsAUS m1 (vA + 192) pre (k, p, nn) post)) in VH. destruct VH as (VPRE & VE & VPOST).
      rewrite LPRE, Z2Nat.id in VE, VPOST by lia. unfold hcell in VE.
      replace (vA + 192 + 24 * t) with (vA + 24 * t + 192) in VE by lia.
      assert (FJ : firstn (Z.to_nat t) (mv_h v) = pre).
      { rewrite EHS, firstn_app, <- LPRE, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity. }
      assert (FJ1 : firstn (Z.to_nat (t + 1)) (mv_h v) = pre ++ [(k, p, nn)]).
      { replace (Z.to_nat (t + 1)) with (S (length pre)) by lia.
        rewrite EHS, firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity. }
      rewrite FJ in NONE.
      pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI V.
       
      zstep. brF_f K1. clear K1.
       
      zstep. zstep. zstep. zstep.
       
      assert (ESH : Z.shiftr (vA + 24 * t + 192) 3 + SHB = Z.shiftr vA 3 + SHB + (24 + 3 * t)).
      { replace (vA + 24 * t + 192) with (vA + 8 * (24 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH. shz_rdHF SZV (24 + 3 * t).
      zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small k) by lia.
      zstep.
       
      assert (NEXT : forall z6 z15 z28 z29 : word, ((k =? kind) && (p =? old))%bool = false ->
        evtF psegsAUS RNG POST
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (18446744073709551615 - (vA + 192))) z6 (Z_to_bv 64 384)
                   x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 old) (Z_to_bv 64 newp) (Z_to_bv 64 n) z15
                   (Z_to_bv 64 SHB) (Z_to_bv 64 (24 * t)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 x30 x31)
              F (Z_to_bv 64 (addr! (AddrAUS.f_dsl_hset + 0x6c))) fc None m1 (seg_rom psegsAUS))).
      { intros z6 z15 z28 z29 MISS.
        pose proof (hset_upd_snoc_none pre (k, p, nn) kind old newp n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
         
        zstep. zstep.
        destruct c as [|c'].
        -  
          replace (24 * t + 24) with 384 by lia. brF_f G2. try clear G2. zstep.
          zstep. release_frame FR ST sp. zstep. zstep.
          apply evtF_done. unfold POST, dsl_hset_postA.
          do 12 eexists. split; [reflexivity|].
          split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
          split; [| split; [exact ST| split; [split; [exact GOT| exact SHV]| ]]].
          + unfold hset_vmc. rewrite <- (firstn_all2 (n := Z.to_nat (t + 1)) (mv_h v)) by lia. rewrite NONE1.
            destruct KEEP as (VLO & VPRE & VPOST & VHI).
            apply (proj2 (VAT_hsplit psegsAUS m1 vA v HL)). split; [exact VLO|]. split; [| exact VHI].
            rewrite EHS. apply (proj2 (hcells_split3 psegsAUS m1 (vA + 192) pre (k, p, nn) post)).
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
       
      zstep. zstep. zstep.
      assert (ESH8 : Z.shiftr (vA + 24 * t + 200) 3 + SHB = Z.shiftr vA 3 + SHB + (25 + 3 * t)).
      { replace (vA + 24 * t + 200) with (vA + 8 * (25 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH8. shz_rdHF SZV (25 + 3 * t).
      zstep. zstep. if_false.
       
      zstep. zstep.
      destruct (Z.eq_dec p old) as [EP|NP].
      2:{ brF_f G1. try clear G1. apply NEXT. rewrite (proj2 (Z.eqb_neq p old) NP), Bool.andb_false_r. reflexivity. }
      subst p. brF_t G1. try clear G1.
       
      assert (UPD : hset_upd (mv_h v) kind old newp n = Some (pre ++ (kind, newp, n) :: post)).
      { rewrite EHS, hset_upd_app_none by exact NONE. cbn [hset_upd]. rewrite !Z.eqb_refl. reflexivity. }
      pose proof (munch_refl [(vA + 24 * t + 200, vA + 24 * t + 216)] m1) as MU2. pose proof (wmono_refl psegsAUS m1) as WM2.
       
      zstep. zstep. if_false.
      zstep.
       
      zstep. zstep. zstep.
      assert (ESH16 : Z.shiftr (vA + 24 * t + 208) 3 + SHB = Z.shiftr vA 3 + SHB + (26 + 3 * t)).
      { replace (vA + 24 * t + 208) with (vA + 8 * (26 + 3 * t)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH16. shz_rdHF SZV (26 + 3 * t).
      zstep. zstep. if_false.
       
      zstep.
       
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
          apply (proj2 (VAT_hsplit psegsAUS mx vA (set_h v (pre ++ (kind, newp, n) :: post)) HL')) end.
        cbn [mv_h set_h]. split; [| split].
        * eapply rw_cells_transport; [exact VLO | exact MU2 | exact WM2 | cbn; lia].
        * apply (proj2 (hcells_split3 psegsAUS _ (vA + 192) pre (kind, newp, n) post)). rewrite LPRE, Z2Nat.id by lia.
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
