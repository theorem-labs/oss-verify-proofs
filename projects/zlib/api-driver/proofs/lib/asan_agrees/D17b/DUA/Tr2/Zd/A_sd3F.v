(*              (ASan deflate): the walk of DUA/Zd/A_sdStmt's asdA_adl: deflateSetDictionary from adler32's return
   (strm->adler, wrap := 0, the cut, next_in / avail_in) to fill_window's entry.
   zlib 1.4 (                 ;                  holds the code read): + 0x1dc .. + 0x1f8, then the common path from
   + 0x230. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_dikitF A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

Section Walk.
Context {rc : runConstT}.

Lemma asdA_adl_ok : asdA_adl.
Proof.
  unfold asdA_adl.
  intros RNG F fc sp lo pv S Q m dp dl ad wsz nxt avl adl0 jA j40 j48 j56 j64 jB
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV ZAD SW SWZ SZP SZS DPR DLR ADR WSR NXR AVR DPDL K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_SD_RA_ADL, A_SD_RA_FW, asdA_frame, asdA_fwframe in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* the frame's 112 bytes at 80 .. 191: the slot 80 apart *)
  apply (rw_cells_split_CB psegs m (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64] 112 jB _
           [8%nat; 104%nat]) in FR; [| reflexivity].
  cbn [app mk_CB_cells] in FR.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *. unfold SHB in SZP, SZS, RPVS, RSS, K |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 96) 12. sh_atx ESVS SVS S (S + 48) 6.
  pose proof (munch_refl [(sp - 304, sp); (pv, pv + 12); (pv + 96, pv + 104); (S + 48, S + 52)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* lbu a1,0(s3) = shadow(pv + 96) ; bnez ; sd a0 -> strm->adler ; ld a0,192(sp) ; mv a1,s2 ; mv a2,s5 ; mv s2,s6 ;
     j + 0x230 *)
  sh_rd SZP 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
  (* lb a3,0(s11) = shadow(S + 48) ; bnez ; sw zero -> wrap *)
  sh_rd SZS 6. zstep. sx0. zstep. if_false. zstep.
  (* add s4,s1,80 ; srl ; add ; lb shadow(S + 80) ; bnez ; lw a3 = w_size ; bltu a2,a3 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wsz) by lia. zstep.
  (* TAILW: + 0x280, with the kept dictionary in a1 / a2 *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAILW : forall (d1 d2 : Z) (a3' : word), d1 = asd_dp dp dl wsz -> d2 = asd_dl dl wsz ->
      evtF psegs RNG Q
        (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 2147450880) (Z_to_bv 64 S) (Z_to_bv 64 pv)
                 (Z_to_bv 64 d1) (Z_to_bv 64 d2) a3' y14 y15 y16 y17
                 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (SVP + 12)) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl)
                 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
                 (Z_to_bv 64 (SVS + 6)) y28 y29 y30 y31)
            F (Z_to_bv 64 (AddrA.f_deflateSetDictionary + 0x280)) fc None M0 (seg_rom psegs)))
  end.
  { intros d1 d2 a3' E1 E2.
    assert (D1R : 0 < d1 < 2 ^ 64) by (subst d1; unfold asd_dp; destruct (Z.leb_spec wsz dl); lia).
    assert (D2R : 0 <= d2 < 2 ^ 31) by (subst d2; unfold asd_dl; destruct (Z.leb_spec wsz dl); lia).
    (* + 0x280: add a5,a0,8 ; srl a3,a5,3 ; add a3,a3,s0 ; sd a3,72(sp) ; lb a3,0(a3) = shadow(pv + 8) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP 1. zstep. sx0. zstep. if_false.
    (* + 0x298: sd a5,80(sp) ; srl a3,a0,3 ; add ; sd a3,56(sp) ; lbu shadow(pv) ; bnez *)
    zstep. zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
    zstep. sh_rd SZP 0. zstep. zstep. if_false.
    (* ld a3 = next_in ; sd a3,48(sp) ; lw a3 = avail_in ; sd a3,64(sp) ; sd a1 -> next_in ; sw a2 -> avail_in ;
       mv a0,s1 ; jal fill_window *)
    zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
    replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) in FR by (unfold id in ESVP; rewrite ESVP; lia).
    replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    sh_back ESVS SVS S (S + 48) 6. sh_back ESVP SVP pv (pv + 96) 12.
    subst d1 d2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (SZS1 : shz0 psegs mm S 5968)
        by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
      assert (RT1 : rt_cellsA mm)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZPV | exact ZAD | exact SW
              | exact SWZ | exact SZP1 | exact SZS1]. }
  destruct (Z_lt_le_dec dl wsz) as [LT|GE].
  - (* bltu taken -> + 0x280, no cut *)
    brF_t K8. clear K8. eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
  - (* bltu not taken: the cut at + 0x258 *)
    brF_f K8. clear K8.
    (* the cut: srl a3,s4,3 ; add ; lb shadow(S + 80) ; bnez ; lw a3 = w_size ; subw ; slli 32 ; srli 32 ; add a1 ; mv a2,a3 *)
    zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. sx0. zstep. if_false.
    zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap_id32 by lia. zstep. zstep.
    rewrite (Z.mod_small (dl - wsz) 4294967296) by lia. zstep. zstep.
    eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
Qed.

End Walk.
