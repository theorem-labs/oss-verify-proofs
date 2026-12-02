(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi Require ZiSyncLemP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_rkKitAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).


 
Definition wr_syncA (fl wrap : Z) : Z := if fl =? -1 then 0 else Z.land wrap (Z.lnot 4).

 
Lemma and5_bvI : forall w, Z_to_bv 64 (Z.land (Z.land w 18446744073709551615) 18446744073709551611) = Z_to_bv 64 (Z.land w (Z.lnot 4)).
Proof.
  intros w. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones w 64) by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 64) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land64_zeroI : forall w, -2^63 <= w < 2^63 -> (Z.land w 18446744073709551615 = 0 <-> w = 0).
Proof.
  intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [Z.div_mod_to_equations; lia| subst w; reflexivity].
Qed.

Lemma land1_64I : forall w, Z.land (Z.land w 18446744073709551615) 1 = Z.land w 1.
Proof. intros w. rewrite <- Z.land_assoc. reflexivity. Qed.

Lemma zx32_modI : forall w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.zx32 (Z_to_bv 64 w) = Z_to_bv 64 (w mod 2^32).
Proof.
  intros w. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma wr_syncA_range : forall fl wrap, -2^31 <= wrap < 2^31 -> -2^31 <= wr_syncA fl wrap < 2^31.
Proof.
  intros fl wrap Hw. unfold wr_syncA. destruct (fl =? -1); [lia|].
  assert (E : Z.land wrap (Z.lnot 4) / 2^31 = wrap / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land. change (Z.shiftr (Z.lnot 4) 31) with (-1).
    rewrite Z.land_m1_r. reflexivity. }
  Z.div_mod_to_equations. lia.
Qed.

Section FoundA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  

  Definition found_spillsA (S : Z) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (S + 28)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (Z.shiftr (S + 8) 3 + 2147450880)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (S + 8))].

  

  Definition isync_found_preA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S fl tout : Z) (j0 j8 j16 j24 : word)
           (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
       
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng SB 32 -> 0 < SB -> (S + 7176 <= SB \/ SB + 32 <= S) ->
      (pv + 112 <= SB \/ SB + 32 <= pv) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SB [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j16; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j24] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 28) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz fl)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz tout)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG SB 32 ->
       
      (forall (mX : mem) (y11 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SB, SB + 32)] m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX SB (found_spillsA S) ->
         Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x4f0))) (wz SB) x3 x4 x5 x6 x7 x8
                    (wz (Z.shiftr (pv + 40) 3 + 2147450880)) (wz pv) y11 x12 (wz (S + 28)) x14 x15 x16 x17 x18 (wz pv)
                    (wz (pv + 40)) (wz 2147450880) x22 (wz tout) (wz fl) x25 x26
                    (wz (Z.shiftr (S + 28) 3 + 2147450880)) x28 x29 x30 x31)
               FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR) fc None mX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 (wz (S + 8)) (wz S)
                 (wz 2147450880) x22 (wz (Z.shiftr (S + 8) 3 + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x4a8))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  Lemma isync_found_preA_ok : isync_found_preA.
  Proof.
    unfold isync_found_preA.
    intros RNG FR fc Q m SB pv S fl tout j0 j8 j16 j24
      x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB16 SBM SB0 ASB APB CSP CFL CTO RFL RTO SZS SZP RS RSS RP RPS RSB K.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM, SBM.
    unfold shz0 in SZS, SZP. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat in SZP.
    unfold shadow_of, SHB in SZS, SZP, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    pose proof (munch_refl [(SB, SB + 32)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    assert (E28 : SVS + 3 = Z.shiftr (S + 28) 3 + 2147450880)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E40 : SVP + 5 = Z.shiftr (pv + 40) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 28) 3.
    sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
     
    hide SZP.
     
    zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 40) 5.
     
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB SBM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. if_false.
     
    zstep. zstep. rewrite (Stdio_pure.sx32_small fl) by lia. zstep. zstep. zstep.
    apply evtF_done.
    rewrite E40, E28.
    eapply K; [exact MU| exact WM| exact MI|].
    unfold found_spillsA. exact CSP.
  Qed.

  

  Definition isync_found_tailA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SB pv S fl tout tinN : Z) (ti3 to3 md3 wr3 fl3 wb3 win3 : Z)
           (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
       
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 ->
      (pv + 112 <= S \/ S + 7176 <= pv) ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng SB 32 -> 0 < SB -> (S + 7176 <= SB \/ SB + 32 <= S) ->
      (pv + 112 <= SB \/ SB + 32 <= pv) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SB (found_spillsA S) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz ti3)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz to3)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz md3)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz wr3)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 28) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz fl3)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 68) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz wb3)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz win3)] ->
      -2 ^ 31 <= fl < 2 ^ 31 -> 0 <= tout < 2 ^ 64 -> 0 <= tinN < 2 ^ 64 ->
      -2 ^ 31 <= wr3 < 2 ^ 31 -> 0 <= wb3 < 2 ^ 32 -> 0 <= win3 < 2 ^ 64 -> (wb3 = 0 -> win3 = 0) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG SB 32 ->
       
      (forall (mX : mem) (y9 y10 y12 y13 y15 y18 y19 y20 y23 y24 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32);
                (S + 68, S + 72)] m mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz tinN)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz tout)] ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz 16191)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (wr_syncA fl wr3))] ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 28) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz fl)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 68) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (if wb3 =? 0 then 15 else wb3))] ->
         Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 y9 y10 (wz 0) y12 y13 x14 y15 x16 x17 y18 y19 y20 (wz 2147450880) x22
                    y23 y24 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz tinN) (wz (Z.shiftr (S + 28) 3 + 2147450880))
                    x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x5fc))) fc None mX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 (wz (Z.shiftr (pv + 40) 3 + 2147450880)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz (pv + 16)) (wz pv) (wz (pv + 40)) (wz 2147450880) x22 (wz tout) (wz fl)
                 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz tinN) (wz (Z.shiftr (S + 28) 3 + 2147450880))
                 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x4f0))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  Lemma isync_found_tailA_ok : isync_found_tailA.
  Proof.
    unfold isync_found_tailA.
    intros RNG FR fc Q m SB pv S fl tout tinN ti3 to3 md3 wr3 fl3 wb3 win3
      x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31
      MI S16 SM S0 PM P0 P8 APS SB16 SBM SB0 ASB APB CSP CTI CTO CMD CWR CFL CWB CWN
      RFL RTO RTI RWR RWB RWN WZ SZS SZP RS RSS RP RPS RSB K.
    unfold found_spillsA in CSP.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM, SBM.
    unfold shz0 in SZS, SZP. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat in SZP.
    unfold shadow_of, SHB in SZS, SZP, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    assert (E28 : Z.shiftr (S + 28) 3 + 2147450880 = SVS + 3)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = SVS + 1)
      by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - S0 S16; Z.div_mod_to_equations; lia).
    assert (E16 : Z.shiftr (pv + 16) 3 + 2147450880 = SVP + 2)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    assert (E40 : Z.shiftr (pv + 40) 3 + 2147450880 = SVP + 5)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - P0; Z.div_mod_to_equations; lia).
    rewrite E8 in CSP. rewrite E16, E40, E28. rewrite E16, E28 in K.
    pose proof (munch_refl [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20);
                            (S + 28, S + 32); (S + 68, S + 72)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    sh_rd SZP 2. zstep. zstep. if_false. hide SZP. zstep.
     
    unhide SZP. unfold u8ro in SZP.
    eapply ShadowKitA.bytes_at_munch in SZP;
      [| exact MU | intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
                    clear - Hi SVPB PM SM; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?B ?l => change (u8ro sg mm B l) in SZP end.
    sh_rd SZP 5. zstep. zstep. if_false. zstep.
     
    sh_rd SZS 3. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (wr_syncA_range fl wr3 RWR) as RWS.
     
    match goal with |- evtF ?sg ?RN ?QQ (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (MEET : forall a3v : word, a3v = wz (wr_syncA fl wr3) ->
                evtF sg RN QQ (MS (bvmap_set (13%bv : reg) a3v R) FF
                                  (Z_to_bv 64 (addr! (AddrAUS.f_inflateSync + 0x550))) fcc rv mm ro))
    end.
    { intros a3v EA3. subst a3v.
      

      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep.
      

      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep. zstep.
      if_cases KB; zify_cond KB.
      all: lazymatch type of KB with
           | ~ _ =>
                
               let KN := fresh "KN" in
               assert (KN : wb3 <> 0) by (intros E; apply KB; apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.sx32_u0 _ RWB)); exact E);
               replace (if wb3 =? 0 then 15 else wb3) with wb3 in K
                 by (rewrite (proj2 (Z.eqb_neq _ _) KN); reflexivity)
           | _ = _ =>
               

               let KZ := fresh "KZ" in let W0 := fresh "W0" in
               assert (KZ : wb3 = 0) by exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.sx32_u0 _ RWB) KB);
               pose proof (WZ KZ) as W0; subst wb3 win3;
               zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false; zstep; zstep;
               if_true; sh_rd SZS 8; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep
           end.
      

      all: (sh_rd SZS 1; zstep; rewrite ?(sxb_small 0) by lia; zstep; if_false; zstep; zstep; zstep; zstep).
      all: apply evtF_done.
      all: eapply K; [exact MU| exact WM| exact MI| exact CTI| exact CTO| exact CMD| exact CWR| exact CFL| exact CWB]. }
    if_cases KF; zify_cond KF.
    -  
      zstep. eapply MEET. unfold wr_syncA. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.flags_m1 fl RFL KF). reflexivity.
    -  
      zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. rewrite (Stdio_pure.sx32_small wr3) by lia. zstep. zstep. eapply MEET.
      assert (FLn : fl <> -1) by (intros E; apply KF; rewrite E; reflexivity).
      unfold wr_syncA. rewrite (proj2 (Z.eqb_neq _ _) FLn). apply and5_bvI.
  Qed.
End FoundA.
