(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a Callee6a CalleeF6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SerializerFrameAllocationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_entryA A_armexitA A_minvA A_dnoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzArithA.
Lemma ser_entW_out : forall L lo SP0 SPF x, 0 <= lo -> lo + 4096 <= SPF -> SPF + 160 <= SP0 -> SP0 <= 2^47 ->
  outside (vnv_entW L lo SP0) x ->
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L ++
       stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) x
  /\ outside [(SP0 + -160, SP0)] x.
Proof.
  intros L lo SP0 SPF x L0 LS FS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF - 4096) + Z.of_nat (nshz (SPF - 4096) 4096) <= shadow_of SP0).
  { rewrite ShzArithA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section SerShz.
  Context {rc : runConstT}.

  Lemma ser_shz0_back : forall L (m m0 m' : word -> option byte) lo SP0 SPF W,
    ATOP <= lo -> lo + W <= SP0 -> SP0 - W + 4096 < SPF -> (SP0 - W) mod 32 = 0 -> SP0 mod 16 = 0 -> SPF mod 32 = 0 ->
    SPF + 160 <= SP0 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
    stk_shz0 psegsAS m SP0 W -> munch [(SP0 + -160, SP0)] m m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L ++
       stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) m0 m' ->
    stk_shz0 psegsAS m' SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK ->
    stk_shz0 psegsAS m' SP0 W.
  Proof.
    intros L m m0 m' lo SP0 SPF W LOA LOW WS W32 SP16 SF32 SFB SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SP0 - W <= P -> P + len <= SP0 -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF - 4096 \/ SPF <= P) ->
                      shz0 psegsAS m P len -> shz0 psegsAS m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi. clear H MU AGO SZ SZ'.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegsAS m' (SP0 - W) (SPF - 4096 - (SP0 - W))).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegsAS m' SPF (SP0 - SPF)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF - 4096) with (SP0 - W + (SPF - 4096 - (SP0 - W))) in SZ' by lia.
    pose proof (shz0_app psegsAS m' (SP0 - W) (SPF - 4096 - (SP0 - W)) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace SPF with (SP0 - W + (SPF - 4096 - (SP0 - W) + 4096)) in A3 at 1 by lia.
    pose proof (shz0_app psegsAS m' (SP0 - W) (SPF - 4096 - (SP0 - W) + 4096) (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (SPF - 4096 - (SP0 - W) + 4096 + (SP0 - SPF)) with W in A123 by lia. exact A123.
  Qed.
End SerShz.

Lemma ser_carve : forall (m : word -> option byte) lo SP0, stk psegsAS m lo SP0 -> lo <= SP0 - 160 ->
  stk psegsAS m lo (SP0 + -160) /\
  exists (b0 jg b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : list byte),
    rw_cells psegsAS m (SP0 + -160) [CB 8 b0; CB 48 jg; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7;
                                   CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13].
Proof.
  intros m lo SP0 ST L0.
  destruct (stk_carve psegsAS m lo SP0 160 ST ltac:(cbn; lia)) as [ST' [junk FR]].
  change (Z.of_nat 160) with 160 in ST', FR. replace (SP0 - 160) with (SP0 + -160) in ST', FR by lia.
  split; [exact ST'|].
  apply (rw_cells_split_CB psegsAS m (SP0 + -160) [] 160 junk [] [8; 48; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 15 eexists. exact FR.
Qed.

Section SerEntA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Hypothesis HSM2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.SerializerFrameAllocationA.stack_malloc_any6a AHEAPa 2.

   
  Lemma ser_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SP0 SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrAS.img_hi <= lo -> ATOP <= lo -> lo + W <= SP0 -> 8448 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 -> SP0 mod 16 = 0 ->
    SPF mod 32 = 0 -> SP0 - 176 <= SPF <= SP0 - 160 ->
    stk psegsAS m lo SP0 -> mem_inv psegsAS m -> shbase_ok psegsAS m -> uar_on psegsAS m ->
    rw_cells psegsAS m A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    AHEAPa L RNG st LB m -> EntryKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
    SP0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
    stk_shz0 psegsAS m SP0 W ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F : Z) (jg : list byte)
            (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch (vnv_entW L lo SP0) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fk_keep LB m m' ->
       mem_inv psegsAS m' -> stk psegsAS m' lo SPF ->
       shbase_ok psegsAS m' -> uar_on psegsAS m' -> rw_cells psegsAS m' A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegsAS m' SP0 W ->
       ((F = 0 /\ AHEAPa L RNG st LB m')
        \/ (0 < F /\ F mod 64 = 0
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L <= F
            /\ F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2
                 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
            /\ AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 2) F
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2) :: LB) m'
            /\ shz0 psegsAS m' F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ shw psegsAS m' F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)
            /\ exists (j0 j1 j2 : word) (jk : list byte),
                 rw_cells psegsAS m' F
                   [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2 - 32)) jk;
                    C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag L 2 F))])) ->
       rw_cells psegsAS m' (SP0 + -160) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (SP0 + -152) [CB 48 jg] ->
       rw_cells psegsAS m' (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       Q (MS (mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF) (Z_to_bv 64 F)
                  y11 y12 y13 y14 y15 y16 y17 x18 x13 x11 x12 x10 (Z_to_bv 64 SHB) x24 x25 x26 x27 y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_SMRET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP16 SF32 SFB ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, A_entryA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_SER, A_SER_SMRET in *.
    pose proof (munch_refl [(SP0 + -160, SP0)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep.
    destruct (ser_carve m lo SP0 ST ltac:(lia)) as [ST1 (b0 & jg & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & FR)].
    clear ST. rename ST1 into ST.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. if_false. zstep. zstep.
     
    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m1 [(SP0 + -160, SP0)] HA MU WM _).
      constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (ULD : Z.land (SP0 + -160) 18446744073709551584 = SPF).
    { rewrite land_m32 by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    eapply evtF_cut.
    { eapply (HSM2 L RNG st LB m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 192 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - right; right; left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK. lia.
      - lia.
      - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegsAS m (SPF - 4096) 4096).
        { apply (shz0_sub psegsAS m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & OUT).
    subst ms'.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs)
      with (seg_rom psegsAS).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
     
    assert (DJ : forall x, (0 <= x < AddrAS.img_hi \/ SP0 + -160 <= x < SP0) ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L ++
                   stk_out SPF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    assert (ST' : stk psegsAS m' lo (SP0 + -160)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in MI', SZ', OUT.
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (A_armexitA.outside_decA [(SP0 + -160, SP0)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegsAS m' (SP0 + -160) _ |- _ =>
          eapply (A_armexitA.cells_someA m' (SP0 + -160)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
     
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
      change (rw_cells psegsAS m' (SP0 + -160) ([c0] ++ [c1] ++ rest)) in FR end.
    apply rw_cells_app in FR. destruct FR as [FR0 FR12]. apply rw_cells_app in FR12. destruct FR12 as [FR1 FR2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR1, FR2.
    assert (STF : stk psegsAS m' lo SPF).
    { destruct (stk_split psegsAS m' lo SPF (SP0 + -160) ST' ltac:(lia)) as [S1 _]. exact S1. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (ser_entW_out L lo SP0 SPF (bv_unsigned x) LO0 ltac:(lia) ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact STF.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - eapply (ser_shz0_back L m m1 m' lo SP0 SPF W); try eassumption; try lia.
    - exact OUT.
    - exact FR0.
    - replace (SP0 + -152) with (SP0 + -160 + 8) by lia. exact FR1.
    - replace (SP0 + -104) with (SP0 + -160 + 8 + 48) by lia. exact FR2.
  Qed.
End SerEntA.
