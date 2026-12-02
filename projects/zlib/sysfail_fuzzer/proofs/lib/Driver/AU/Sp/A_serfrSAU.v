(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanSetShF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA.

Definition A_DSL_SER : Z := AddrAUS.f_dsl_serialize.

Definition A_SER_SMRET : Z := (addr! (AddrAUS.f_dsl_serialize + 0x7c)).

Definition A_SER_DISP : Z := (addr! (AddrAUS.f_dsl_serialize + 0x184)).

Definition A_SER_TAIL : Z := (addr! (AddrAUS.f_dsl_serialize + 0x784)).

Definition ser_shpat : list cell :=
  map (fun x => C1 (Z_to_bv 8 x))
    ([-15; -15; -15; -15;
      -8; -14; -8; -14;  -8; -14; -8; -14;  -8; -14; -8; -14;  -8; -14; -8; -14;  -8; -14; -8; -14;  -8; -14; -8; -14;
      -14; -14; -8; -14;  -8; -13; -13; -13]).

Definition ser_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Lemma ser_entW_out : forall L lo SPF x, 0 <= lo -> lo + 4096 + 160 <= SPF -> SPF <= 2^47 ->
  outside (vnv_entW L lo SPF) x ->
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       stk_out (SPF + -160) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x
  /\ outside [(SPF + -160, SPF)] x.
Proof.
  intros L lo SPF x L0 LS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF + -160 - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF + -160 - 4096) + Z.of_nat (nshz (SPF + -160 - 4096) 4096) <= shadow_of SPF).
  { rewrite ShzArithA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section SerShzBack.
  Context {rc : runConstT}.

  Lemma ser_shz0_back : forall L (m m0 m' : word -> option byte) lo SPF W,
    ATOP <= lo -> lo + W <= SPF -> 8384 <= W -> W mod 32 = 0 -> SPF mod 32 = 0 -> SPF <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    stk_shz0 psegsAUS m SPF W -> munch [(SPF + -160, SPF)] m m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       stk_out (SPF + -160) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m0 m' ->
    stk_shz0 psegsAUS m' (SPF + -160) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    stk_shz0 psegsAUS m' SPF W.
  Proof.
    intros L m m0 m' lo SPF W LOA LOW W0 W32 SP32 SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SPF - W <= P -> P + len <= SPF -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF + -160 - 4096 \/ SPF + -160 <= P) ->
                      shz0 psegsAUS m P len -> shz0 psegsAUS m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegsAUS m' (SPF - W) (W - 4256)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegsAUS m' (SPF + -160) 160).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF + -160 - 4096) with (SPF - W + (W - 4256)) in SZ' by lia.
    pose proof (shz0_app psegsAUS m' (SPF - W) (W - 4256) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace (SPF + -160) with (SPF - W + (W - 4256 + 4096)) in A3 by lia.
    pose proof (shz0_app psegsAUS m' (SPF - W) (W - 4256 + 4096) 160 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (W - 4256 + 4096 + 160) with W in A123 by lia. exact A123.
  Qed.
End SerShzBack.

Section SerFrA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Lemma ser_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrAUS.img_hi <= lo -> ATOP <= lo -> lo + W <= SPF -> 8384 <= W -> W mod 32 = 0 -> SPF <= 2^47 -> SPF mod 32 = 0 ->
    stk psegsAUS m lo SPF -> mem_inv psegsAUS m -> shbase_ok psegsAUS m -> uar_on psegsAUS m ->
    rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    SPF <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    stk_shz0 psegsAUS m SPF W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 3 ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F3 : Z) (jr : list byte) (j0 j1 j2 : word) (jk : list byte)
            (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word),
       munch (vnv_entW L lo SPF) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (SPF + -160) ->
       shbase_ok psegsAUS m' -> uar_on psegsAUS m' -> rw_cells psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegsAUS m' SPF W ->
       0 < F3 -> F3 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F3 ->
       F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) m' ->
       shz0 psegsAUS m' F3 512 -> shw psegsAUS m' F3 512 ->
       rw_cells psegsAUS m' F3 [C8 j0; C8 j1; C8 j2; CB 480 jk;
                             C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3))] ->
       rw_cells psegsAUS m' (SPF + -160) (C8 (Z_to_bv 64 0) :: CB 48 jr :: ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       Q (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160))
                  (Z_to_bv 64 F3) y11 y12 y13 y14 y15 y16 y17 x18 x19 x13 x11 x12 x10 x24 x25 x26 (Z_to_bv 64 SHB)
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_SMRET) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_SER) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP32 ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_DSL_SER, A_SER_SMRET in *.
    pose proof (munch_refl [(SPF - 160, SPF)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    zstep. carve_frame 160%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. if_false. zstep. zstep.

    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m1 [(SPF - 160, SPF)] HA _ WM _).
      - replace (SPF - 160) with (SPF + -160) by lia. exact MU.
      - constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (SAL : (SPF + -160) / 32 * 32 = SPF + -160) by (Z.div_mod_to_equations; lia).

    rewrite ?(land_m32 (SPF + -160)) by lia. rewrite ?SAL.
    eapply evtF_cut.
    { eapply (HSM L RNG st LB m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 288 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - right; right; right; left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - lia.
      -
        unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegsAUS m (SPF + -160 - 4096) 4096).
        { apply (shz0_sub psegsAUS m (SPF - W) W); [lia|Z.div_mod_to_equations; lia|lia|Z.div_mod_to_equations; lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      -
        intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(Z.div_mod_to_equations; lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by (Z.div_mod_to_equations; lia).
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F' & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs)
      with (seg_rom psegsAUS).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.

    assert (DJ : forall x, (0 <= x < AddrAUS.img_hi \/ SPF + -160 <= x < SPF) ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
                   stk_out (SPF + -160) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].

    assert (ST' : stk psegsAUS m' lo (SPF + -160)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in MI', SZ', SZF, SWF, FRC.

    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.outside_decA [(SPF + -160, SPF)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegsAUS m' (SPF + -160) _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA m' (SPF + -160)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (ser_entW_out L lo SPF (bv_unsigned x) LO0 ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact ST'.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    -
      eapply (ser_shz0_back L m m1 m' lo SPF W); try eassumption; lia.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in FIN2. exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exact FRC.
    - exact FR.
  Qed.

  Lemma ser_setupA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SPF F3 : Z)
      (j0 j1 j2 FLW : word) (jk jr : list byte)
      (y1 x3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 x19 r20 r21 r22 r23 x24 x25 x26 y28 y29 y30 y31 : word)
      (x1 x8 x9 x20 x21 x22 x23 x27 : word) (FRG : bvmap 5 word) (fc : bv 32),
    0 < F3 -> F3 mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
    F3 + 512 <= SPF + -160 -> ATOP + 4096 <= SPF -> SPF <= 2^47 -> SPF mod 32 = 0 ->
    shz0 psegsAUS m F3 512 -> shw psegsAUS m F3 512 ->
    rw_cells psegsAUS m F3 [C8 j0; C8 j1; C8 j2; CB 480 jk; C8 FLW] ->
    rw_cells psegsAUS m (SPF + -160) (C8 (Z_to_bv 64 0) :: CB 48 jr :: ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F3 512 -> rng RNG (shadow_of F3) 64 -> rng RNG (SPF - 160) 160 ->
    (forall (m' : word -> option byte) (jr' : list byte) (a1 a2 a3 a4 s7 : word),
       munch [(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)] m m' -> wmono psegsAUS m m' ->
       mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAUS.a_dsl_serialize_3); C8 (Z_to_bv 64 A_DSL_SER); CB 480 jk; C8 FLW] ->
       rw_cells psegsAUS m' (shadow_of F3) (ser_shpat ++ repeat (C1 (Z_to_bv 8 0)) 28) ->
       rw_cells psegsAUS m' (SPF + -160)
         (C8 (Z_to_bv 64 0) :: CB 40 jr' :: C8 (Z_to_bv 64 F3) :: ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       bv_unsigned s7 = (bv_unsigned r23 - 1) mod 2^64 ->
       Q (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7
                  (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) (Z_to_bv 64 5) a1 a2 a3 a4 y15 y16 y17
                  (Z_to_bv 64 (shadow_of F3)) (Z_to_bv 64 F3) r20 r21 r22 s7 x24 (Z_to_bv 64 F3) x26 (Z_to_bv 64 SHB)
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_DISP) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160))
               (Z_to_bv 64 F3) y11 y12 y13 y14 y15 y16 y17 x18 x19 r20 r21 r22 r23 x24 x25 x26 (Z_to_bv 64 SHB)
               y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_SER_SMRET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros F0 F64 ABK FBL SPA SPH SP32 SZF SWF FRC FRM MI RIMG RFR RFS RFM K.
    unfold A_SER_SMRET, A_SER_DISP, A_DSL_SER, ser_saves in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F3) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK; lia. }

    assert (SBR : AddrAUS.img_hi <= Z.shiftr F3 3 + SHB /\ Z.shiftr F3 3 + SHB + 64 <= SPF + -160 /\
                  (Z.shiftr F3 3 + SHB + 64 <= F3 \/ F3 + 512 <= Z.shiftr F3 3 + SHB)).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (N64 : nshz F3 512 = 64%nat).
    { unfold nshz. replace (Z.shiftr (F3 + 512 - 1) 3 - Z.shiftr F3 3 + 1) with 64; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegsAUS m (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N64 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegsAUS m (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)])) in SHC.
    pose proof (munch_refl [(SPF + -160, SPF); (F3, F3 + 24)] m) as MU2. pose proof (wmono_refl psegsAUS m) as WM2.
    pose proof (munch_refl [(SPF + -160, SPF); (F3, F3 + 24); (Z.shiftr F3 3 + SHB, Z.shiftr F3 3 + SHB + 36)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.

    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegsAUS mc (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. change (shadow_of F3) with (Z.shiftr F3 3 + SHB) in RFS. set (SBa := Z.shiftr F3 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F3 3 + SHB)) by reflexivity.
    clearbody SBa.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegsAUS mc SBa (repeat (C1 (Z_to_bv 8 0)) 64)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 64)] mc) as MU3; pose proof (wmono_refl psegsAUS mc) as WM3 end.

    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).

    do 4 (zstep; try rewrite le1_Z; try mem_after_store).

    zstep.
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    zstep.

    do 7 (zstep; try rewrite le1_Z; try mem_after_store). do 7 (zstep; try rewrite le1_Z; try mem_after_store).
    do 7 (zstep; try rewrite le1_Z; try mem_after_store). do 7 (zstep; try rewrite le1_Z; try mem_after_store).

    zstep.
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E14, ?E13, ?E8 in SHC1.

    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr F3 3 + SHB) with (shadow_of F3) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| eassumption| | eassumption| ].
    - unfold ser_shpat. cbn [map repeat app]. exact SHC1.
    - rewrite ?Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). f_equal; try lia.
  Qed.

  Lemma ser_relA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SPF F' : Z) (hdr : word) (fv : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F' in
    AddrAUS.img_hi <= F' -> F' mod 64 = 0 -> F' + 512 <= SPF - 160 ->
    (shadow_of F' + 64 <= F' \/ F' + 512 <= shadow_of F') -> AddrAUS.img_hi <= shadow_of F' -> shadow_of F' + 64 <= SPF - 160 ->
    AddrAUS.img_hi <= FL -> FL + 1 <= SPF - 160 -> (FL + 1 <= F' \/ F' + 512 <= FL) ->
    (FL + 1 <= shadow_of F' \/ shadow_of F' + 64 <= FL) -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F'
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) m ->
    rw_cells psegsAUS m F' [C8 hdr] ->
    rw_cells psegsAUS m (F' + 504) [C8 (Z_to_bv 64 FL)] ->
    rw_cells psegsAUS m FL [C1 fv] ->
    rw_cells psegsAUS m (SPF + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of F') 64 ->
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 -> rng RNG FL 1 ->
    rng RNG (SPF - 160) 160 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAUS m' -> AHEAPa L RNG st LB m' ->
       Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 t0 t1 t2 x8 x9 y20 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (SPF + -160)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -160)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') y20 y21 y22 y23 y24 (Z_to_bv 64 F') y26 y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_SER_TAIL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Q RNG L st LB m SPF F' hdr fv x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 FR fc FL
           F0 F64 FBL SHS SH0 SHL FLI FLB FLF FLS SP47 SP32 HP HDR TAIL FLC SAV MAPS MI RIMG RFR RFS RFL RSF K.
    unfold A_SER_TAIL, ser_saves in *.
    pose proof (RTMS _ _ _ _ _ HP) as RTM.
    remember (shadow_of F') as SHF eqn:HSHF.
    pose proof (munch_refl [(F', F' + 8)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.

    zstep. zstep. zstep.

    zstep. brF_f Br. try clear Br. zstep. zstep. zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (GRk : forall x, m x <> None -> mk x <> None);
      [ intros x Hx; destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.outside_decA [(F', F' + 8)] (bv_unsigned x))
          as [O|(l & h & IN & R)];
        [ rewrite (MU x O); exact Hx
        | cbn in IN; destruct IN as [E|[]]; injection E as <- <-;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA mk F'); [eassumption| exact F0| cbn [cells_size csize Nat.add]; lia] ] |];
      assert (MAPk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk SHF 64)
        by (intros x Hx; apply GRk; apply MAPS; exact Hx);
      assert (RTMk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset mk);
      [ destruct RTM as [C1 C2]; split;
        (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [eassumption| lia| lia|];
         intros x Hx; split;
         [ unfold mrd; rewrite (MU (Mem.wa x)); [reflexivity|];
           rewrite Mem.wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia
         | intros W0; apply WM; exact W0 ]) |]
    end.
    eapply evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanSetShF6a.set_shadow_f5_run6aF RNG
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ SHF 64);
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      all: first [ assumption | reflexivity | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FIL3 & SO3 & GR3 & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in MI3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.

    lazymatch goal with M : munch _ m ?mk |- _ =>
      assert (MU3 : munch [(F', F' + 8); (SHF, SHF + 64); (FL, FL + 1)] m m3);
      [ intros x Hx; cbn [outside] in Hx; destruct Hx as (H1 & H2 & H3 & _);
        rewrite (SO3 x) by lia; apply M; cbn [outside]; repeat split; try exact I; lia |];
      assert (WM3 : wmono psegsAUS m m3) by (intros x Hx; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS _ _ GR3); apply WM; exact Hx);
      assert (GR3' : forall x, m x <> None -> m3 x <> None) by (intros x H; apply GR3; apply GRk; exact H);
      assert (TAIL3 : rw_cells psegsAUS m3 (F' + 504) [C8 (Z_to_bv 64 FL)]);
      [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_agreeA; [eassumption|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (SAV3 : rw_cells psegsAUS m3 (SPF + -104)
                       [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]);
      [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_agreeA; [eassumption|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (FLC3 : rw_cells psegsAUS m3 FL [C1 fv]);
      [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_agreeA; [exact FLC|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |]
    end.

    clear MU WM TAIL SAV FLC HDR.
    change (id (munch [(F', F' + 8); (SHF, SHF + 64); (FL, FL + 1)] m m3)) in MU3.
    change (id (wmono psegsAUS m m3)) in WM3.
    pose proof (munch_refl [(FL, FL + 1)] m3) as MU. pose proof (wmono_refl psegsAUS m3) as WM.

    zstep. zstep. zstep.

    zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    apply evtF_done.
    unfold id in MU3, WM3.
    subst SHF.
    lazymatch goal with M : munch [(FL, FL + 1)] m3 ?mf |- _ =>
      assert (MUf : munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m mf);
      [ intros x Hx; pose proof Hx as Hx'; cbn [outside] in Hx'; destruct Hx' as (_ & _ & H3 & _);
        rewrite (M x) by (cbn [outside]; split; [exact H3| exact I]); apply MU3; exact Hx |];
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.outside_decA [(FL, FL + 1)] (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (M x O); apply GR3'; exact Hx
        | cbn in IN; destruct IN as [E|[]]; injection E as <- <-;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA mf FL); [eassumption| exact FLI| cbn [cells_size csize Nat.add]; lia] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegsAUS mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact MUf| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply MUf; cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx; change (2 ^ (6 + 3) / 8) with 64 in Hx; repeat split; try exact I; subst FL; lia
    end.
  Qed.

  Lemma ser_evtF_join : forall RNG (P : machine_state -> Prop) ms,
    evtF psegsAUS RNG (fun ms' => evtF psegsAUS RNG P ms') ms -> evtF psegsAUS RNG P ms.
  Proof. intros RNG P ms H. eapply evtF_cut; [exact H| intros ms' H'; exact H']. Qed.

  Definition ser_bad_postA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (lo SPF W : Z) (m : word -> option byte) (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (FRG : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FRG (ret_pc x1) fc None m' (seg_rom psegsAUS)
      /\ munch (vnv_entW L lo SPF) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
      /\ stk psegsAUS m' lo SPF /\ stk_shz0 psegsAUS m' SPF W
      /\ AHEAPa L RNG st LB m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m'.

  Lemma ser_bad_rawA : forall (RNG : footprint) L st LB (m : word -> option byte) (SPF lo W k : Z)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrAUS.img_hi <= lo -> ATOP <= lo -> lo + W <= SPF -> 8384 <= W -> W mod 32 = 0 -> SPF <= 2^47 -> SPF mod 32 = 0 ->
    stk psegsAUS m lo SPF -> mem_inv psegsAUS m -> shbase_ok psegsAUS m -> uar_on psegsAUS m ->
    rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    SPF <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    stk_shz0 psegsAUS m SPF W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 3 ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    0 <= k < 2^64 -> ~ (1 <= k <= 6) ->
    evtF psegsAUS RNG (ser_bad_postA L RNG st LB lo SPF W m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRG fc)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_SER) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP32 ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK KR KN.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.

    apply ser_evtF_join.
    eapply ser_entryA with (lo := lo) (W := W); try eassumption.
    intros m1 F3 jr j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
           MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UGOT1 SZ1 F0 F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FRA.
    cbv beta.
    assert (FAB : F3 + 512 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK. lia. }
    assert (F3I : AddrAUS.img_hi <= F3) by lia.
    assert (RF3 : rng RNG F3 512).
    { destruct RFK as (RF1 & _ & _). eapply ExecF.rng_sub; [exact RF1| lia| lia]. }
    assert (RS3 : rng RNG (shadow_of F3) 64).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RF2.
      eapply ExecF.rng_sub; [exact RF2| |]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RFM : rng RNG (SPF - 160) 160) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).

    apply ser_evtF_join.
    eapply ser_setupA; try eassumption; try lia.
    intros m2 jr' a1 a2 a3 a4 s7 MU2 WM2 MI2 HDR2 SHC2 FRA2 S7E.
    cbv beta.
    rewrite unsigned_lit in S7E by lia.

    zstep. brF_t_by Br ltac:(rewrite ?S7E in Br; rewrite ?unsigned_lit in Br by lia; clear - Br KR KN; Z.div_mod_to_equations; lia).

    zstep. zstep.

    assert (HA2 : AHEAPa L RNG st
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) m2).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m2 _ HA1 MU2 WM2 _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 3)) with 512. lia.
      - right. right. right. right. exists 3, F3, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 3)) with 512. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }

    pose proof (FFLAG _ _ _ _ _ 3 F3 _ HA2 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in FLC.

    pose proof (vnv_cells_mid m2 F3 [] _ _ HDR2) as HDRc. cbn [cells_size Z.of_nat] in HDRc. rewrite Z.add_0_r in HDRc.
    pose proof (vnv_cells_mid m2 F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAUS.a_dsl_serialize_3); C8 (Z_to_bv 64 A_DSL_SER);
                                     CB 480 jk] _ [] HDR2) as TLc.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in TLc. change (Z.of_nat 504) with 504 in TLc.
    assert (SVc : rw_cells psegsAUS m2 (SPF + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)).
    { change (rw_cells psegsAUS m2 (SPF + -160) ([C8 (Z_to_bv 64 0); CB 40 jr'; C8 (Z_to_bv 64 F3)]
                ++ ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)) in FRA2.
      apply rw_cells_app in FRA2. destruct FRA2 as [_ FRA2]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
      replace (SPF + -104) with (SPF + -160 + 56) by lia. exact FRA2. }
    assert (MAPc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m2 (shadow_of F3) 64).
    { intros x Hx. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA m2 (shadow_of F3)); [exact SHC2| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|].
      unfold ser_shpat. cbn. lia. }

    assert (F3D : forall b, In b LB -> F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F3).
    { intros b INB. clear - HA1 INB.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) <> b)
        by (intro E; apply NIN; rewrite E; exact INB).
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABKu.
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FLBu.

    assert (SFE : 8 * (shadow_of F3 - SHB) = F3).
    { clear - F64 F0. rewrite ShzArithA.shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SHFK : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= shadow_of F3
                   /\ shadow_of F3 + 64 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !ShzArithA.shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    assert (RQ1 : F3 + 512 <= SPF - 160) by (clear - FAB ALO LOA LOW W0; lia).
    assert (RQ2 : shadow_of F3 + 64 <= F3 \/ F3 + 512 <= shadow_of F3) by (clear - SFE ABKu; unfold SHB in *; lia).
    assert (RQ3 : AddrAUS.img_hi <= shadow_of F3) by (clear - SFE ABKu F3I; unfold SHB in *; lia).
    assert (RQ4 : shadow_of F3 + 64 <= SPF - 160) by (clear - SFE ABKu FAB ALO AHI LOA LOW W0; unfold SHB in *; lia).
    assert (RQ5 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu; lia).
    assert (RQ6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= SPF - 160)
      by (clear - FLA ALO LOA LOW W0; lia).
    assert (RQ7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= F3
                 \/ F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLR1 FLR2; lia).
    assert (RQ8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= shadow_of F3
                 \/ shadow_of F3 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3)
      by (clear - FLBu SFE ABKu; unfold SHB in *; lia).

    eapply (ser_relA _ RNG L st LB m2 SPF F3 (Z_to_bv 64 1102416563) (Z_to_bv 8 1)
              x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); try eassumption.
    intros m3 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU3 GR3 MI3 HA3.
    assert (WM1 : wmono psegsAUS m m1) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR1).
    assert (WM3 : wmono psegsAUS m2 m3) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR3).
    assert (MU23 : munch ([(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)]
                          ++ [(F3, F3 + 8); (shadow_of F3, shadow_of F3 + 64);
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3,
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1)]) m1 m3).
    { eapply vnv_munch_trans; [exact MU2| exact MU3|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    unfold ser_bad_postA.
    exists t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, m3.
    split; [reflexivity|].
    split.
    { eapply vnv_munch_trans; [exact MU1| exact MU23|]. intros x Hx. split; [exact Hx|].
      unfold vnv_entW in Hx. cbn [app outside] in Hx |- *.
      clear - Hx SHFK FIN1 FIN2 FLR1 FLR2 FLR3 LOW W0. repeat split; try exact I; lia. }
    split.
    { intros x Hx. apply WM3. apply WM2. apply WM1. exact Hx. }
    split; [exact MI3|].
    split.
    { eapply vnv_stk_wmono; [exact ST| | exact LOI].
      intros x Hx. apply WM3. apply WM2. apply WM1. exact Hx. }
    split.
    {
      clear - SZ1 MU23 LOA ALO AHI LOW W0 W32 SPH SP32 ABKu F64 FAB FLBu FLA.
      unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_munch; [exact SZ1| exact MU23|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (HN : Z.of_nat (nshz (SPF - W) W) = W / 8).
      { rewrite ShzArithA.nshz_val by lia. Z.div_mod_to_equations. lia. }
      assert (HI : Z.of_nat i < W / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
      remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
      cbn [app outside]. rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia. }
    split; [exact HA3|].
    intros a Ha KB.
    rewrite (MU23 (Z_to_bv 64 a)); [apply FK1; [exact Ha| exact KB]|].
    rewrite unsigned_lit by lia.
    destruct KB as [(b & INB & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)].
    - pose proof (LK _ INB) as BB. pose proof (F3D _ INB) as BF. pose proof (FLD _ (or_intror INB)) as BL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
      cbn [app outside]. clear - B1 B2 BB BF BL ABKu SFE LOA ALO LOW W0.
      unfold SHB in *. repeat split; try exact I; lia.
    - subst a. pose proof (LK _ INF) as BB. pose proof (F3D _ INF) as BF. pose proof (FLD _ (or_intror INF)) as BL.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB, BF, BL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
      cbn [app outside]. clear - A1 A2 BB BF ABKu FLBu F64 LOA ALO AHI LOW W0.
      rewrite !ShzArithA.shadow_of_div in *. unfold SHB in *. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia.
  Qed.
End SerFrA.
