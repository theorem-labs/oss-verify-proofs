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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA A_serbytesF A_serbytesFW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_serfrSAU.

Lemma shadow_of_rangeSA : forall a', 0 <= a' < 2^47 -> 0 <= shadow_of a' < 2^64.
Proof. intros a' H. rewrite ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. Qed.

Lemma bytes_at_eqSA : forall (m m' : word -> option byte) A bs,
  bytes_at psegsAUS m A bs -> (forall i, (i < length bs)%nat -> m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) ->
  bytes_at psegsAUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite (E i Hi). reflexivity.
Qed.

Lemma ser_cellsF_munchSA : forall (m m' : word -> option byte) (W : list (Z * Z)) S acc tr bz n,
  A_serbytesF.ser_cellsF m S acc tr bz n -> munch W m m' -> (forall x, S <= x < S + 20 -> outside W x) ->
  A_serbytesF.ser_cellsF m' S acc tr bz n.
Proof.
  intros m m' W S acc tr bz n C MU O. unfold A_serbytesF.ser_cellsF in *.
  destruct C as [(C1 & C2)|(j & J1 & J2 & C2)].
  - left. split; [exact C1|]. eapply rw_cells_munch; [exact C2| exact MU|]. intros x Hx. cbn in Hx. apply O. lia.
  - right. exists j. split; [exact J1|]. split; [exact J2|].
    eapply rw_cells_munch; [exact C2| exact MU|]. intros x Hx. cbn in Hx. apply O. lia.
Qed.

Lemma heap_rng_subSA : forall RNG A t P n, 0 <= A -> A mod 16 = 0 -> A <= P -> P + n <= A + t -> 0 < n ->
  ExecF.rng RNG A t -> ExecF.rng RNG (AsanEmbed.shad A) (AsanEmbed.shlen (t + 7)) ->
  ExecF.rng RNG P n /\ ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG A t P n A0 A16 PA PE N0 R1 R2. split.
  - eapply ExecF.rng_sub; [exact R1| lia| lia].
  - rewrite ShzArithA.nshz_val by lia. rewrite ShzArithA.shadow_of_div.
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in R2.
    eapply ExecF.rng_sub; [exact R2| |]; unfold SHB; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8;
      Z.div_mod_to_equations; lia.
Qed.

Lemma setupW_aboveSA : forall {rc : runConstT} L lo SPF F3 x,
  ATOP + 4096 <= lo -> lo + 8384 <= SPF -> SPF <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F3 ->
  F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
  ((SPF <= x < 2^47) \/ (exists a', SPF <= a' < 2^47 /\ x = shadow_of a')) ->
  outside (vnv_entW L lo SPF ++ [(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)]) x.
Proof.
  intros rc L lo SPF F3 x LOA LS SH FK F1 F2 HX. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app outside].
  destruct HX as [HX|(a' & HA & ->)];
    repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Section SerRawA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Definition ser_rawz_postSA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (lo SPF W S tr : Z) (bz : list Z) (n : Z) (m : word -> option byte)
      (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (FRG : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FRG (ret_pc x1) fc None m' (seg_rom psegsAUS)
      /\ munch (vnv_entW L lo SPF ++ [(S, S + 20)]) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
      /\ stk psegsAUS m' lo SPF /\ stk_shz0 psegsAUS m' SPF W
      /\ AHEAPa L RNG st LB m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m'
      /\ A_serbytesF.ser_cellsF m' S [] tr bz n.

  Lemma ser_rawz_rawSA : forall (RNG : footprint) L st LB (m : word -> option byte) (SPF lo W k S P n tr : Z) (bs : list byte)
      (x1 x3 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrAUS.img_hi <= lo -> ATOP + 4096 <= lo -> lo + W <= SPF -> 8384 <= W -> W mod 32 = 0 -> SPF <= 2^47 -> SPF mod 32 = 0 ->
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
    (k = 1 \/ k = 2) ->
    S mod 8 = 0 -> SPF <= S -> S + 20 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    rw_cells psegsAUS m S
      [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 []));
       C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (@nil Z)));
       C4 (Z_to_bv 64 tr)] ->
    bytes_at psegsAUS m (shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    rng RNG (shadow_of S) 3 ->
    Z.of_nat (length bs) = n ->
    bytes_at psegsAUS m P bs ->
    (exists q A t, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A t) LB /\ A <= P /\ P + n <= A + t) ->
    evtF psegsAUS RNG (ser_rawz_postSA L RNG st LB lo SPF W S tr (map bv_unsigned bs) n m
                         x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRG fc)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 k) (Z_to_bv 64 P) (Z_to_bv 64 n) (Z_to_bv 64 S)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_SER) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP32 ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK KR
      S8 SSP STOP SC0 SZS0 RSSH LEN PB HBLK.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA) as (_ & _ & AT47 & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
    assert (S47 : S + 20 <= 2^47) by lia.
    assert (HMS : HIGHMEM_LO <= S) by (unfold HIGHMEM_LO; lia).
    destruct HBLK as (q & A & t & INB & PA & PE).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st LB m q A t HA INB)
      as (BN & (BABK & B0 & BTOP & B16) & BRNG & BRSH & _).
    pose proof BABK as BABKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BABKu.
    assert (RPP : 0 < n -> rng RNG P n /\ rng RNG (shadow_of P) (Z.of_nat (nshz P n))).
    { intros N0. apply (heap_rng_subSA RNG A t P n); [lia| exact B16| exact PA| exact PE| exact N0| exact BRNG| exact BRSH]. }

    apply ser_evtF_join.
    eapply ser_entryA with (lo := lo) (W := W); try eassumption; try lia.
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
    assert (S7V : s7 = Z_to_bv 64 (k - 1)).
    { apply bv_eq. rewrite S7E. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
    subst s7.

    assert (MU12 : munch (vnv_entW L lo SPF ++ [(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)]) m m2).
    { eapply vnv_munch_trans; [exact MU1| exact MU2|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    assert (SC2 : rw_cells psegsAUS m2 S
                    [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 []));
                     C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (@nil Z)));
                     C4 (Z_to_bv 64 tr)]).
    { eapply rw_cells_munch; [exact SC0| exact MU12|]. intros x Hx. cbn in Hx.
      apply (setupW_aboveSA L lo SPF F3 x); [lia| lia| lia| exact FKR| exact FIN1| exact FIN2| left; lia]. }
    assert (SZS2 : bytes_at psegsAUS m2 (shadow_of S) (repeat (Z_to_bv 8 0) 3)).
    { eapply bytes_at_munch; [exact SZS0| exact MU12|]. intros i Hi. rewrite repeat_length in Hi.
      apply (setupW_aboveSA L lo SPF F3 _); [lia| lia| lia| exact FKR| exact FIN1| exact FIN2|].
      right. exists (S + 8 * Z.of_nat i). split; [lia|].
      rewrite !ShzArithA.shadow_of_div. clear - S8. Z.div_mod_to_equations. lia. }

    assert (PB1 : bytes_at psegsAUS m1 P bs).
    { apply (bytes_at_eqSA m m1 P bs PB). intros i Hi. apply FK1; [lia|]. left.
      exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A t).
      split; [exact INB|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia. }
    assert (SFE : 8 * (shadow_of F3 - SHB) = F3).
    { clear - F64 F0. rewrite ShzArithA.shadow_of_div. Z.div_mod_to_equations. lia. }
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABKu.

    assert (F3D : forall b, In b LB -> F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F3).
    { intros b INB'. clear - HA1 INB'.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB')) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) <> b)
        by (intro E; apply NIN; rewrite E; exact INB').
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    pose proof (F3D _ INB) as BF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BF.
    assert (PB2 : bytes_at psegsAUS m2 P bs).
    { eapply bytes_at_munch; [exact PB1| exact MU2|]. intros i Hi. cbn [outside].
      clear - Hi LEN PA PE BABKu BTOP BF SFE ABKu LOA ALO AHI LOW W0.
      unfold SHB in *. repeat split; try exact I; lia. }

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
    assert (SHZ2 : 0 < n -> shz psegsAUS m2 P n).
    { intros N0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st _ m2 q A t HA2 (or_intror INB))
        as (_ & _ & _ & _ & SB & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m2 A t P n SB);
        [lia| lia| Z.div_mod_to_equations; lia| exact PA| exact PE| exact N0]. }
    assert (WM12 : wmono psegsAUS m1 m2) by exact WM2.
    assert (ST2 : stk psegsAUS m2 lo (SPF + -160)) by (eapply vnv_stk_wmono; [exact ST1| exact WM12| exact LOI]).
    assert (SHB2 : shbase_ok psegsAUS m2).
    { pose proof SHB1 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV. split.
      - unfold A_SHGOT. eapply rw_cells_munch; [exact GOT| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
        clear - Hx F3I LOI LOW W0 SFE ABKu. unfold SHB in *. repeat split; try exact I; lia.
      - unfold A_SHVAR. eapply rw_cells_munch; [exact SHV| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
        clear - Hx F3I LOI LOW W0 SFE ABKu. unfold SHB in *. repeat split; try exact I; lia. }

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
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FLBu.
    assert (SHFK : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= shadow_of F3
                   /\ shadow_of F3 + 64 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !ShzArithA.shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    assert (RQ1 : F3 + 512 <= SPF - 160) by (clear - FAB ALO LOA LOW W0; lia).
    assert (RQ2 : shadow_of F3 + 64 <= F3 \/ F3 + 512 <= shadow_of F3) by (clear - SFE ABKu; unfold SHB in *; lia).
    assert (RQ3 : AddrAUS.img_hi <= shadow_of F3) by (clear - SFE ABKu F3I; unfold SHB in *; lia).
    assert (RQ4 : shadow_of F3 + 64 <= SPF - 176) by (clear - SFE ABKu FAB ALO AHI LOA LOW W0; unfold SHB in *; lia).
    assert (RQ5 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu; lia).
    assert (RQ6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= SPF - 176)
      by (clear - FLA ALO LOA LOW W0; lia).
    assert (RQ7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= F3
                 \/ F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLR1 FLR2; lia).
    assert (RQ8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= shadow_of F3
                 \/ shadow_of F3 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3)
      by (clear - FLBu SFE ABKu; unfold SHB in *; lia).

    assert (OC : forall x, x < SPF - 176 -> outside [(S, S + 20); (SPF - 176, SPF + -160)] x)
      by (intros x Hx; cbn [outside]; repeat split; try exact I; lia).

    destruct KR as [-> | ->]; [replace (1 - 1) with 0 by reflexivity | replace (2 - 1) with 1 by reflexivity].
    all: zstep.
    all: brF_f Br.
    all: try clear Br.

    all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.

    all: zstep. all: zstep. all: zstep. all: zstep.
    all: eapply evtF_cut;
      [ eapply (A_serbytesFW.dsl_ser_bytes_specA RNG (SPF + -160) S P n [] tr bs lo m2 FRG fc);
        [ exact S8 | exact HMS | lia | exact SC2
        | change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (@nil Z)) with 0; lia
        | exact SZS2 | exact LEN | exact PB2 | left; lia
        | intros N0; split; [lia|]; split; [lia| exact (SHZ2 N0)]
        | exact MI2 | exact ST2 | lia | lia | left; lia | right; lia | exact SHB2
        | eapply ExecF.rng_sub; [exact RSTK| lia| lia] | exact RIMG
        | eapply ExecF.rng_sub; [exact RSTK| lia| lia] | exact RSSH | exact RPP ]
      | ].
    all: intros ms' POST.
    all: destruct POST as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & -> & MU3 & WM3
                           & MI3 & SC3 & PB3 & ST3 & SHB3 & SZS3 & SHZ3).
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.

    all: zstep. all: zstep.
    all: replace (SPF + -160 - 16) with (SPF - 176) in MU3 by lia.

    all: assert (HA3 : AHEAPa L RNG st
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) m3);
      [ refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m2 m3 _ HA2 MU3 WM3 _);
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range;
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; left; left; split; lia
      | ].

    all: assert (HDRc3 : rw_cells psegsAUS m3 F3 [C8 (Z_to_bv 64 1102416563)]);
      [ eapply rw_cells_munch; [exact HDRc| exact MU3|]; intros x Hx; cbn in Hx; apply OC; lia | ].
    all: assert (TLc3 : rw_cells psegsAUS m3 (F3 + 504)
                          [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3))]);
      [ eapply rw_cells_munch; [exact TLc| exact MU3|]; intros x Hx; cbn in Hx; apply OC; lia | ].
    all: assert (FLC3 : rw_cells psegsAUS m3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) [C1 (Z_to_bv 8 1)]);
      [ eapply rw_cells_munch; [exact FLC| exact MU3|]; intros x Hx; cbn in Hx; apply OC; lia | ].
    all: assert (SVc3 : rw_cells psegsAUS m3 (SPF + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27));
      [ eapply rw_cells_munch; [exact SVc| exact MU3|]; intros x Hx; unfold ser_saves in Hx; cbn in Hx; cbn [outside];
        repeat split; try exact I; lia | ].
    all: assert (SHC3 : rw_cells psegsAUS m3 (shadow_of F3) (ser_shpat ++ repeat (C1 (Z_to_bv 8 0)) 28));
      [ eapply rw_cells_munch; [exact SHC2| exact MU3|]; intros x Hx; unfold ser_shpat in Hx; cbn in Hx; apply OC; lia | ].
    all: assert (MAPc3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m3 (shadow_of F3) 64);
      [ intros x Hx; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA m3 (shadow_of F3));
          [exact SHC3| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|];
        unfold ser_shpat; cbn; lia | ].

    all: eapply ser_relA with (RNG := RNG) (L := L) (st := st) (LB := LB) (m := m3) (SPF := SPF) (F' := F3)
           (hdr := Z_to_bv 64 1102416563) (fv := Z_to_bv 8 1)
           (x1 := x1) (x3 := x3) (x4 := Z_to_bv 64 RATP_A) (x8 := x8) (x9 := x9) (x18 := x18) (x19 := x19) (x20 := x20)
           (x21 := x21) (x22 := x22) (x23 := x23) (x24 := x24) (x25 := x25) (x26 := x26) (x27 := x27);
      try eassumption; try lia.
    all: intros m4 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU4 GR4 MI4 HA4.
    all: assert (WM1 : wmono psegsAUS m m1) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR1).
    all: assert (WM4 : wmono psegsAUS m3 m4) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR4).
    all: assert (MU23 : munch ([(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)]
                               ++ [(S, S + 20); (SPF - 176, SPF + -160)]) m1 m3);
      [ eapply vnv_munch_trans; [exact MU2| exact MU3|]; intros x Hx; exact (vnv_outside_app _ _ _ Hx) | ].
    all: assert (MU234 : munch (([(SPF + -160, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 36)]
                                 ++ [(S, S + 20); (SPF - 176, SPF + -160)])
                                ++ [(F3, F3 + 8); (shadow_of F3, shadow_of F3 + 64);
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3,
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1)]) m1 m4);
      [ eapply vnv_munch_trans; [exact MU23| exact MU4|]; intros x Hx; exact (vnv_outside_app _ _ _ Hx) | ].
    all: unfold ser_rawz_postSA.
    all: exists t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, m4.
    all: split; [reflexivity|].
    all: split;
      [ eapply vnv_munch_trans; [exact MU1| exact MU234|]; intros x Hx; destruct (vnv_outside_app _ _ _ Hx) as [Hx1 Hx2];
        split; [exact Hx1|]; unfold vnv_entW in Hx1; cbn [app outside] in Hx1, Hx2 |- *;
        clear - Hx1 Hx2 SHFK FIN1 FIN2 FLR1 FLR2 FLR3 LOW W0; repeat split; try exact I; lia
      | ].
    all: split; [intros x Hx; apply WM4; apply WM3; apply WM2; apply WM1; exact Hx|].
    all: split; [exact MI4|].
    all: split; [eapply vnv_stk_wmono; [exact ST| | exact LOI]; intros x Hx; apply WM4; apply WM3; apply WM2; apply WM1; exact Hx|].
    all: split.
    1, 3: (clear - SZ1 MU234 LOA ALO AHI LOW W0 W32 SPH SP32 ABKu F64 FAB FLBu FLA SSP;
           unfold stk_shz0, shz0, u8ro in *; eapply bytes_at_munch; [exact SZ1| exact MU234|];
           intros i Hi; rewrite repeat_length in Hi;
           assert (HN : Z.of_nat (nshz (SPF - W) W) = W / 8) by (rewrite ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia);
           assert (HI : Z.of_nat i < W / 8) by lia; pose proof (Nat2Z.is_nonneg i) as HI0; clear Hi HN;
           remember (Z.of_nat i) as zi eqn:EZI; clear EZI i;
           cbn [app outside]; rewrite !ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations;
           repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end;
           repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end;
           repeat split; try exact I; lia).
    all: split; [exact HA4|].
    all: split.
    1, 3: (intros a Ha KB;
           rewrite (MU234 (Z_to_bv 64 a)); [apply FK1; [exact Ha| exact KB]|];
           rewrite unsigned_lit by lia;
           destruct KB as [(b & INB' & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)];
           [ pose proof (LK _ INB') as BB; pose proof (F3D _ INB') as BF'; pose proof (FLD _ (or_intror INB')) as BL;
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB;
             cbn [app outside]; clear - B1 B2 BB BF' BL ABKu SFE LOA ALO LOW W0 SSP;
             unfold SHB in *; repeat split; try exact I; lia
           | subst a; pose proof (LK _ INF) as BB; pose proof (F3D _ INF) as BF'; pose proof (FLD _ (or_intror INF)) as BL;
             cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB, BF', BL;
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB;
             cbn [app outside]; clear - A1 A2 BB BF' ABKu FLBu F64 LOA ALO AHI LOW W0 SSP;
             rewrite !ShzArithA.shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations;
             repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end;
             repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end;
             repeat split; try exact I; lia ]).
    all: eapply ser_cellsF_munchSA; [exact SC3| exact MU4|].
    all: intros x Hx; cbn [outside]; clear - Hx SSP RQ4 RQ6 FAB LOA LOW W0; repeat split; try exact I; lia.
  Qed.
End SerRawA.
