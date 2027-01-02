(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
 
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA RtCellsHeapA Callee6a CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_zallocA ZGrantKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n).
Local Notation FKB c A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) A n).

Local Ltac liab := first [ lia | (idtac "LIAB"; unfold id in *; lia) ].

Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in HH;
  unfold shadow_of, nshz, SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; liab.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section ZallocSA.
   
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

   
  Let MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.asan_memset_run6aF :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok.
  Variable RESV : list (Z * Z).

  Definition v_in_fakeSA (LB : list ablock) (vA : Z) : Prop :=
    exists c FA fn, In (FKB c FA fn) LB /\ FA <= vA /\ vA + VSIZE <= FA + fn.

  Definition zpresSA (LB : list ablock) (sp vA : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
      ~ (vA + 176 <= a < vA + 192) ->
      m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None).

  Definition dsl_zalloc_postSA (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra : word) (L : alayout) (sp vA n : Z) (v : vmc) (d : DS) (s : PStateA) (LB : list ablock) (lo : Z) (m : mem)
      (r : bool * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsAS)
      /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp /\ psa_so s' = psa_so s
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' /\ shz0 psegsAS m' vA VSIZE /\ zpresSA LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantSA d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A (16 + n) /\ mv_live v + (16 + n) <= 4194304
             /\ AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m'
             /\ rw_cells psegsAS m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n));
                                     CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ VAT psegsAS m' vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
             /\ rng RNG' A (16 + n)
             /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7))
         | (false, d') => 4194304 < mv_live v + (16 + n) /\ d' = d /\ a0 = Z_to_bv 64 0 /\ s' = s
             /\ AHEAPa L RNG' (psa_m s') LB m' /\ VAT psegsAS m' vA v
         end.

   
  Let client_lo := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.client_lo rc AI.
  Let blk_not_client := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.blk_not_client rc AI.
  Let win_shad_rng_blk := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.win_shad_rng_blk rc AI.

  Lemma dsl_zalloc_specSA : forall (RNG : footprint) (L : alayout) (sp vA n lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> vA mod 8 = 0 -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n <= 65536 ->
    AHEAPa L RNG (psa_m s) LB m -> v_in_fakeSA LB vA -> amem_rng vA VSIZE ->
    mem_inv psegsAS m -> stk psegsAS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - ZALLOC_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; A_ZALLOC_RA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> shz0 psegsAS m vA VSIZE -> stk_shz0 psegsAS m sp ZALLOC_STACK_A ->

    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ dsl_zalloc_postSA x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA n v d s LB lo m r s' RNG' ms')
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_ZALLOC) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR NR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FB.
    unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK, VSIZE in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FB.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : AddrAS.img_hi + 4096 <= sp - 4160) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.

    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZV0.
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in VR; lia).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVS : Z.shiftr vA 3 + SHB + 81 <= lo).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX Lz) with 65536%N. change (DSL_LIVE_MAX Lz) with 4194304%N.
    change (DSL_ARENA_HDR Lz) with 16%N.
    apply implMDA_getDSA.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    apply implMDA_prefix.
    vat_open V. unfold A_DSL_ZALLOC.

    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    vsh vA 184 SV ESV. shz_rd SZV 23.
    zstep. zstep. if_false.

    zstep. zstep. zstep. zstep. zstep.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp + -64, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia) end.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    -
      assert (LB2 : 4194304 < mv_live v + (16 + n))
        by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia; cbn in LBIG; lia).
      brF_f K. clear K.
      apply evtF_done. cbv beta iota. apply implMDA_retDSA.

      zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
      unfold dsl_zalloc_postSA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG (psa_m s) LB mf)
          by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mf [(sp + -64, sp)] HA MU WM _);
              constructor; [|constructor]; cbn [fst snd]; left; left; lia) end.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|].
      split.
      { intros a Ha HC _. destruct (client_lo _ _ _ _ _ _ _ HA HC) as [HS|HS].
        - split; [apply MU; rewrite wa_unsigned by lia; cbn; split; [lia| exact I]| apply WM].
        - split; [apply MU; rewrite wa_unsigned by lia; cbn; split; [lia| exact I]| apply WM]. }
      split; [exact LB2|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HAf|]. vat_close. exact V.
    -
      assert (LOK2 : mv_live v + (16 + n) <= 4194304)
        by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia; cbn in LOK; lia).
      brF_t K. clear K.

      zstep. zstep. zstep.
      apply evtF_done. cbv beta iota.
      replace (Z.of_N (16 + Z.to_N n)) with (16 + n) by lia.
      clear GOT SHV.

      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        assert (SZW1 : shz0 psegsAS m1 (sp - 4160) 4096)
          by (unfold stk_shz0 in SZS;
              pose proof (shz0_sub psegsAS m (sp - (64 + 4096)) (64 + 4096) (sp - 4160) 4096 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as W0;
              unfold shz0, u8ro in W0 |- *; eapply bytes_at_munch; [exact W0| exact MU|];
              intros i Hi; rewrite repeat_length in Hi; cbn [outside]; split; [|exact I];
              unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
              change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) end.

      lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        eapply (implMDA_liftP_bindSA RNG (amallocD RESV (16 + n)) _ d s
                  (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                     match r with
                     | Some p => psa_so s' = psa_so s
                         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                              (Z_to_bv 64 A_ZALLOC_RA) (Z_to_bv 64 (sp + -64)) x3 (Z_to_bv 64 RATP_A)
                              (Z_to_bv 64 (vA + 184)) (Z_to_bv 64 (n + 16)) x18 (Z_to_bv 64 vA) (Z_to_bv 64 (SV + 23))
                              (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 F fc (psa_m s) LB (16 + n) lo m1 (psa_m s', Some p) RNG' ms'
                     | None => False
                     end)) end.
      { apply implMDA_amalloc.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_malloc AI L RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB (16 + n) lo [] RESV);
            rewrite ?unsigned_lit by (unfold A_ZALLOC_RA; lia);
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX, A_ZALLOC_RA,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
          all: first [ exact HA1 | exact MI | exact ST | exact RV | reflexivity | (f_equal; lia)
                     | (apply aunw_low; rewrite ?unsigned_lit by lia; [lia| lia| exact U2| exact U1| exact FSTK])
                     | (eapply rng_sub; [exact FSTK| lia| lia])
                     | (Z.div_mod_to_equations; lia) | lia ].
        - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }

      intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
      destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                       & EMS & MI2 & ST2 & HPR & RR).
      subst ms'. cbn [snd] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
      cbv beta iota. apply implMDA_modify_retSA.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs) with (seg_rom psegsAS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in MI2, ST2, BLK.
      replace (ret_pc (Z_to_bv 64 A_ZALLOC_RA)) with (Z_to_bv 64 A_ZALLOC_RA)
        by (symmetry; apply ret_pc_even; [unfold A_ZALLOC_RA; lia| reflexivity]).
      unfold A_ZALLOC_RA.
      rewrite unsigned_lit in HPR, ST2 by lia.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in WRB, WRW.
      assert (NEV : HB p A (16 + n) <> FKB cV FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + n) <= vA) by lia.
      unfold amem_rng, HIGHMEM_LO, SHB in VR.

      assert (A0 : AddrAS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
      clear DJV. hide BK. hide SVV.

      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) x ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m0 m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E W]; apply rd_keep_eq; [exact E| exact W]).
      assert (V0 : VAT psegsAS m0 vA v) by (vat_close; exact V). clear V.
      assert (V2 : VAT psegsAS m2 vA v).
      { unfold VAT in V0 |- *. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep psegsAS m0 m2 vA _ V0).
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. apply KP; [lia|].
        right; right; left. exists (FKB cV FA fn). split; [exact INV| cbn; lia]. }
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FR2 : rw_cells psegsAS m2 (sp + -64) cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep psegsAS m0 m2 _ cs FR);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia]) end.
      clear FR.
      assert (SZV2 : u8ro psegsAS m2 SV (repeat (Z_to_bv 8 0) 81)).
      { unfold u8ro in SZV |- *. apply (bytes_at_keep m0 m2 SV _ SZV). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (SV + Z.of_nat i) ltac:(lia) _)).
        right; right; right. exists (8 * (SV + Z.of_nat i - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.shad_unshad].
        right; right. exists cV, FA, fn. split; [exact INV|].
        unfold id in ESV. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. rewrite ESV. unfold SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      clear SZV.
      assert (SZW2 : u8ro psegsAS m2 (shadow_of (sp - 4160)) (repeat (Z_to_bv 8 0) (nshz (sp - 4160) 4096))).
      { unfold shz0, u8ro in SZW1 |- *. apply (bytes_at_keep m0 m2 _ _ SZW1). intros i Hi. rewrite repeat_length in Hi.
        refine (proj1 (KP (shadow_of (sp - 4160) + Z.of_nat i) _ _)).
        - first [ (clear - Hi SPR SPI; unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
                   change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                | (idtac "SLOW SZW2a"; unfold shadow_of, SHB, nshz in *; rewrite !Z.shiftr_div_pow2 in * by lia;
                   change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ].
        - right; right; right. exists (8 * (shadow_of (sp - 4160) + Z.of_nat i - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.shad_unshad].
          left.
          first [ (clear - Hi SPR SPI LOS LOA LO0 STOP TOP47 ALO AHI;
                   unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *;
                   rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                | (idtac "SLOW SZW2b"; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *;
                   rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]. }
      clear SZW1 KP V0 HA1.

      zstep. brF_f K. clear K. zstep. zstep. zstep. zstep.

      pose proof (cells_mapped m2 A _ BLK ltac:(lia)) as MAPA.
      cbn [cells_size csize] in MAPA. rewrite Nat.add_0_r, Z2Nat.id in MAPA by lia.
      assert (A8 : A mod 8 = 0) by (Z.div_mod_to_equations; lia). clear BM16.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShzHeapA.shz_of_ablock_any psegsAS m2 A (16 + n) A (16 + n) ABS
                    ltac:(lia) ltac:(lia) A8 ltac:(lia) ltac:(lia) ltac:(lia)) as SHZA.
      assert (AWIN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m2 A (16 + n)).
      { unhide BK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
        split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
        replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
          by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
        replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
        unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      clear RL0 RH0 RLA RHA RRW WRW.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT) as RT2.
      assert (SZW2' : stk_shz0 psegsAS m2 (sp + -64) 4096)
        by (unfold stk_shz0, shz0; replace (sp + -64 - 4096) with (sp - 4160) by lia; exact SZW2).
      pose proof (stk_mapped m2 lo (sp + -64) (sp + -64 - 4096) 4096 ST2 ltac:(lia) ltac:(lia) ltac:(lia)) as MAPS.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FV) as FV2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FVS) as FVS2.
      assert (RSW : rng RNG' (sp + -64 - 4096) 4096) by (eapply rng_sub; [exact FSTK2| lia| lia]).
      pose proof (win_shad_rng_blk _ _ _ _ _ p A (16 + n) A (16 + n) HA2 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)) as WSR.
      eapply evtF_cut.
      { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 A 0 (16 + n));
          rewrite ?unsigned_lit by lia;
          change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
        all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                   | (unfold HIGHMEM_LO; lia) | lia ]. }
      intros ms' POST.
      destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR & MI3).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs) with (seg_rom psegsAS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in SZ3, MI3.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite unsigned_lit in AG, SZ3 by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in AG, SZ3.
      unfold stk_shz0, shz0 in SZ3. replace (sp + -64 - 4096) with (sp - 4160) in SZ3 by lia.

      assert (V3 : VAT psegsAS m3 vA v).
      { unfold VAT in V2 |- *. eapply rw_cells_agree; [exact V2| exact AG|].
        intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx. notin_fr. }
      lazymatch type of FR2 with rw_cells _ _ _ ?cs =>
        assert (FR3 : rw_cells psegsAS m3 (sp + -64) cs)
          by (hide BV; hide VR; eapply rw_cells_agree; [exact FR2| exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx;
              notin_fr) end.
      assert (SVB : SV + 81 <= A \/ A + (16 + n) <= SV).
      { unhide BK. unfold id in ESV. rewrite ESV. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SVSS : SV + 81 <= (sp - 4160) / 2 ^ 3 + 2147450880).
      { unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SZV3 : u8ro psegsAS m3 SV (repeat (Z_to_bv 8 0) 81)).
      { hide BV; hide VR. unfold u8ro in SZV2 |- *. eapply bytes_at_agree; [exact SZV2| exact AG|]. intros i Hi.
        rewrite repeat_length in Hi. notin_fr. }
      clear SVSS. hide SVB.
      assert (SAZ2 : u8ro psegsAS m2 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
        replace (8 * Z.of_nat i + 8 <=? 16 + n) with true in E by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr A 3 + SHB + Z.of_nat i)) with (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + Z.of_nat i))
          by (f_equal; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
        rewrite E. reflexivity. }
      assert (SAZ3 : u8ro psegsAS m3 (Z.shiftr A 3 + SHB) (repeat (Z_to_bv 8 0) 2)).
      { unhide BK. hide BV; hide VR. unfold u8ro in SAZ2 |- *. eapply bytes_at_agree; [exact SAZ2| exact AG|]. intros i Hi.
        rewrite repeat_length in Hi. notin_fr. }
      assert (ST3 : stk psegsAS m3 lo (sp + -64)).
      { destruct ST2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
        destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
        assert (NN : m3 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
        split.
        - unfold wview. destruct (m3 (wa a)) eqn:E; [discriminate| contradiction].
        - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
          destruct (m3 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
      pose proof (wr_at_transport psegsAS m2 m3 A (16 + n) WRB (wmono_grow psegsAS m2 m3 GR)) as WRB3.
      pose proof (filled_cells m3 A (16 + n) FL WRB3 ltac:(lia) ltac:(lia) ltac:(lia)) as FLC.
      destruct (zero_block_splitA m3 A n ltac:(lia) FLC) as [BH BP].
      clear V2 FR2 SZV2 SAZ2 ST2 MAPA SHZA AWIN SZW2' MAPS RSW WSR WRB WRB3 FLC FL BLK RT2 MI2 FIMG2.
      pose proof (munch_refl [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] m3) as MU2.
      pose proof (wmono_refl psegsAS m3) as WM2.

      assert (SAB : Z.shiftr A 3 + SHB + 2 <= A \/ A + (16 + n) <= Z.shiftr A 3 + SHB).
      { unhide BK. hide BV; hide VR. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      hide SAB.
      assert (SAV : Z.shiftr A 3 + SHB + 2 <= vA \/ vA + 648 <= Z.shiftr A 3 + SHB).
      { unhide BK. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. liab. }
      hide SAV.
      assert (SAS : Z.shiftr A 3 + SHB + 2 <= SV \/ SV + 81 <= Z.shiftr A 3 + SHB).
      { unhide BK. unfold id in ESV. rewrite ESV. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      hide SAS.
      assert (SAL : 0 <= Z.shiftr A 3 + SHB /\ Z.shiftr A 3 + SHB + 2 <= lo).
      { unhide BK. hide BV; hide VR. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. liab. }
      assert (RSA : rng RNG' (Z.shiftr A 3 + SHB) 2).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
      set (SA := Z.shiftr A 3 + SHB) in *. assert (ESA : id (SA = Z.shiftr A 3 + SHB)) by reflexivity. clearbody SA.

      lazymatch type of SZ3 with ?T => change (id T) in SZ3 end.
      lazymatch type of SZW2 with ?T => change (id T) in SZW2 end.
      clear VR BK SAS SAV.
      hide BV. hide SVB. hide SAB. hide SVV.
      vat_open V3.

      (zstep; zstep; zstep; vsh vA 176 SV ESV; shz_rd SZV3 22;
      zstep; zstep; if_false).

      (zstep; zstep; replace (Z.shiftr A 3 + SHB) with SA by (unfold id in ESA; rewrite ESA; reflexivity);
      shz_rd SAZ3 0; fix0; zstep; zstep; if_false).

      (zstep; zstep; unhide BV; unhide SVB; unhide SAB; zstep; hide BV; hide SVB).

      (zstep; zstep; shr3_lit A 8; replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (unfold id in ESA; rewrite ESA; ring);
      shz_rd SAZ3 1; zstep; zstep; if_false).
      clear SAZ3 SAB.

      (unhide BV; unhide SVB; zstep; hide SVB; unhide SVV; zstep; hide BV; hide SVV).

      (shz_rd SZV3 23; zstep; zstep; if_false).

      (zstep; zstep; unhide BV; unhide SVV; zstep; hide BV; hide SVV; zstep).

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SVB. unhide SVV. unfold id in SZ3, SZW2.

      apply evtF_done. split; [exact LE|]. unfold dsl_zalloc_postSA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI3|]. split; [exact ST3|]. split; [exact SOE|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA ?mf /\ _ =>
        assert (HA3 : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) m3);
        [ refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 m3
                    (fr_ivs ((A, 16 + n) :: stk_out (sp + -64) 4096)) HA2 (agree_out_munch _ _ _ AG) (wmono_grow psegsAS _ _ GR) _);
          cbn [fr_ivs stk_out fst snd];
          constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|];
          constructor; [left; left; cbn [fst snd]; lia|];
          constructor; [|constructor];
          right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
          rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
        | assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + n) :: LB) mf)
            by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m3 mf
                          [(A, A + 16); (vA + 176, vA + 192); (sp + -64, sp)] HA3 MU2 WM2 _);
                constructor; [right; left; exists (HB p A (16 + n)); split; [left; reflexivity| cbn; lia]|];
                constructor; [left; right; right; exists cV, FA, fn; split; [right; exact INV| cbn [fst snd]; lia]|];
                constructor; [left; left; cbn [fst snd]; lia| constructor]) ] end.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAf RT)|].
      split; [unfold shz0, VSIZE; rewrite N81; unfold shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV3|].
      split.
      {
        intros a Ha HC NV.
        pose proof (client_lo _ _ _ _ _ _ _ HA HC) as HS.
        assert (HC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -64) a)
          by (destruct HC as [H|H]; [left; lia| right; exact H]).
        destruct (HPR a Ha HC') as [E2 W2].
        assert (NB : ~ (A <= a < A + (16 + n)))
          by (intros HB'; exact (blk_not_client _ _ _ _ _ _ _ _ sp a HA2 HB' ltac:(lia) HC)).
        assert (E01 : m0 (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]).
        assert (E23 : m3 (wa a) = m2 (wa a)).
        { destruct (Z_lt_le_dec a (shadow_of (sp - 4160))) as [L1|L1];
            [| destruct (Z_lt_le_dec a (shadow_of (sp - 4160) + Z.of_nat (nshz (sp - 4160) 4096))) as [L2|L2]].
          - apply AG. rewrite wa_unsigned by lia. cbn [stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia. intros [HH|[HH|[HH|[]]]]; lia.
          - eapply zero_window_eq; [exact SZW2| exact SZ3| lia| | lia].
            unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          - apply AG. rewrite wa_unsigned by lia. cbn [stk_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
            replace (sp + -64 - 4096) with (sp - 4160) by lia. intros [HH|[HH|[HH|[]]]]; lia. }
        lazymatch goal with M : munch _ m3 ?mf |- ?mf' (wa a) = m (wa a) /\ _ =>
          assert (E3f : mf (wa a) = m3 (wa a))
            by (apply M; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia) end.
        split; [rewrite E3f, E23, E2, E01; reflexivity|].
        intros W0. apply WM2. apply (wmono_grow psegsAS _ _ GR). apply W2. apply WM. exact W0. }
      exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))]
                        [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
        split; [replace (16 + n) with (n + 16) by lia; exact BH|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
      split; [vat_close; replace (mv_live v + (16 + n)) with (mv_live v + (n + 16)) by lia; exact V3|].
      split; [exact RA| exact RAS].
  Qed.
End ZallocSA.

 
 
 
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmKeepKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadLemA RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSAx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section ZsiteSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
   
  Let MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.asan_memset_run6aF :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok.
  

  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
   
  Hypothesis GS_ACI : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
   
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
   
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
   
   
  

  Definition zsite_commonSA (F : actxA) (s s' : PStateA) (d : DS) (LA LBL : list ablk3) (sp : Z) (m m' : mem)
      (errv : word) : Prop :=
    mem_inv psegsAS m' /\ stk psegsAS m' (ac_lo F) (ac_sp F) /\ rw_cells psegsAS m' RERRNO_A [C4 errv]
    /\ rauxv_okA m' (ac_ab F) /\ psa_so s' = psa_so s /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d
    /\ stdout_file m' (psa_so s')
    /\ bytes_at psegsAS m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsAS m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ astdout_ptr_cells m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m'
    /\ stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A /\ stk_shw psegsAS m' (ac_sp F) ARM_STACK_A
    /\ shz0 psegsAS m' (V_A F) SA_V_SIZE /\ glob_shzSA m'
    /\ (forall A0 cs, rw_cells psegsAS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2^47 ->
          rw_cells psegsAS m' A0 cs)
    /\ presFA AI F (winVA F) m m'
    /\ zpresSA AI (LBa F LA LBL) sp (V_A F) m m'.

  Definition zallocSA_site_post (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem)
      (sp n : Z) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegsAS)
      /\ zsite_commonSA F s s' d LA LBL sp m m' errv
       
      /\ vhull_okA RNG' m' (V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegsAS m' (V_A F) c
                          /\ arena_chain psegsAS m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA
                          /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantSA d p (16 + n) /\ a0 = wz (A + 16)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegsAS m' (V_A F) (zgrowSA_c c A (16 + n))
             /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrowSA_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegsAS m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_okA m' d' ((p, A, 16 + n) :: LA)
             /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F ((p, A, 16 + n) :: LA) LBL) m'
             /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegsAS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' A (16 + n)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7))
         end.

   
  Let shadow_pin_hbA := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA rc AI.

   
  Section ZKeepSA.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : PStateA)
              (LA LBL : list ablk3) (sp : Z) (m m' : mem).
    Hypothesis AOK : actx_siteA F.
    Hypothesis LO4 : ATOP + 4096 <= ac_lo F.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SPL : ac_lo F <= sp.
    Hypothesis ZP : zpresSA AI (LBa F LA LBL) sp (V_A F) m m'.

     
    Lemma zV_frameSA : exists cf, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F)
                                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL)
                           /\ ac_fr F <= V_A F /\ V_A F + SA_V_SIZE <= ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf
                           /\ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf <= ATOP.
    Proof.
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF & VSZ) & _).
      assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cf) (ac_fr F)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (_ & _ & BB).
      cbn in BB. exists cf. split; [exact IN|]. unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia.
    Qed.

    Lemma zV_topSA : V_A F + SA_V_SIZE <= ATOP.
    Proof. destruct zV_frameSA as (cf & _ & _ & H1 & H2). lia. Qed.

     
    Lemma zraw_stackSA : forall x, sp <= x < 2^47 ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None).
    Proof.
      intros x Hx. pose proof zV_topSA. pose proof (@ATOP_lo rc). apply ZP; [lia| left; lia|].
      unfold SA_V_SIZE in *. lia.
    Qed.

    Lemma zraw_aciSA : forall iv x, In iv CI -> fst iv <= x < snd iv ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None).
    Proof.
      intros iv x IN Hx. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|]. lia.
    Qed.

    Lemma zvex_blkSA : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      0 <= x < 2^64 /\ ~ (V_A F + 176 <= x < V_A F + 192).
    Proof.
      intros [[p A] k] x Hb Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B0.
      destruct zV_frameSA as (cf & INF & F1 & F2 & F3). pose proof (@ATOP_hi rc).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INF
                    ltac:(discriminate)) as DJ. cbn in DJ.
      unfold V_A, SA_V_OFF, SA_V_SIZE in *. split; lia.
    Qed.

    Lemma zraw_blkSA : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None).
    Proof.
      intros b x Hb Hx. destruct (zvex_blkSA b x Hb Hx) as [Hr NV]. apply ZP; [exact Hr| | exact NV].
      right; right; left. exists (to_ablock b). split; [apply in_or_app; left; apply in_map; exact Hb|].
      destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hx. cbn in Hx |- *. lia.
    Qed.

    Lemma zkeep_ofSA : forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
      ~ (V_A F + 176 <= a < V_A F + 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' a.
    Proof.
      intros a Ha HC NV. destruct (ZP a Ha HC NV) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; assumption.
    Qed.

    Lemma zkeep_stackSA : forall x, sp <= x < 2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x.
    Proof.
      intros x Hx. pose proof zV_topSA. pose proof (@ATOP_lo rc). apply zkeep_ofSA; [lia| left; lia|].
      unfold SA_V_SIZE in *. lia.
    Qed.

    Lemma zkeep_aciSA : forall iv x, In iv CI -> fst iv <= x < snd iv ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x.
    Proof.
      intros iv x IN Hx. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      apply zkeep_ofSA; [lia| right; left; exists iv; split; [exact IN| lia]|]. lia.
    Qed.

    Lemma zkeep_blkSA : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x.
    Proof.
      intros [[p A] k] x Hb Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B0.
      destruct zV_frameSA as (cf & INF & F1 & F2 & F3).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INF
                    ltac:(discriminate)) as DJ. cbn in DJ.
      apply zkeep_ofSA; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia.
    Qed.

    Lemma zkeep_shSA : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a'
                                \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' (shadow_of a').
    Proof.
      intros a' Ha'. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
      pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [X|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HB0. lia. }
      apply zkeep_ofSA.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [exact Ha'| symmetry; apply shad_shadow_of].
      - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, SA_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    Qed.
  End ZKeepSA.

  

  Lemma librep_keepSA : forall F RNG s LA LBL sp m m' RNG' st' LB' d ps,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    zpresSA AI (LBa F LA LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Proof.
    intros F RNG s LA LBL sp m m' RNG' st' LB' d ps AOK HP SPL ZP HP' INC LR ABO.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    apply (LR_FRAMEc m m' d ps LA LBL LR); [| exact ABO].
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
    intros a Ha HA.
    destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - eapply zraw_blkSA; try eassumption. apply in_or_app; right; apply in_or_app; right; exact Hb.
    - eapply zraw_blkSA; try eassumption. apply in_or_app; right; apply in_or_app; left.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA; exact Hb.
    - pose proof ACI_DSLC as (iv & IN & L & H). eapply zraw_aciSA; try eassumption. lia.
    - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
        - apply in_or_app; right; apply in_or_app; right; exact Hb.
        - apply in_or_app; right; apply in_or_app; left.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.In_lib_arenaA; exact Hb. }
      destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact Hb).
      destruct (shadow_pin_hbA _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' (INC _ IN) Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

   
  Lemma scratch_okSA_grow : forall m (d d' : DS) LA b, scratch_okA m d LA -> d_t d' = d_t d -> scratch_okA m d' (b :: LA).
  Proof.
    intros m d d' LA b (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & REST) ET.
    unfold scratch_okA. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists (b :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity| exact REST].
  Qed.

  #[local] Ltac aci_cells ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    clear - L H Hx;    
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; lia.

  

  Lemma zkeep_minvSA : forall F RNG RNG' (d : DS) s s' m m' c LA LBL errv (sp : Z) LB',
    actx_siteA F -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) sp -> psa_so s' = psa_so s ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' -> shz0 psegsAS m' (V_A F) VSIZE ->
    zpresSA AI (LBa F LA LBL) sp (V_A F) m m' ->
    AHEAPa (ac_L F) RNG' (psa_m s') LB' m' -> incl (LBa F LA LBL) LB' ->
    zsite_commonSA F s s' d LA LBL sp m m' errv /\ vhull_okA RNG' m' (V_A F)
    /\ arena_chain psegsAS m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA /\ librep m' d (pws c) LA LBL.
  Proof.
    intros F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS FPLE MI' ST' SOE RT' SZV' ZP HP' INC.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (VT : V_A F + SA_V_SIZE <= ATOP) by (eapply zV_topSA; eassumption).
    assert (KS : forall x, sp <= x < 2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x)
      by (intros; eapply zkeep_stackSA; eassumption).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x)
      by (intros; eapply zkeep_aciSA; eassumption).
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' x)
      by (intros; eapply zkeep_blkSA; eassumption).
    assert (KH : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a'
                            \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' (shadow_of a'))
      by (intros; eapply zkeep_shSA; eassumption).
     
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A in *; Z.div_mod_to_equations; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. first [lia | Z.div_mod_to_equations; lia | idtac "KWGOAL"; match goal with |- ?G => idtac G end; fail 1]. }
    assert (COMMON : zsite_commonSA F s s' d LA LBL sp m m' errv).
    { unfold zsite_commonSA.
      split; [exact MI'|].
      split.
      { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
        intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
        destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
        split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
      split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cells ACI_ERRNO KI. }
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
          pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia.
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact SOE|].
      split.
      { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| aci_cells ACI_DSLC KI]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| aci_cells ACI_DSLC KI]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| aci_cells ACI_DSLC KI]|].
        exists rest. split; [exact LRr|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A4| aci_cells ACI_DSLC KI]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
        { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
        split; [exact F2|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
        { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
        split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (TB : forall A0 bs, bytes_at psegsAS m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                   A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegsAS m' A0 bs).
      { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact H|].
        intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }
      split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
      split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
      split.
      { destruct SPC as [P1 P2]. split.
        - apply ACI_GOTSTD. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').    
        - apply ACI_STDC. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'). }
      split; [exact RT'|].
      split.
      { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
        rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
      split.
      { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply wr_at_keepA; [exact SW0|]. intros x Hx.
        replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
      split; [unfold SA_V_SIZE; exact SZV'|].
      split.
      { apply (GS_ACI m m' GS). intros a Ha.
        assert (A47 : 0 <= a < 2 ^ 47).
        { destruct Ha as (iv & Hin & Hr).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI. lia. }
        apply ZP.
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        - right; right; right. exists a. split; [right; left; exact Ha| symmetry; apply shad_shadow_of].
        - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, SA_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      split.
      { intros A0 cs RC H1 H2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        intros x Hx. apply KS. lia. }
      split.
      { intros a Ha HC. unfold aclientA in HC.
        destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
        - eapply zraw_stackSA; try eassumption. lia.
        - eapply zraw_blkSA; try eassumption. apply in_or_app; left; exact Hb.
        - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
          intros X. apply NWa. unfold winVA, SA_V_SIZE. lia.
        - destruct Hi as (iv & Hiv & Hr). eapply zraw_aciSA; try eassumption.
        - assert (A47 : 0 <= a' < 2 ^ 47).
          { destruct Ha' as [X|(bq & Hb & Hr)]; [lia|].
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                          (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HB0. lia. }
          assert (RG : 0 <= shadow_of a' < 2 ^ 64)
            by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          assert (NVa : ~ (V_A F + 176 <= shadow_of a' < V_A F + 192)).
          { unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, SA_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
            change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          destruct Ha' as [X|(bq & Hb & Hr)].
          + apply ZP; [exact RG| | exact NVa]. right; right; right. exists a'.
            split; [left; lia| symmetry; apply shad_shadow_of].
          + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
            *  
              destruct (shadow_pin_hbA _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (in_or_app _ _ _ (or_intror Hb)) HP'
                          (INC _ (in_or_app _ _ _ (or_intror Hb))) Hr) as [E W].
              split; [exact E| intros _; exact W].
            * apply ZP; [exact RG| | exact NVa]. right; right; right. exists a'.
              split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
              symmetry; apply shad_shadow_of. }
      exact ZP. }
     
    assert (VH' : vhull_okA RNG' m' (V_A F)).
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact FPLE| exact VHR]].
      destruct VFK as (cf & INF & VSZ).
      assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_1024; unfold SA_V_OFF, SA_V_SIZE in VSZ; lia).
      assert (FR0 : 0 <= ac_fr F).
      { pose proof (FKA _ INF) as FK. clear - FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
        lia. }
      pose proof (vhullA_in_frame1 (ac_fr F) _ FR32 FR0 FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF| lia]. }
    split; [exact COMMON|]. split; [exact VH'|].
     
    split.
    { eapply arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1 & S2 & S3 & S4 & J1 & J2 & J3).
    assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                  In b (ac_lb F ++ LA ++ LBL)).
    { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
    assert (KG : forall A0 cs, rw_cells psegsAS m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                 rw_cells psegsAS m' A0 cs).
    { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN). lia. }
    assert (SG : rw_cells psegsAS m' AddrAS.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegsAS m' AddrAS.d_sc_out [C8 (wz (A2 + 16))]
                 /\ rw_cells psegsAS m' AddrAS.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegsAS m' AddrAS.d_sc_win [C8 (wz (A4 + 16))]).
    { unfold A_DSLC_LO, A_DSLC_HI in KG.
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]| apply KG; [exact S4| cbn; lia| cbn; lia]]. }
     
    assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
    assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
    assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
    assert (SJ : rw_cells psegsAS m' (A1 + 16) [CB 8192 j1] /\ rw_cells psegsAS m' (A2 + 16) [CB 16384 j2]
                 /\ rw_cells psegsAS m' (A3 + 16) [CB 32768 j3]).
    { split; [| split].
      - apply (cb_keepA m m'); [exact J1|]. intros x Hx. rewrite E1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (cb_keepA m m'); [exact J2|]. intros x Hx. rewrite E2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
      - apply (cb_keepA m m'); [exact J3|]. intros x Hx. rewrite E3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    destruct SG as (S1' & S2' & S3' & S4'). destruct SJ as (J1' & J2' & J3').
    assert (ABO : arena_blocks_ofA d LA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_chain_blocks_ofA; exact CH).
    split.
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      repeat (split; [assumption|]). exact J3'. }
    eapply (librep_keepSA F RNG s LA LBL sp m m'); eassumption.
  Qed.

  Lemma zalloc_siteSA : forall F RNG (d : DS) s m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG ->
    MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    stk psegsAS m (ac_lo F) sp -> ac_lo F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A <= sp ->
    sp <= ac_sp F - 32 -> sp mod 16 = 0 ->    
    stk_shz0 psegsAS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A ->
    0 <= n <= 65536 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ zallocSA_site_post F d s c LA LBL m sp n errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1
              r s' RNG' ms')
      (MS (mkR x1 (wz sp) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz n) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.A_DSL_ZALLOC) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AOK FP MI0 RSV ST LOZ SPS SP16 SZS NR.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap b') A0 sz)
                       (LBa F ((b', A0, sz) :: LA') LBL)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadLemA.VAT_lengthsA _ _ _ V) as (SL & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_live _ WF) as RL.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    assert (WFC : vmc_wf c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
     
    assert (VINF : v_in_fakeSA (LBa F LA LBL) (V_A F)).
    { destruct VFK as (cf & INF & VSZ). exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF|]. unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *. lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply (dsl_zalloc_specSA AI RESV RNG (ac_L F) sp (V_A F) n
                (ac_lo F) c d s (LBa F LA LBL) m FR fc); try eassumption; try lia.
      all: try (unfold V_A, SA_V_OFF in *; lia).
      all: try (unfold SA_V_SIZE, VSIZE in *; assumption).
      all: try (eapply rng_sub; [exact FSTK| lia| lia]).
      all: try (Z.div_mod_to_equations; lia).
      all: try (unfold V_A, SA_V_OFF in *; Z.div_mod_to_equations; lia). }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & SOE
                    & RT' & SZV' & ZP & CASE).
    assert (SPL : ac_lo F <= sp)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in LOZ; lia).
     
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG' (psa_m s') LB' m' /\ incl (LBa F LA LBL) LB').
    { destruct b.
      - destruct CASE as (p & A & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; right; exact Hx].
      - destruct CASE as (_ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    destruct HPM as (LB' & HP' & INC).
     
    assert (SPS0 : sp <= ac_sp F) by lia.    
    destruct (zkeep_minvSA F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS0 FPLE MI' ST' SOE RT' SZV' ZP HP' INC)
      as (COMMON & VH' & CH' & SCR' & LR').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [reflexivity|]. split; [exact COMMON|]. split; [exact VH'|].
    destruct b.
    -  
      destruct CASE as (p & A & Ed & Ea0 & BR & LOK & HEAP' & BLK & V' & FA & FAS). subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4).
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m' A
                      [C8 (wz (mv_arena c)); C8 (wz (16 + n))]
                      [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
      destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BA1.
      pose proof (zgrantSA_fields d p (16 + n)) as (EA & EH & ET & EB & EP & EC & EL).
      exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- ELIVE; exact LOK|].
      split; [exact V'|].
      split; [apply zgrowSA_rel; exact REL|].
      split; [apply zgrowSA_wf; [exact WF| lia| rewrite <- ELIVE; exact LOK]|].
      split.
      { rewrite EA. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
      split; [apply (scratch_okSA_grow m' d); [exact SCR'| exact ET]|].
      split.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
      split; [exact LR'|].
      split; [exact BP|]. split; [exact FA| exact FAS].
    -  
      destruct CASE as (WHY & Ed & Ea0 & Es & HEAP' & V'). subst d' s'.
      split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
      split; [exact SCR'|]. split; [exact HEAP'| exact LR'].
  Qed.

End ZsiteSA.
