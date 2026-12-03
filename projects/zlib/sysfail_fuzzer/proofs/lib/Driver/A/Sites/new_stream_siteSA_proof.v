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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require NewStreamSiteA.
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

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

 
 
 
Section NewStreamWSA.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation zpresSA := (A_zsiteSA.zpresSA AI).
  Let client_lo := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.client_lo rc AI.
  Let blk_not_client := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.blk_not_client rc AI.

   
  Definition ns_walk_postSA (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra : word) (L : alayout) (sp vA n : Z) (pay : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell) (v : vmc) (d : DS) (s : PStateA) (LB : list ablock) (lo : Z) (m : mem)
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
             /\ rw_cells psegsAS m' A ([C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n))] ++ pay)
             /\ VAT psegsAS m' vA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
             /\ rng RNG' A (16 + n)
             /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7))
         | (false, d') => 4194304 < mv_live v + (16 + n) /\ d' = d /\ a0 = Z_to_bv 64 0 /\ s' = s
             /\ AHEAPa L RNG' (psa_m s') LB m' /\ VAT psegsAS m' vA v
         end.

   
  Lemma implMDA_post_evtSA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
      (Q Q' : A -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop) ms,
    implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> evtF psegsAS RNG' (Q a s' RNG') ms') ->
    implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.

  

  Lemma ns_zpresSA : forall L RNG st LB (m m1 m2 m3 : mem) sp vA W2,
    AHEAPa L RNG st LB m -> ATOP + 4096 <= sp - 16 -> sp <= 2 ^ 47 ->
    munch [(sp - 16, sp)] m m1 -> wmono psegsAS m m1 ->
    zpresSA LB (sp - 16) vA m1 m2 ->
    munch W2 m2 m3 -> wmono psegsAS m2 m3 ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB sp a -> outside W2 a) ->
    zpresSA LB sp vA m m3.
  Proof.
    intros L RNG st LB m m1 m2 m3 sp vA W2 HA SPL SPH MU1 WM1 ZP MU3 WM3 OUT a Ha HC NV.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (client_lo _ _ _ _ _ _ _ HA HC) as HS.
    assert (HC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 16) a)
      by (destruct HC as [H|H]; [left; lia| right; exact H]).
    destruct (ZP a Ha HC' NV) as [E2 W2'].
    assert (E1 : m1 (wa a) = m (wa a)) by (apply MU1; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]).
    assert (E3 : m3 (wa a) = m2 (wa a)) by (apply MU3; rewrite wa_unsigned by lia; exact (OUT a Ha HC)).
    split; [rewrite E3, E2, E1; reflexivity|].
    intros W0. apply WM3. apply W2'. apply WM1. exact W0.
  Qed.

  Lemma new_stream_specSA : forall (RNG : footprint) (L : alayout) (sp vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> vmc_wf v -> vA mod 8 = 0 -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    AHEAPa L RNG (psa_m s) LB m -> A_zsiteSA.v_in_fakeSA LB vA -> amem_rng vA VSIZE ->
    mem_inv psegsAS m -> stk psegsAS m lo sp -> ATOP + 4096 <= lo ->
    lo <= sp - NewStreamSiteA.NEW_STREAM_STACK_SA -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; A_ZALLOC_RA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> shz0 psegsAS m vA VSIZE ->
    stk_shz0 psegsAS m sp NewStreamSiteA.NEW_STREAM_STACK_SA ->
    rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)] ->
    (exists iv, In iv CI /\ fst iv <= AddrAS.d_fa_ready /\ AddrAS.d_fa_ready + 1 <= snd iv) ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ ns_walk_postSA x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA 112 NewStreamSiteA.ns_streamSA
              v d s LB lo m r s' RNG' ms')
      (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 NewStreamSiteA.A_NEW_STREAM) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FAR ACIF FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FB.
    unfold NewStreamSiteA.NEW_STREAM_STACK_SA, ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in LOS, SZS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
    unfold VSIZE in VFA. unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VR.
     
    assert (SZS1 : shz0 psegsAS m (sp - 16 - (64 + 4096)) (64 + 4096)).
    { unfold stk_shz0 in SZS.
      exact (shz0_sub psegsAS m (sp - (16 + (64 + 4096))) (16 + (64 + 4096)) (sp - 16 - (64 + 4096)) (64 + 4096)
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS). }
    clear SZS.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    apply implMDA_prefix.
    vat_open V.
    unfold NewStreamSiteA.A_NEW_STREAM.
     
    zstep. carve_frame 16%nat ST. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp - 16, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia);
      assert (SZV1 : shz0 psegsAS m1 vA VSIZE)
        by (unfold shz0, u8ro in SZV |- *; eapply bytes_at_munch; [exact SZV| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz, VSIZE in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia);
      assert (SZS2 : stk_shz0 psegsAS m1 (sp + -16) (64 + 4096))
        by (unfold stk_shz0; replace (sp + -16 - (64 + 4096)) with (sp - 16 - (64 + 4096)) by lia;
            unfold shz0, u8ro in SZS1 |- *; eapply bytes_at_munch; [exact SZS1| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
    end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA1 RT) as RT1.
     
    eapply (implMDA_post_evtSA RNG _ s _ _).
    {  
      eapply (A_zsiteSA.dsl_zalloc_specSA AI RESV RNG L (sp + -16) vA 112 lo v d s LB).
      all: first [ assumption | (vat_close; assumption) | exact WF | exact AL | exact LIVE | exact LR | exact HA1 | exact VF
                 | (unfold amem_rng, HIGHMEM_LO, SHB, VSIZE; lia) | exact U2 | exact U1 | exact RV | exact RT1
                 | exact SZV1 | exact SZS2 | exact FIMG | exact FV | exact FVS
                 | (unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK; lia)
                 | (Z.div_mod_to_equations; lia) | lia
                 | (eapply rng_sub; [exact FSTK| lia| lia]) | exact FSTK ]. }
     
    intros r s' RNG' ms' (LE & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2
                    & EMS & MI2 & ST2 & SOE & RT2 & SZV2 & ZP & RR).
    subst ms'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity])
    end.
     
    lazymatch type of ZP with A_zsiteSA.zpresSA _ _ _ _ ?m1 _ =>
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -16) x ->
                 ~ (vA + 176 <= x < vA + 192) ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS m1 m2 x)
        by (intros x Hx HC NV; destruct (ZP x Hx HC NV) as [E W]; apply rd_keep_eq; [exact E| exact W])
    end.
    lazymatch goal with FR : rw_cells psegsAS ?m1 (sp + -16) ?cs |- _ =>
      assert (FR2 : rw_cells psegsAS m2 (sp + -16) cs)
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep psegsAS m1 m2 _ cs FR);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia| lia]);
      clear FR
    end.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    destruct r as [[|] d'].
    -  
      destruct RR as (p & A & EP & EA & BR & LOK2 & HA2 & BLK & VAT2 & RA & RAS).
      subst a0.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & _).
      assert (NEV : HB p A (16 + 112) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake cV) FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + 112) <= vA) by lia.
      assert (A0 : AddrAS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
       
      assert (FAR2 : rw_cells psegsAS m2 AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)]).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep psegsAS _ m2 _ _ FAR).
        intros x Hx. cbn [cells_size csize] in Hx. destruct ACIF as (iv & IN & L1 & L2). apply KP; [lia| | lia].
        right; left. exists iv. split; [exact IN| lia]. }
      clear FAR ACIF.
      clear DJV NEV.
       
      assert (SZQ : u8ro psegsAS m2 (Z.shiftr (A + 16) 3 + SHB) (repeat (Z_to_bv 8 0) 14)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (2 + Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
        replace (8 * (2 + Z.of_nat i) + 8 <=? 16 + 112) with true in E by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr (A + 16) 3 + SHB + Z.of_nat i))
          with (wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + (2 + Z.of_nat i)))
          by (f_equal; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        rewrite E. reflexivity. }
      clear ABS.
      assert (RQ : rng RNG' (A + 16) 112) by (eapply rng_sub; [exact RA| lia| lia]).
      assert (RQS : rng RNG' (Z.shiftr (A + 16) 3 + SHB) 14).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
       
      assert (SQB : 0 <= Z.shiftr (A + 16) 3 + SHB
                    /\ (Z.shiftr (A + 16) 3 + SHB + 14 <= A + 16 \/ A + 16 + 112 <= Z.shiftr (A + 16) 3 + SHB)
                    /\ Z.shiftr (A + 16) 3 + SHB + 14 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsAS m2 A
                           [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 112))]
                           [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]) BLK) as [BH BQ].
      clear BLK. cbn [cells_size csize Nat.add] in BQ.
      replace (A + Z.of_nat 16) with (A + 16) in BQ by lia.
      assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
      pose proof (rw_cells_split_CB psegsAS m2 (A + 16) [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat BQ E112) as BQ5.
      cbn [mk_CB_cells app] in BQ5. clear BQ.
      replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in BQ5 by (vm_compute; reflexivity).
      replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112)))))))
        with (repeat (Z_to_bv 8 0) 24) in BQ5 by (vm_compute; reflexivity).
      set (q := A + 16) in *. assert (QA : q = A + 16) by reflexivity. clearbody q.
      assert (Q8 : q mod 8 = 0) by (rewrite QA; Z.div_mod_to_equations; lia).
      pose proof (munch_refl [(q + 64, q + 88)] m2) as MU2. pose proof (wmono_refl psegsAS m2) as WM2.
      set (SQ := Z.shiftr q 3 + SHB) in *. assert (ESQ : id (SQ = Z.shiftr q 3 + SHB)) by reflexivity. clearbody SQ.
      assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
      hide BV. hide SQB. hide BK.
      vat_open VAT2.
       
      zstep. brF_f K. clear K.
       
      zstep. zstep. zstep. vsh q 64 SQ ESQ. shz_rd SZQ 8. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
      zstep. zstep. vsh q 72 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegsAS mx SQ _ |- _ => shz_rd H 9 end
      end.
      zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
      zstep. zstep. vsh q 80 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegsAS mx SQ _ |- _ => shz_rd H 10 end
      end.
      zstep. zstep. if_false.
      unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : rw_cells psegsAS mx (sp + -16) _ |- _ => rename H into FR3 end;
        lazymatch goal with H : stk psegsAS mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SQB. unhide BK. subst q.
      apply evtF_done. split; [exact LE|].
      unfold ns_walk_postSA. do 16 eexists.
      split; [reflexivity|].
      lazymatch goal with |- mem_inv _ ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + 112) :: LB) mf)
          by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 mf
                        [(A + 16 + 64, A + 16 + 88)] HA2 MU2 WM2 _);
              constructor; [right; left; exists (HB p A (16 + 112)); split; [left; reflexivity| cbn; lia]| constructor])
      end.
      split; [assumption|]. split; [exact ST3|]. split; [exact SOE|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA2 HAf RT2)|].
      split.
      { unfold shz0, u8ro in SZV2 |- *. eapply bytes_at_munch; [exact SZV2| exact MU2|].
        intros i Hi. cbn [outside]. split; [|exact I]. rewrite repeat_length in Hi.
         
        assert (SVR : Z.shiftr vA 3 + SHB + 82 <= A + 16 + 64 \/ A + 16 + 88 <= Z.shiftr vA 3 + SHB)
          by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        assert (NI : (i < 82)%nat)
          by (unfold nshz, VSIZE in Hi; rewrite !Z.shiftr_div_pow2 in Hi by lia; change (2 ^ 3) with 8 in Hi;
              Z.div_mod_to_equations; lia).
        unfold shadow_of. lia. }
      split.
      { eapply (ns_zpresSA L RNG (psa_m s) LB m _ m2 _ sp vA [(A + 16 + 64, A + 16 + 88)] HA); [lia| lia| | | | exact MU2| exact WM2|].
        - exact MU.
        - exact WM.
        - exact ZP.
        - intros a Ha HC. cbn [outside]. split; [|exact I].
          assert (NB : ~ (A + 16 + 64 <= a < A + 16 + 88))
            by (intros HB'; exact (blk_not_client _ _ _ _ _ _ _ _ sp a HA2 ltac:(lia) ltac:(lia) HC)).
          lia. }
      exists p, A. split; [exact EP|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { unfold NewStreamSiteA.ns_streamSA.
        apply (proj2 (Startup_kit.rw_cells_app psegsAS _ A _ _)).
        split; [assumption|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption. }
      split; [vat_close; assumption|].
      split; [exact RA| exact RAS].
    -  
      destruct RR as (LBIG & -> & EA & -> & HA2 & VAT2). subst a0.
      zstep. brF_t K. clear K.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : stk psegsAS mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR2 ST3 sp. zstep. zstep.
      apply evtF_done. split; [exact LE|].
      unfold ns_walk_postSA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI2|]. split; [exact ST3|]. split; [exact SOE|]. split; [exact RT2|].
      split; [exact SZV2|].
      split.
      { eapply (ns_zpresSA L RNG (psa_m s) LB m _ m2 m2 sp vA [] HA); [lia| lia| | | | apply munch_refl| apply wmono_refl|].
        - exact MU.
        - exact WM.
        - exact ZP.
        - intros a _ _. cbn [outside]. exact I. }
      split; [exact LBIG|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HA2| exact VAT2].
  Qed.
End NewStreamWSA.

 
 
 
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

Section NewStreamSiteSAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
   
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

  Lemma NewStreamSiteA_ok : NewStreamSiteA.NewStreamSiteA_stmt RESV librep hp AI.
  Proof.
    unfold NewStreamSiteA.NewStreamSiteA_stmt.
    intros F RNG d s m c LA LBL errv sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK FP MI0 RSV FAR ST LOZ SPS SP16 SZS RAE.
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
     
    assert (VINF : A_zsiteSA.v_in_fakeSA (LBa F LA LBL) (V_A F)).
    { destruct VFK as (cf & INF & VSZ). exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF|]. unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *. lia. }
     
    assert (FARI : exists iv, In iv CI /\ fst iv <= AddrAS.d_fa_ready /\ AddrAS.d_fa_ready + 1 <= snd iv).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). exists iv. split; [exact IN|].
      unfold A_DSLC_LO, A_DSLC_HI in L1, L2. lia. }
    change SIZEOF_z_stream with (Z.to_N 112).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply (new_stream_specSA AI RESV RNG (ac_L F) sp (V_A F) (ac_lo F) c d s (LBa F LA LBL) m FR fc); try eassumption; try lia.
      all: try (unfold V_A, SA_V_OFF in *; lia).
      all: try (unfold SA_V_SIZE, VSIZE in *; assumption).
      all: try (eapply rng_sub; [exact FSTK| lia| lia]).
      all: try (Z.div_mod_to_equations; lia).
      all: try (unfold V_A, SA_V_OFF in *; Z.div_mod_to_equations; lia).
      all: try (unfold NewStreamSiteA.NEW_STREAM_STACK_SA, ZALLOC_STACK_A,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in *; lia). }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    unfold NewStreamSiteA.new_stream_postSA, NewStreamSiteA.zsite_post_cellsSA.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & SOE
                    & RT' & SZV' & ZP & CASE).
    assert (SPL : ac_lo F <= sp)
      by (unfold NewStreamSiteA.NEW_STREAM_STACK_SA, ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK in LOZ; lia).
     
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG' (psa_m s') LB' m' /\ incl (LBa F LA LBL) LB').
    { destruct b.
      - destruct CASE as (p & A & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; right; exact Hx].
      - destruct CASE as (_ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    destruct HPM as (LB' & HP' & INC).
    assert (SPS0 : sp <= ac_sp F) by lia.
    destruct (A_zsiteSA.zkeep_minvSA librep hp AI LR_FRAMEc GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS0 FPLE MI' ST' SOE RT' SZV' ZP HP' INC)
      as (COMMON & VH' & CH' & SCR' & LR').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [reflexivity|]. split; [exact COMMON|]. split; [exact VH'|].
    destruct b.
    -  
      destruct CASE as (p & A & Ed & Ea0 & BR & LOK & HEAP' & BLK & V' & FA & FAS). subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4).
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAS m' A
                      [C8 (wz (mv_arena c)); C8 (wz (16 + 112))] NewStreamSiteA.ns_streamSA)) in BLK.
      destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BA1.
      pose proof (zgrantSA_fields d p (16 + 112)) as (EA & EH & ET & EB & EP & EC & EL).
      exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- ELIVE; exact LOK|].
      split; [exact V'|].
      split; [apply zgrowSA_rel; exact REL|].
      split; [apply zgrowSA_wf; [exact WF| lia| rewrite <- ELIVE; exact LOK]|].
      split.
      { rewrite EA. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
      split; [apply (A_zsiteSA.scratch_okSA_grow m' d); [exact SCR'| exact ET]|].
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
End NewStreamSiteSAProof.
