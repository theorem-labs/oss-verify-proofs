(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.




From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_zallocA A_zsiteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zsiteSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).

 
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section NewStreamWA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

   
  Lemma implMDA_post_evtNS : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA A) s
      (Q Q' : A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG' (Q a s' RNG') ms') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.

  

  Lemma ns_zpres : forall L RNG st LB (m m1 m2 m3 : mem) sp vA W2,
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= sp - 16 -> sp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 16, sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI LB (sp - 16) vA m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m2 m3 ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB sp a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W2 a) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI LB sp vA m m3.
  Proof.
    intros L RNG st LB m m1 m2 m3 sp vA W2 HA SPL SPH MU1 WM1 ZP MU3 WM3 OUT a Ha HC NV.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (client_lo AI _ _ _ _ _ _ _ HA HC) as HS.
    assert (HC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 16) a)
      by (destruct HC as [H|H]; [left; lia| right; exact H]).
    destruct (ZP a Ha HC' NV) as [E2 W2'].
    assert (E1 : m1 (wa a) = m (wa a)) by (apply MU1; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]).
    assert (E3 : m3 (wa a) = m2 (wa a)) by (apply MU3; rewrite wa_unsigned by lia; exact (OUT a Ha HC)).
    split; [rewrite E3, E2, E1; reflexivity|].
    intros W0. apply WM3. apply W2'. apply WM1. exact W0.
  Qed.

  Lemma new_stream_specA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (L : alayout) (sp vA lo : Z) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v -> vA mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_live v = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live d -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_live v <= 4194304 ->
    AHEAPa L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m s) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.v_in_fake LB vA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo ->
    lo <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.A_ZALLOC_RA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)] ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready + 1 <= snd iv) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.new_stream_postA AI
              x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA v d s LB lo m r s' RNG' ms')
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.A_NEW_STREAMF) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FAR ACIF FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A, ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOS, SZS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
    unfold VSIZE in VFA. unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VR.
     
    assert (SZS1 : shz0 psegsAUS m (sp - 16 - (64 + 4096)) (64 + 4096)).
    { unfold stk_shz0 in SZS.
      exact (shz0_sub psegsAUS m (sp - (16 + (64 + 4096))) (16 + (64 + 4096)) (sp - 16 - (64 + 4096)) (64 + 4096)
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS). }
    clear SZS.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    apply implMDA_prefix.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.A_NEW_STREAMF.
     
    zstep. carve_frame 16%nat ST. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp - 16, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia);
      assert (SZV1 : shz0 psegsAUS m1 vA VSIZE)
        by (unfold shz0, u8ro in SZV |- *; eapply bytes_at_munch; [exact SZV| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz, VSIZE in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia);
      assert (SZS2 : stk_shz0 psegsAUS m1 (sp + -16) (64 + 4096))
        by (unfold stk_shz0; replace (sp + -16 - (64 + 4096)) with (sp - 16 - (64 + 4096)) by lia;
            unfold shz0, u8ro in SZS1 |- *; eapply bytes_at_munch; [exact SZS1| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
    end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA1 RT) as RT1.
     
    eapply (implMDA_post_evtNS RNG _ s _ _).
    {  
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.dsl_zalloc_specA AI MSETF RESV RNG L (sp + -16) vA 112 lo v d s LB).
      all: first [ assumption | (vat_close; assumption) | exact WF | exact AL | exact LIVE | exact LR | exact HA1 | exact VF
                 | (unfold amem_rng, HIGHMEM_LO, SHB, VSIZE; lia) | exact U2 | exact U1 | exact RV | exact RT1
                 | exact SZV1 | exact SZS2 | exact FIMG | exact FV | exact FVS
                 | (unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK; lia)
                 | (Z.div_mod_to_equations; lia) | lia
                 | (eapply rng_sub; [exact FSTK| lia| lia]) | exact FSTK ]. }
     
    intros r s' RNG' ms' (LE & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2
                    & EMS & MI2 & ST2 & SOE & RT2 & SZV2 & ZP & RR).
    subst ms'.
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity])
    end.
     
    lazymatch type of ZP with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA _ _ _ _ ?m1 _ =>
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -16) x ->
                 ~ (vA + 176 <= x < vA + 192) ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m1 m2 x)
        by (intros x Hx HC NV; destruct (ZP x Hx HC NV) as [E W]; apply rd_keep_eq; [exact E| exact W])
    end.
    lazymatch goal with FR : rw_cells psegsAUS ?m1 (sp + -16) ?cs |- _ =>
      assert (FR2 : rw_cells psegsAUS m2 (sp + -16) cs)
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS m1 m2 _ cs FR);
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
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & _).
      assert (NEV : HB p A (16 + 112) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cV) FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + 112) <= vA) by lia.
      

      assert (A0 : AddrAUS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
       
      assert (FAR2 : rw_cells psegsAUS m2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)]).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS _ m2 _ _ FAR).
        intros x Hx. cbn [cells_size csize] in Hx. destruct ACIF as (iv & IN & L1 & L2). apply KP; [lia| | lia].
        right; left. exists iv. split; [exact IN| lia]. }
      clear FAR ACIF.
      clear DJV NEV.
       
      assert (SZQ : u8ro psegsAUS m2 (Z.shiftr (A + 16) 3 + SHB) (repeat (Z_to_bv 8 0) 14)).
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
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsAUS m2 A
                           [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 112))]
                           [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]) BLK) as [BH BQ].
      clear BLK. cbn [cells_size csize Nat.add] in BQ.
      replace (A + Z.of_nat 16) with (A + 16) in BQ by lia.
      assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
      pose proof (rw_cells_split_CB psegsAUS m2 (A + 16) [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat BQ E112) as BQ5.
      cbn [mk_CB_cells app] in BQ5. clear BQ.
      replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in BQ5 by (vm_compute; reflexivity).
      replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112)))))))
        with (repeat (Z_to_bv 8 0) 24) in BQ5 by (vm_compute; reflexivity).
      set (q := A + 16) in *. assert (QA : q = A + 16) by reflexivity. clearbody q.
      assert (Q8 : q mod 8 = 0) by (rewrite QA; Z.div_mod_to_equations; lia).
      pose proof (munch_refl [(q + 64, q + 88)] m2) as MU2. pose proof (wmono_refl psegsAUS m2) as WM2.
      set (SQ := Z.shiftr q 3 + SHB) in *. assert (ESQ : id (SQ = Z.shiftr q 3 + SHB)) by reflexivity. clearbody SQ.
       
      assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
      hide BV. hide SQB. hide BK.
      vat_open VAT2.
       
      zstep. brF_f K. clear K.
       
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 q) by lia. brF_f K. clear K.
       
      zstep. zstep. zstep. vsh q 64 SQ ESQ. shz_rd SZQ 8. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
       
      zstep. zstep. vsh q 72 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegsAUS mx SQ _ |- _ => shz_rd H 9 end
      end.
      zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
      zstep. zstep. vsh q 80 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegsAUS mx SQ _ |- _ => shz_rd H 10 end
      end.
      zstep. zstep. if_false.
      unhide BV. unhide SQB. zstep. hide BV. hide SQB.
       
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : rw_cells psegsAUS mx (sp + -16) _ |- _ => rename H into FR3 end;
        lazymatch goal with H : stk psegsAUS mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SQB. unhide BK. subst q.
      apply evtF_done. split; [exact LE|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.new_stream_postA. do 16 eexists.
      split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv _ ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + 112) :: LB) mf)
          by (refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 mf
                        [(A + 16 + 64, A + 16 + 88)] HA2 MU2 WM2 _);
              constructor; [right; left; exists (HB p A (16 + 112)); split; [left; reflexivity| cbn; lia]| constructor])
      end.
      split; [assumption|]. split; [exact ST3|]. split; [exact SOE|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA2 HAf RT2)|].
      split.
      { unfold shz0, u8ro in SZV2 |- *. eapply bytes_at_munch; [exact SZV2| exact MU2|].
        intros i Hi. cbn [outside]. split; [|exact I]. rewrite repeat_length in Hi.
         
        assert (SVR : 0x7fff8000 <= Z.shiftr vA 3 + SHB /\ Z.shiftr vA 3 + SHB + 82 <= 0x10007fff8000)
          by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        assert (NI : (i < 82)%nat)
          by (unfold nshz, VSIZE in Hi; rewrite !Z.shiftr_div_pow2 in Hi by lia; change (2 ^ 3) with 8 in Hi;
              Z.div_mod_to_equations; lia).
        unfold shadow_of. lia. }
      split.
      { eapply (ns_zpres L RNG (psa_m s) LB m _ m2 _ sp vA [(A + 16 + 64, A + 16 + 88)] HA); [lia| lia| | | | exact MU2| exact WM2|].
        - exact MU.
        - exact WM.
        - exact ZP.
        - intros a Ha HC. cbn [outside]. split; [|exact I].
          assert (NB : ~ (A + 16 + 64 <= a < A + 16 + 88))
            by (intros HB'; exact (blk_not_client AI _ _ _ _ _ _ _ _ sp a HA2 ltac:(lia) ltac:(lia) HC)).
          lia. }
      exists p, A. split; [exact EP|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK2|]. split; [exact HAf|].
      split.
      { apply (proj2 (Startup_kit.rw_cells_app psegsAUS _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 112))]
                        [CB 64 (repeat (Z_to_bv 8 0) 64);
                         C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook);
                         C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook);
                         C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)])).
        split; [assumption|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption. }
      split; [vat_close; assumption|].
      split; [exact RA| exact RAS].
    -  
      destruct RR as (LBIG & -> & EA & -> & HA2 & VAT2). subst a0.
      zstep. brF_t K. clear K.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : stk psegsAUS mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR2 ST3 sp. zstep. zstep.
      apply evtF_done. split; [exact LE|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.new_stream_postA. do 16 eexists.
      split; [reflexivity|]. split; [exact MI2|]. split; [exact ST3|]. split; [exact SOE|]. split; [exact RT2|].
      split; [exact SZV2|].
      split.
      { eapply (ns_zpres L RNG (psa_m s) LB m _ m2 m2 sp vA [] HA); [lia| lia| | | | apply munch_refl| apply wmono_refl|].
        - exact MU.
        - exact WM.
        - exact ZP.
        - intros a _ _. cbn [outside]. exact I. }
      split; [exact LBIG|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HA2| exact VAT2].
  Qed.
End NewStreamWA.
