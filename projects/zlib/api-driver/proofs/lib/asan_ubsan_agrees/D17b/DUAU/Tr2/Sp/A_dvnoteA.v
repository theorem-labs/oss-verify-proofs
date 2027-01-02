(*                        (              ,                    /       ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_dvnoteA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_dvnoteA.v (            unreplayed edition, md5
   7348df87a7d3357be1812a03c1ad0a86) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* NSITEPF hand changes (           's                      rules, run by              as                    ,            
         ): image values by AU name (   ); the 11-15
   dsl_step entry / exit kit names (EntryKitA, ArmFrameA's lb_ablk_LBa / sm_free_LBa, A_armexitA, A_entryA.A_UARGOT) -> their
   one AU home Sp/NoteKitA (A_UARGOT -> D6A/RtCellsA). *)
(* b6 (                ), seat of               the both twin of                    (template md5         ): the template's walks on the both dsl_vnote (       , B l.88076-     : 108 instructions, as on ASan: 102 the same, 6 with another immediate; frame 128 on both:       's                               ). NUMBERS ONLY: the image length         , the image end          =        , the shadow of the image end            *)
(*        (ASan note walks, r0           ): dsl_vnote (       ) on the both image, in the footprint form, on the
   fake-frame path: the same code as dsl_note (A_dnoteA) but for fold (dsl_vnote_v(V, 0, fmt, ap)), the entry and the
   frame descriptor (       ). Generated from A_dnoteA.v by       's                    (Sections DnA, DnRel, DnSpec
   copied with the constants renamed); the shared definitions and helper lemmas come from A_dnoteA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_dnoteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvAW.   (* the walk part of A_vnvA: dsl_vnote_v_specA (seat V's) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

Definition A_DV : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_vnote.                         (**         *)
Definition A_DV_SMRET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_vnote + 0x78)).  (**        : after [jal __asan_stack_malloc_0] (B l.88106) *)
Definition A_DV_VRET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_vnote + 0x11c)).  (**        : after [jal dsl_vnote_v] (B l.88147) *)

Section DvA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.

  (**         -> __asan_stack_malloc_0 ->        : the frame (zero, s6 .. s0, ra at SP0 - 128 .. SP0 - 56; a2 .. a7
      at SP0 - 48), sp realigned to SPF, a class-0 frame F0 *)
  Lemma dv_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SP0 SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> 8448 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 -> SP0 mod 16 = 0 ->
    SPF mod 32 = 0 -> SP0 - 144 <= SPF <= SP0 - 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SP0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F0 : Z) (jq : list byte) (j0 j1 j2 : word) (jk : list byte)
            (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SP0) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo SPF ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SP0 W ->
       0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 64) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F0 ->
       F0 + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB) m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 jk;
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP0 + -128) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SPF + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jq] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP0 + -112) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_dnoteA.dn_saves x1 x8 x9 x18 x19 x20 x21 x22 ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_dnoteA.dn_vargs x12 x13 x14 x15 x16 x17) ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 (SP0 + -48)) (Z_to_bv 64 SPF)
                  (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x11 x10 x20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_DV_SMRET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DV) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP16 SF32 SFB ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_DV, A_DV_SMRET in *.
    pose proof (munch_refl [(SP0 - 128, SP0)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 128%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beqz a0 (flag = 1): not taken ; li a0,64 ; jal __asan_stack_malloc_0 *)
    zstep. if_false. zstep. zstep.
    (* the heap after the 15 frame stores: they hit the thread stack, a client range (AI_frame) *)
    assert (HA1 : AHEAPa L RNG st LB m0).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m0 [(SP0 - 128, SP0)] HA _ WM _).
      - replace (SP0 - 128) with (SP0 + -128) by lia. exact MU.
      - constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (ULD : Z.land (SP0 + -128) 18446744073709551584 = SPF).
    { rewrite land_m32 by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    eapply evtF_cut.
    { eapply (HSM0 L RNG st LB m0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 64 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - (* the stack window's shadow: a sub-window of SZ, untouched by the frame stores *)
        unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegs m (SPF - 4096) 4096).
        { apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - (* the stack window is mapped: stk's bytes lie above the image, so they are the memory's own *)
        intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    (* what the call left alone: the image cells and the carved real frame, outside its ranges *)
    assert (DJ : forall x, (0 <= x < AddrAU.img_hi \/ SPF <= x < SP0) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++
                   stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m0 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    (* the stack below the carved frame is still mapped: it only grew *)
    assert (ST' : stk psegs m' lo (SP0 + -128)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI', SZ', SZF, SWF, FRC.
    (* the memory only grew: outside the carved frame by the call's growth, inside by the frame's cells at m' *)
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.outside_decA [(SP0 + -128, SP0)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegs m' (SP0 + -128) _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m' (SP0 + -128)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    (* the frame's three pieces: the zero word, the word at SP0 - 120, the saves and the varargs *)
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
      change (rw_cells psegs m' (SP0 + -128) ([c0] ++ [c1] ++ rest)) in FR end.
    apply rw_cells_app in FR. destruct FR as [FR0 FR12]. apply rw_cells_app in FR12. destruct FR12 as [FR1 FR2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR1, FR2.
    (* the word at SPF + 8 dv_setupA stores F0 into: the frame's word (SPF = SP0 - 128) or the stack word below the
       frame (SPF = SP0 - 144) *)
    assert (SLOT : exists jq, rw_cells psegs m' (SPF + 8) [CB 8 jq] /\ stk psegs m' lo SPF).
    { destruct (Z.eq_dec SPF (SP0 - 128)) as [EA|NA].
      - lazymatch type of FR1 with rw_cells _ _ _ [CB 8 ?j] => exists j end. split.
        + replace (SPF + 8) with (SP0 + -128 + 8) by lia. exact FR1.
        + destruct (stk_split psegs m' lo SPF (SP0 + -128) ST' ltac:(lia)) as [S1 _]. exact S1.
      - destruct (stk_carve psegs m' lo (SP0 + -128) 8 ST' ltac:(lia)) as [ST2 [jq SL]]. exists jq. split.
        + replace (SPF + 8) with (SP0 + -128 - Z.of_nat 8) by lia. exact SL.
        + destruct (stk_split psegs m' lo SPF (SP0 + -128 - Z.of_nat 8) ST2 ltac:(lia)) as [S1 _]. exact S1. }
    destruct SLOT as (jq & SL & STF).
    apply evtF_done. eapply K with (jq := jq).
    - intros x Hx. destruct (dn_entW_out L lo SP0 SPF (bv_unsigned x) LO0 ltac:(lia) ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact STF.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - (* the whole window below SP0: stack_malloc's top window is restored, the rest untouched *)
      eapply (dn_shz0_back L m m0 m' lo SP0 SPF W); try eassumption; lia.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in FIN2. exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exact FRC.
    - exact FR0.
    - exact SL.
    - replace (SP0 + -112) with (SP0 + -128 + 8 + 8) by lia. exact FR2.
  Qed.

  (**         ->         (the call of dsl_vnote_v): F0 into the real frame (SPF + 8), F0's header (magic, descriptor,
      pc), F0's shadow pattern (dn_shpat), the va_list cell (F0 + 32 := s0), the arguments (V, fold = 0, fmt, ap = s0) *)
  Lemma dv_setupA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (SP0 SPF F0 : Z)
      (j0 j1 j2 FLW : word) (jk jq : list byte)
      (y1 x3 y5 y6 y7 x10 x11 y11 y12 y13 y14 y15 y16 y17 x20 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 64) ->
    F0 + 64 <= SPF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= SPF -> SP0 <= 2^47 -> SPF mod 32 = 0 -> SP0 - 144 <= SPF <= SP0 - 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SPF + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jq] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPF 16 ->
    (forall (m' : word -> option byte) (jk1 jk2 : list byte),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SPF + 8, SPF + 16); (F0, F0 + 40); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 1102416563); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_dsl_vnote_3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 A_DV); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jk1;
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (SP0 + -48)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 16 jk2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_dnoteA.dn_shpat ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SPF + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 F0)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_DV_VRET) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7
                  (Z_to_bv 64 (SP0 + -48)) (Z_to_bv 64 SPF) x10 (Z_to_bv 64 0) x11 (Z_to_bv 64 (SP0 + -48)) y14 y15 y16 y17
                  x11 x10 (Z_to_bv 64 F0) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0)) (Z_to_bv 64 F0) x23 x24 x25 x26 x27 y28 y29 y30 y31)
             FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.A_DSL_VNOTE_V) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 (SP0 + -48)) (Z_to_bv 64 SPF)
               (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x11 x10 x20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27
               y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_DV_SMRET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until fc. intros F0P F64 ABK FBL SPA SPH SF32 SFB SZF SWF FRC SLC MI RIMG RFR RFS RSL K.
    unfold A_DV_SMRET, A_DSL_VNOTE_V, A_DV_VRET, A_DV in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK; lia. }
    (* the frame's shadow: 8 zero bytes, writable *)
    assert (SBR : AddrAU.img_hi <= Z.shiftr F0 3 + SHB /\ Z.shiftr F0 3 + SHB + 8 <= SPF /\
                  (Z.shiftr F0 3 + SHB + 8 <= F0 \/ F0 + 64 <= Z.shiftr F0 3 + SHB)).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (N8 : nshz F0 64 = 8%nat).
    { unfold nshz. replace (Z.shiftr (F0 + 64 - 1) 3 - Z.shiftr F0 3 + 1) with 8; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegs m (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N8 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegs m (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)])) in SHC.
    pose proof (munch_refl [(SPF + 8, SPF + 16); (F0, F0 + 24)] m) as MU2. pose proof (wmono_refl psegs m) as WM2.
    pose proof (munch_refl [(SPF + 8, SPF + 16); (F0, F0 + 40); (Z.shiftr F0 3 + SHB, Z.shiftr F0 3 + SHB + 8)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* mv s4,a0 ; j ; mv s6,s4 ; bnez s4 (taken: the fake frame) *)
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    (* sd s6,8(s1) ; lui ; auipc ; srl ; add s5 ; auipc ; addw ; add ; add ; the three header stores ; li a0,-13 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegs mc (Z.shiftr F0 3 + SHB) [CB 8 (repeat (Z_to_bv 8 0) 8)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. change (shadow_of F0) with (Z.shiftr F0 3 + SHB) in RFS. set (SBa := Z.shiftr F0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F0 3 + SHB)) by reflexivity.
    clearbody SBa.
    (* one C1 cell per shadow byte: each sb then hits its own cell *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegs mc SBa (repeat (C1 (Z_to_bv 8 0)) 8)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 8)] mc) as MU3; pose proof (wmono_refl psegs mc) as WM3 end.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    (* li a0,-15 *)
    zstep.
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E13 in SHC1.
    (* mv a0,s0 ; sd a0,32(s6) ; mv a3,s0 ; mv a0,s3 ; li a1,0 ; mv a2,s2 ; jal dsl_vnote_v *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr F0 3 + SHB) with (shadow_of F0) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| eassumption| | eassumption].
    unfold dn_shpat. cbn [map repeat app]. exact SHC1.
  Qed.
End DvA.

Section DvRel.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.

  (**         -> ret: f8 over the va_list's shadow byte, the retired magic, f5 over F0's 8 shadow bytes, the slot flag
      cleared, s6 .. s0 and ra back, sp = SP0 *)
  Lemma dv_relA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) L st LB (m : word -> option byte)
      (SP0 SPF F0 : Z) (hdr : word) (fv : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0 -> F0 mod 64 = 0 -> F0 + 64 <= SPF ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 8 <= F0 \/ F0 + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 8 <= SPF ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= FL -> FL + 1 <= SPF -> (FL + 1 <= F0 \/ F0 + 64 <= FL) ->
    (FL + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 8 <= FL) -> SPF + 128 <= SP0 -> SP0 <= 2 ^ 47 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hdr] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (F0 + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 FL)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m FL [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 fv] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_dnoteA.dn_shpat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP0 + -112) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_dnoteA.dn_saves x1 x8 x9 x18 x19 x20 x21 x22) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FL 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP0 - 128) 128 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(F0, F0 + 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 8); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> AHEAPa L RNG st LB m' ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 x4 t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (SP0 + -48)) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (Z_to_bv 64 F0) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0)) (Z_to_bv 64 F0) x23 x24 x25 x26 x27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_DV_VRET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG L st LB m SP0 SPF F0 hdr fv x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 FR fc FL
           FI F64 FBS SHS SHI SHL FLI FLS FLF FLSH SPB SPH HP HDR TAIL FLC SHC SAV MI RFR RFS RFL RSV K.
    unfold A_DV_VRET, dn_saves, dn_shpat in *. cbn [map repeat app] in SHC.
    remember (shadow_of F0) as SHF eqn:HSHF.
    pose proof (munch_refl [(F0, F0 + 8); (SHF, SHF + 8); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,4(s5) *)
    zstep.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    zstep.
    (* lui ; addw : the retired magic ; sd a0,0(s6) ; beqz s4 (not taken) ; li a0,-11 *)
    zstep. zstep. zstep. zstep. brF_f Br. try clear Br. zstep.
    replace (Z_to_bv 64 (-11)) with (Z_to_bv 64 18446744073709551605) by (apply Z_to_bv_eqm; reflexivity).
    (* f5 over the 8 shadow bytes *)
    do 3 zstep. do 3 zstep. do 2 zstep.
    (* ld a0,56(s4) ; sb zero,0(a0) ; j *)
    zstep. zstep. zstep.
    (* add sp,s0,-80 ; the 8 loads ; add sp,sp,128 ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    subst SHF.
    lazymatch goal with M : munch [(F0, F0 + 8); _; (FL, FL + 1)] m ?mf |- _ =>
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.outside_decA [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8); (FL, FL + 1)]
                                 (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (M x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[E|[]]]]; injection E as <- <-;
          [ lazymatch goal with C : rw_cells psegs mf F0 _ |- _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA mf F0); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf (shadow_of F0) _ |- _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA mf (shadow_of F0)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf FL _ |- _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA mf FL); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end ] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegs mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact M| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply M; cbn [outside]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia
    end.
  Qed.
End DvRel.

Section DvSpec.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** dsl_vnote(V, fmt = A, ...) from a caller whose sp is SP0 (16-aligned), the register varargs x12 .. x17 and the
      stacked ones stw at SP0: dsl_vnote_v(V, 0, fmt, ap) (A_vnvA.dsl_vnote_v_specA) inside dsl_note's frame; the post
      is dsl_vnote_v's (vnv_postA) at SP0, fold 0 *)
  Lemma dsl_vnote_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) L (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) LB (m : word -> option byte)
      (SP0 lo W vA A : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (fmt : list Z) (stw : list word) (args : list PL.parg)
      (ps : list (list Z)) (r : Z) (canary : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    let l := concat ps in
    let slots := [x12; x13; x14; x15; x16; x17] ++ stw in
    (* the stack: SP0 16-aligned, a window [SP0 - W, SP0) with a 32-aligned bottom *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + W <= SP0 -> 17408 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 ->
    SP0 mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m (SP0 - W) (W - 128) ->
    (* the runtime and the heap *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.ssp_cells m canary ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout ->
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SP0 + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength stw <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> SP0 + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength stw <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 3 ->
    (* V *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_out_bytes v + 239 < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_out_written v + 239 < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA 648 -> vA mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA -> vA + 648 <= 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA 648 ->
    (exists cls FA fn, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn) LB
               /\ FA <= vA /\ vA + 648 <= FA + fn) ->
    (* stdout *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.stdout_file m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_dsl_vnote_v_4 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout) [Z_to_bv 8 0] ->
    (* the format and the arguments *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s stw) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l = r -> 1 <= r <= 239 -> Forall (fun c => 0 <= c < 256) l ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (SP0 - W) (W - 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA 648 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) 81 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnote_emA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.stdout_fwritex OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa l else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret tt) st
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_postA AI L RNG st LB lo SP0 W vA 0 v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DV) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros RNG L st LB m SP0 lo W vA A v fmt stw args ps r canary
           x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FRG fc l slots
           LOI LOA LOW W0 W32 SPH SP16 ST SZ AWS MI SHB0 UAR0 UGOT ASH SSP RCL HA LK FKR HTOP SH47 SMF0 SMF
           V WF OB OW SZV V8 VI VB VAM VBLK SOF GOT SOC SHO FMT P1 PFX BYS AA PP FPC LR RB BY FRM
           RSTK RIMG RFK WSS RRB RV RSV RSHO.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    (* the realigned sp dsl_vnote_v runs on *)
    set (SPF := (SP0 - 128) / 32 * 32).
    assert (SF32 : SPF mod 32 = 0) by (unfold SPF; clear; Z.div_mod_to_equations; lia).
    assert (SFB : SP0 - 144 <= SPF <= SP0 - 128) by (unfold SPF; clear - SP16; Z.div_mod_to_equations; lia).
    clearbody SPF.
    assert (ZS : 0 <= zlength stw) by (unfold zlength; lia).
    assert (HTOP0 : SP0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) by lia.
    apply implAM_from_evt.
    eapply (dv_entryA AI HSM0) with (SPF := SPF) (lo := lo) (W := W); try eassumption; try lia.
    intros m1 F0 jq j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
           MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UGOT1 SZ1 F0P F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FR0 SL SAV.
    cbv beta. apply implAM_from_evt.
    assert (RF0 : rng RNG F0 64).
    { destruct RFK as (RF1 & _ & _). eapply ExecF.rng_sub; [exact RF1| lia| lia]. }
    assert (RS0 : rng RNG (shadow_of F0) 8).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
      eapply ExecF.rng_sub; [exact RF2| |]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RSL : rng RNG SPF 16) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG _ LB m HA) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    assert (FAB : F0 + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK. lia. }
    eapply dv_setupA; try eassumption; try lia.
    intros m2 jk1 jk2 MU2 WM2 MI2 FRC2 SHC2 SL2.
    cbv beta.
    (* the layout *)
    destruct VBLK as (cls & FA & fn & INV & FV0 & FV1).
    pose proof (LK _ INV) as VAB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VAB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in VAB.
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKu.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FKRu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    assert (SF0 : (AddrAU.img_hi / 8 + 2147450880) <= shadow_of F0 /\ shadow_of F0 + 8 <= 17594332495872).
    { clear - ABKu FAB AHI F64. rewrite A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAF : (AddrAU.img_hi / 8 + 2147450880) <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)).
    { clear - AF1. rewrite A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SLO : (AddrAU.img_hi / 8 + 2147450880) <= shadow_of lo).
    { clear - LOI. rewrite A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SSP0 : shadow_of SPF <= shadow_of SP0 /\ shadow_of SP0 <= 17594333495296).
    { clear - SFB SPH LOA ALO LOW W0. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAFu : shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of SPF).
    { clear - AF2 FKRu SFB LOA LOW W0 ALO. rewrite !A_minvA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }
    assert (SHFK0 : shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) <= shadow_of F0
                    /\ shadow_of F0 + 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
                                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !A_minvA.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    assert (F0D : forall b, In b LB -> F0 + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= F0).
    { intros b INB. clear - HA1 INB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) <> b)
        by (intro E; apply NIN; rewrite E; exact INB).
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 0)) with 64 in DJ. lia. }
    pose proof (F0D _ INV) as VF0.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VF0.
    (* the entry's and the setup's windows, composed *)
    assert (MU12 : munch (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)]) m m2).
    { eapply vnv_munch_trans; [exact MU1| exact MU2|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    assert (WM1 : wmono psegs m m1) by exact (ShadowKitA.wmono_grow psegs _ _ GR1).
    assert (WM12 : wmono psegs m m2) by (intros x Hx; apply WM2; apply WM1; exact Hx).
    assert (HW12 : Forall (fun iv => AddrAU.img_hi <= fst iv)
                     (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)])).
    { unfold vnv_entW. clear - LOI SLO AF1 SAF ABKu SF0 LOW W0 SFB. vnv_fall. }
    assert (RO12 : vnv_roapart (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)])).
    { unfold vnv_roapart, vnv_entW. clear - LOI LOA ALO SLO AF1 FKRu SAF ABKu SF0 LOW W0 SFB. vnv_fall. }
    pose proof (vnv_sof_hi _ m m2 _ SOF MU12 WM12 HW12) as SOF2.
    pose proof (vnv_ssp_hi _ m m2 _ SSP MU12 WM12 HW12) as SSP2.
    assert (ASH2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport;
        [exact ASH| exact MU12| exact WM12| exact (vnv_ashsafe_hi _ HW12)]. }
    assert (RCL2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rclean m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout).
    { eapply vnv_rclean; [exact RCL| exact MU12| exact WM12|]. unfold vnv_entW.
      clear - LOA ALO SLO FKRu SAF ABKu SF0 LOW W0 SFB. vnv_fall. }
    assert (GOT2 : rw_cells psegs m2 AddrAU.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAU.d_stdout)]).
    { eapply rw_cells_transport; [exact GOT| exact MU12| exact WM12|]. apply vnv_dj_hi; [exact HW12|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (SOC2 : rw_cells psegs m2 AddrAU.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_transport; [exact SOC| exact MU12| exact WM12|]. apply vnv_dj_hi; [exact HW12|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (SHO2 : u8ro psegs m2 (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_transport; [exact SHO| exact MU12|]. cbn [length Z.of_nat Pos.of_succ_nat].
      change (shadow_of AddrAU.d_stdout)
        with ltac:(let v := eval vm_compute in (shadow_of AddrAU.d_stdout) in exact v). unfold vnv_entW. cbn [app disjoint_from].
      clear - LOA ALO SLO FKRu SAF ABKu SF0 LOW W0 SFB. repeat split; try exact I; lia. }
    assert (SHB2 : shbase_ok psegs m2).
    { destruct SHB0 as [G0 S0]. unfold shbase_ok, A_SHGOT, A_SHVAR in *. split;
        (eapply rw_cells_transport; [eassumption| exact MU12| exact WM12|]); apply vnv_dj_hi; try exact HW12;
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    assert (UAR2 : uar_on psegs m2).
    { unfold uar_on in *. unfold A_UAR in *. eapply rw_cells_transport; [exact UAR0| exact MU12| exact WM12|].
      apply vnv_dj_hi; [exact HW12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (UGOT2 : rw_cells psegs m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
    { eapply rw_cells_transport; [exact UGOT| exact MU12| exact WM12|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT.
      apply vnv_dj_hi; [exact HW12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (ST2 : stk psegs m2 lo SPF) by (eapply vnv_stk_wmono; [exact ST1| exact WM2| exact LOI]).
    (* the stack window dsl_vnote_v gets: [SP0 - W, SPF) *)
    set (W' := SPF - (SP0 - W)).
    assert (EW : SPF - W' = SP0 - W) by (unfold W'; lia).
    assert (W'32 : W' mod 32 = 0) by (unfold W'; clear - W32 SF32; Z.div_mod_to_equations; lia).
    assert (W'B : W - 144 <= W' <= W - 128) by (unfold W'; lia).
    clearbody W'.
    assert (SZ2 : stk_shz0 psegs m2 SPF W').
    { unfold stk_shz0 in *. rewrite EW.
      assert (H1 : shz0 psegs m1 (SP0 - W) W') by (apply (shz0_sub psegs m1 (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ1]).
      unfold shz0, u8ro in *. eapply bytes_at_munch; [exact H1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (HN : Z.of_nat (nshz (SP0 - W) W') = W' / 8).
      { rewrite A_minvA.nshz_val by lia. clear - W32 W'32. Z.div_mod_to_equations. lia. }
      assert (HI : Z.of_nat i < W' / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
      remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
      clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 W32 W'32 W'B SF32 SFB SPH.
      cbn [outside]. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia. }
    assert (AW2 : Callee6a.asan_win m2 (SPF - W') W').
    { rewrite EW. destruct AWS as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [clear - AMR W'B; unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (WS2 : CalleeF6a.win_shad_rng RNG (SPF - W') W').
    { rewrite EW. clear - WSS W'B W32 SP16. unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact WSS| lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* the heap with F0's frame *)
    assert (HA2 : AHEAPa L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB) m2).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m2 _ HA1 MU2 WM2 _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
      - right. right. right. right. exists 0, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 0)) with 64. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
    assert (LK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB)).
    { intros b [<-|INB]; [| exact (LK b INB)].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. exact ABK. }
    assert (SMF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB) 3).
    { destruct SMF as (pos & PB & NIN). exists pos. split; [exact PB|]. intros [E|IN]; [congruence| exact (NIN IN)]. }
    (* V, its zero shadow, at m2 *)
    pose proof (vnv_fk_V LB m m1 vA v cls FA fn FK1 INV FV0 FV1 ltac:(lia) VB V) as V1.
    assert (V2 : VAT psegs m2 vA v).
    { unfold VAT in *. eapply rw_cells_munch; [exact V1| exact MU2|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [outside]. clear - Hx VF0 VAB FV0 FV1 SF0 SFB LOA ALO LOW W0. repeat split; try exact I; lia. }
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SZV0 : u8ro psegs m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV. exact SZV. }
    pose proof (vnv_fk_Vsh LB m m1 vA cls FA fn FK1 INV FV0 FV1 ltac:(lia) V8 VB SZV0) as SZV1.
    assert (SZV2 : shz0 psegs m2 vA 648).
    { unfold shz0. rewrite N81. unfold shadow_of. unfold u8ro in *. eapply bytes_at_munch; [exact SZV1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi. pose proof (Nat2Z.is_nonneg i) as HI0.
      assert (HI : Z.of_nat i < 81) by lia. clear Hi. remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
      cbn [outside]. clear - HI HI0 VF0 VAB FV0 FV1 V8 F64 ABKu SF0 SFB LOA ALO LOW W0.
      rewrite !A_minvA.shadow_of_div. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia. }
    (* the format and the arguments at m2: .rodata and its shadow are apart from every window so far *)
    assert (FMT2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok RNG m2 A fmt)
      by (eapply vnv_astr_munch; [exact FMT| exact MU12| exact WM12| exact RO12]).
    assert (AA2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m2 slots args)
      by (eapply vnv_aargs_munch; [exact AA| exact MU12| exact WM12| exact RO12]).
    assert (PF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m2).
    { clear - PFX MU12 WM12 RO12. destruct PFX as (U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.A6A_PFX in *.
      split; [| split; [| exact WS]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU12|].
        apply vnv_dj_rosh; [exact RO12| |]; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.A6A_PFX;
          Z.div_mod_to_equations; lia.
      - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| exact WM12]. }
    (* ap = SP0 - 48: the register varargs from the frame, then the stacked ones at SP0 *)
    assert (SAV2 : rw_cells psegs m2 (SP0 + -112) (dn_saves x1 x8 x9 x18 x19 x20 x21 x22 ++ dn_vargs x12 x13 x14 x15 x16 x17)).
    { eapply rw_cells_munch; [exact SAV| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      clear - Hx SFB ABKu SF0 FAB LOA ALO LOW W0. repeat split; try exact I; lia. }
    assert (VAB2 : bytes_at psegs m2 (SP0 + -48) (u64s slots)).
    { unfold slots. rewrite u64s_app. apply bytes_at_app. split.
      - pose proof SAV2 as SAVv.
        apply rw_cells_app in SAVv. destruct SAVv as [_ SAVv]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ dn_saves] in SAVv.
        replace (SP0 + -112 + 64) with (SP0 + -48) in SAVv by lia.
        destruct SAVv as ((_ & BA) & _). exact BA.
      - rewrite u64s_length. cbn [length]. replace (SP0 + -48 + Z.of_nat (8 * 6)) with SP0 by lia.
        eapply bytes_at_transport; [exact BYS| exact MU12|]. rewrite u64s_length.
        unfold vnv_entW. cbn [app disjoint_from]. clear - LOA ALO SLO FKRu SAF SAFu SSP0 ABKu SF0 LOW W0 SFB AF1.
        repeat split; try exact I; lia. }
    assert (ZSL : zlength slots = 6 + zlength stw) by (unfold slots, zlength; rewrite length_app; cbn [length]; lia).
    assert (RVA : rng RNG (SP0 + -48) (8 * zlength slots)) by (rewrite ZSL; eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (VBLK2 : exists cls FA fn,
               In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB)
               /\ FA <= vA /\ vA + 648 <= FA + fn)
      by (exists cls, FA, fn; split; [right; exact INV| lia]).
    (* dsl_vnote_v(V, 0, fmt, ap) *)
    eapply implAM_post_evt.
    { eapply (dsl_vnote_v_specA AI FREL RTMS HSM VSN FWR ACI_FILE ACI_BUF FFLAG RNG L st
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) :: LB)
                m2 SPF lo W' vA 0 A (SP0 + -48) v fmt slots args ps r canary); try eassumption; try lia.
      }
    intros u st' ms' POST.
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m5 & POST).
    destruct POST as (EMS & FRM' & MU5 & WM5 & MI5 & ST5 & SZ5 & V5 & SO5 & SS5 & HA5 & KP5).
    subst ms'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc ?ra) _ _ _ _) =>
      replace (ret_pc ra) with (Z_to_bv 64 A_DV_VRET) by (unfold A_DV_VRET; symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* the release's cells at m5: F0's header and flag pointer, F0's shadow (dsl_vnote_v kept F0's block and its
       shadow), the slot flag (FrameFlagA), the saves (above dsl_vnote_v's window) *)
    pose proof (FFLAG _ _ _ _ _ 0 F0 _ HA5 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in FLC.
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FLBu.
    pose proof (FLD _ (or_intror INV)) as FLV.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FLV.
    assert (KF0 : forall a, F0 <= a < F0 + 64 -> m5 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha. apply KP5; [clear - Ha FAB AHI ABKu; lia| clear - Ha VF0 FV0 FV1; lia|].
      left. eexists. split; [left; reflexivity|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia. }
    assert (KS0 : forall a, shadow_of F0 <= a < shadow_of F0 + 8 -> m5 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha. apply KP5; [clear - Ha SF0; lia| clear - Ha SF0 VAB FV0 FV1; lia|].
      right. exists (8 * (a - SHB)). split.
      - exists 0, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0). split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64.
        clear - Ha F64. rewrite A_minvA.shadow_of_div in Ha. unfold SHB in *. Z.div_mod_to_equations. lia.
      - rewrite A_minvA.shadow_of_div. unfold SHB. replace (8 * (a - 2147450880)) with ((a - 2147450880) * 8) by lia.
        rewrite Z.div_mul by lia. lia. }
    assert (HDR5 : rw_cells psegs m5 F0 [C8 (Z_to_bv 64 1102416563)]).
    { pose proof (vnv_cells_mid m2 F0 [] _ _ FRC2) as H. cbn [cells_size Z.of_nat] in H. rewrite Z.add_0_r in H.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.rw_cells_agreeA; [exact H|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply KF0. lia. }
    assert (TL5 : rw_cells psegs m5 (F0 + 56) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0))]).
    { pose proof (vnv_cells_mid m2 F0 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAU.a_dsl_vnote_3); C8 (Z_to_bv 64 A_DV); CB 8 jk1;
                                      C8 (Z_to_bv 64 (SP0 + -48)); CB 16 jk2] _ [] FRC2) as H.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H. try change (Z.of_nat 56) with 56 in H.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.rw_cells_agreeA; [exact H|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply KF0. lia. }
    assert (SHC5 : rw_cells psegs m5 (shadow_of F0) dn_shpat).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.rw_cells_agreeA; [exact SHC2|]. intros a Ha. unfold dn_shpat in Ha. cbn in Ha. apply KS0. lia. }
    assert (SAV5 : rw_cells psegs m5 (SP0 + -112) (dn_saves x1 x8 x9 x18 x19 x20 x21 x22)).
    { pose proof SAV2 as SAVs. apply rw_cells_app in SAVs. destruct SAVs as [SAVs _].
      eapply rw_cells_munch; [exact SAVs| exact MU5|]. intros x Hx. unfold dn_saves in Hx. cbn in Hx.
      unfold vnv_W, vnv_entW. cbn [app outside].
      clear - Hx SFB ABKu SF0 LOA ALO LOW W0 VAB FV0 FV1 SLO FKRu SAF SAFu SSP0. repeat split; try exact I; lia. }
    assert (RQ0 : AddrAU.img_hi <= F0) by (clear - ABKu; lia).
    assert (RQ1 : shadow_of F0 + 8 <= F0 \/ F0 + 64 <= shadow_of F0) by (clear - ABKu SF0; lia).
    assert (RQ2 : AddrAU.img_hi <= shadow_of F0) by (clear - SF0; lia).
    assert (RQ3 : shadow_of F0 + 8 <= SPF) by (clear - SF0 ALO LOA LOW W0 SFB; lia).
    assert (RQ4 : AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLBu; lia).
    assert (RQ5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 + 1 <= SPF)
      by (clear - FLA ALO LOA LOW W0 SFB; lia).
    assert (RQ6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 + 1 <= F0
                  \/ F0 + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLR1 FLR2; lia).
    assert (RQ7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 + 1 <= shadow_of F0
                  \/ shadow_of F0 + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLBu SF0; lia).
    assert (RQ8 : F0 + 64 <= SPF) by (clear - FAB ALO LOA LOW W0 SFB; lia).
    assert (RQ9 : SPF + 128 <= SP0) by lia.
    assert (RFM : rng RNG (SP0 - 128) 128) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    eapply (dv_relA AI FREL _ RNG L (psa_m st) LB m5 SP0 SPF F0 (Z_to_bv 64 1102416563) (Z_to_bv 8 1)
              x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); try eassumption.
    intros m6 k0 k1 k2 c0 c1 c2 c3 c4 c5 c6 c7 k3 k4 k5 k6 MU6 GR6 MI6 HA6.
    assert (WM6 : wmono psegs m5 m6) by exact (ShadowKitA.wmono_grow psegs _ _ GR6).
    assert (MU26 : munch (vnv_W L lo SPF vA ++ [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8);
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0,
                                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 + 1)]) m2 m6).
    { eapply vnv_munch_trans; [exact MU5| exact MU6|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    pose proof (vnv_munch3 _ _ _ m1 m2 m5 m6 MU2 MU5 MU6) as MU16.
    unfold vnv_postA. cbv beta.
    exists k0, k1, k2, c0, c1, c2, c3, c4, c5, c6, c7, k3, k4, k5, k6, FR', fc', m6.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { (* every window lies in vnv_W at SP0 *)
      eapply vnv_munch_trans; [exact MU12| exact MU26|]. intros x Hx. unfold vnv_W in Hx |- *.
      destruct (vnv_outside_app _ _ _ Hx) as [O1 O2].
      unfold vnv_entW in O1 |- *. cbn [app outside] in O1, O2 |- *.
      clear - O1 O2 SHFK0 SSP0 FIN1 FIN2 FLR1 FLR2 LOW W0 SFB. repeat split; try exact I; lia. }
    split.
    { intros x Hx. apply WM6. apply WM5. apply WM12. exact Hx. }
    split; [exact MI6|].
    split.
    { eapply vnv_stk_wmono; [exact ST| | exact LOI]. intros x Hx. apply WM6. apply WM5. apply WM12. exact Hx. }
    split.
    { (* the stack's shadow below SP0: [SP0 - W, SPF) from dsl_vnote_v's post, [SPF, SP0) untouched since the entry *)
      unfold stk_shz0 in *. rewrite EW in SZ5.
      assert (B6 : shz0 psegs m6 (SP0 - W) W').
      { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact SZ5| exact MU6|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz (SP0 - W) W') = W' / 8).
        { rewrite A_minvA.nshz_val by lia. clear - W32 W'32. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < W' / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 W32 W'32 W'B SF32 SFB SPH FLBu FLA.
        cbn [outside]. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      assert (T1 : shz0 psegs m1 SPF (SP0 - SPF)) by (apply (shz0_sub psegs m1 (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ1]).
      assert (T6 : shz0 psegs m6 SPF (SP0 - SPF)).
      { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact T1| exact MU16|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz SPF (SP0 - SPF)) = (SP0 - SPF) / 8).
        { rewrite A_minvA.nshz_val by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < (SP0 - SPF) / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        unfold vnv_W, vnv_entW. cbn [app outside].
        clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 SP16 SF32 SFB SPH FLBu FLA VAB FV0 FV1 FKRu AF2 AF1.
        rewrite !A_minvA.shadow_of_div. unfold SHB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
        Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      replace SPF with (SP0 - W + W') in T6 at 1 by lia.
      pose proof (shz0_app psegs m6 (SP0 - W) W' (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - W32; Z.div_mod_to_equations; lia) ltac:(clear - EW SF32; Z.div_mod_to_equations; lia)
                    ltac:(lia) B6 T6) as A6.
      replace (W' + (SP0 - SPF)) with W in A6 by lia. exact A6. }
    split.
    { (* V: apart from the release's windows *)
      unfold VAT in *. eapply rw_cells_munch; [exact V5| exact MU6|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [outside]. clear - Hx VF0 SF0 VAB FV0 FV1 FLV. repeat split; try exact I; lia. }
    split; [eapply vnv_sof_hi; [exact SO5| exact MU6| exact WM6| clear - ABKu SF0 FLBu; vnv_fall]|].
    split; [eapply vnv_ssp_hi; [exact SS5| exact MU6| exact WM6| clear - ABKu SF0 FLBu; vnv_fall]|].
    split; [exact HA6|].
    (* the heap's blocks and their fake shadows: kept by the entry, by the setup (apart), by dsl_vnote_v (its post, over
       a longer list), by the release (apart) *)
    intros a Ha NV KB.
    assert (OK : outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8);
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F0 + 1)] a
                 /\ outside [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)] a).
    { destruct KB as [(b & INB & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)].
      - pose proof (LK _ INB) as BB. pose proof (F0D _ INB) as BF. pose proof (FLD _ (or_intror INB)) as BL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BB.
        cbn [outside]. clear - B1 B2 BB BF BL SF0 SFB LOA ALO LOW W0.
        repeat split; try exact I; lia.
      - subst a. pose proof (LK _ INF) as BB. pose proof (F0D _ INF) as BF.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BB, BF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BB.
        cbn [outside]. clear - A1 A2 BB BF ABKu FLBu F64 SFB LOA ALO AHI LOW W0.
        rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
    destruct OK as [O6 O2].
    rewrite (MU6 (Z_to_bv 64 a)) by (rewrite unsigned_lit by lia; exact O6).
    rewrite (KP5 a Ha NV).
    2:{ destruct KB as [(b & INB & B) | (a' & (cls' & A' & n' & INF & R) & E)].
        - left. exists b. split; [right; exact INB| exact B].
        - right. exists a'. split; [exists cls', A', n'; split; [right; exact INF| exact R]| exact E]. }
    rewrite (MU2 (Z_to_bv 64 a)) by (rewrite unsigned_lit by lia; exact O2).
    apply FK1; [exact Ha| exact KB].
  Qed.
End DvSpec.
