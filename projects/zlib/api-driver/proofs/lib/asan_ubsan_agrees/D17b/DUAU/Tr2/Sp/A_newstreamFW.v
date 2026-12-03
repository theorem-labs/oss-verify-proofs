(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (               ), seat of         under               DRAFT, UNBUILT: the statement and the WALK of
   new_stream's contract on the both image (ROW 3 of                                      ; the pieces stand in
   A_newstreamF.v). new_stream (       , both listing l.90953-     ):
     add sp,-16 ; sd ra,8(sp) ; sd s0,0(sp) ; s0 := the shadow base (GOT -> __asan_shadow_memory_dynamic_address) ;
     a0 := dsl_zalloc(V, 112)                                   [A2's Both/DUA/Sp/A_zallocAW.dsl_zalloc_specA]
     NULL: the epilogue, return 0.
     else: the UBSan check a0 mod 8 = 0 (+ 0x28); three shadow-checked stores a0 + 64 := neg(fa_ready) & zalloc_hook,
     a0 + 72 := neg(fa_ready) & zfree_hook, a0 + 80 := 0 (fa_ready = 1: the hooks); the epilogue, return a0.
   The callee runs at sp - 16 with ra =         and s0 = the shadow base; its post is carried to new_stream's return
   by the silent steps after it (implMDA_post_evtNS, the both-image twin of                                   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* shr3_lit, vsh, fix0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16.                    (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_newstreamF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require SysStepF.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).

(* a disjunctive placement fact, out of lia's sight and back (A_zallocAW's) *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section NewStreamWA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** mmap-port's __asan_memset in the footprint form, as in A_zallocAW (dsl_zalloc's Section hypothesis) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** silent machine steps after a callee's implMDA ends (the both image's DUA/Zi/A_uwhookA.implMDA_post_evtU) *)
  Lemma implMDA_post_evtNS : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
      (Q Q' : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG' (Q a s' RNG') ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.

  (** what new_stream keeps for its caller: the frame stores (below sp), the callee's zpresA at sp - 16, and the
      stores after the call (W2, apart from every client address at sp) *)
  Lemma ns_zpres : forall L RNG st LB (m m1 m2 m3 : mem) sp vA W2,
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= sp - 16 -> sp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI LB (sp - 16) vA m1 m2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W2 m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 m3 ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W2 a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA AI LB sp vA m m3.
  Proof.
    intros L RNG st LB m m1 m2 m3 sp vA W2 HA SPL SPH MU1 WM1 ZP MU3 WM3 OUT a Ha HC NV.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (client_lo AI _ _ _ _ _ _ _ HA HC) as HS.
    assert (HC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 16) a)
      by (destruct HC as [H|H]; [left; lia| right; exact H]).
    destruct (ZP a Ha HC' NV) as [E2 W2'].
    assert (E1 : m1 (wa a) = m (wa a)) by (apply MU1; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]).
    assert (E3 : m3 (wa a) = m2 (wa a)) by (apply MU3; rewrite wa_unsigned by lia; exact (OUT a Ha HC)).
    split; [rewrite E3, E2, E1; reflexivity|].
    intros W0. apply WM3. apply W2'. apply WM1. exact W0.
  Qed.

  Lemma new_stream_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : alayout) (sp vA lo : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v -> vA mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_live v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_live d -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_live v <= 4194304 ->
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.v_in_fake LB vA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    lo <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.NEW_STREAM_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.A_ZALLOC_RA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.NEW_STREAM_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)] ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready + 1 <= snd iv) ->
    (* the footprint: the stack from the run's floor to its top, the image, V and its shadow *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.new_stream_postA AI
              x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 L sp vA v d s LB lo m r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.A_NEW_STREAMF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros V WF AL LIVE LR HA VF VR MI ST LOA LOS SP16 STOP U2 U1 RV RT SZV SZS FAR ACIF FSTK FIMG FV FVS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof VF as (cV & FA & fn & INV & FAV & VFA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INV) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.NEW_STREAM_STACK_A, ZALLOC_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in LOS, SZS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    unfold VSIZE in VFA. unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VR.
    (* dsl_zalloc's stack window, the top part of new_stream's *)
    assert (SZS1 : shz0 psegs m (sp - 16 - (64 + 4096)) (64 + 4096)).
    { unfold stk_shz0 in SZS.
      exact (shz0_sub psegs m (sp - (16 + (64 + 4096))) (16 + (64 + 4096)) (sp - 16 - (64 + 4096)) (64 + 4096)
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS). }
    clear SZS.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    apply implMDA_prefix.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.A_NEW_STREAMF.
    (* add sp,sp,-16 ; sd ra,8(sp) ; sd s0,0(sp) *)
    zstep. carve_frame 16%nat ST. zstep. zstep.
    (* auipc a1 ; ld a1 <- the GOT slot ; ld s0 <- the shadow base ; li a1,112 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    lazymatch goal with |- implMDA _ _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (HA1 : AHEAPa L RNG (psa_m s) LB m1)
        by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m m1 [(sp - 16, sp)] HA MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; lia);
      assert (SZV1 : shz0 psegs m1 vA VSIZE)
        by (unfold shz0, u8ro in SZV |- *; eapply bytes_at_munch; [exact SZV| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz, VSIZE in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia);
      assert (SZS2 : stk_shz0 psegs m1 (sp + -16) (64 + 4096))
        by (unfold stk_shz0; replace (sp + -16 - (64 + 4096)) with (sp - 16 - (64 + 4096)) by lia;
            unfold shz0, u8ro in SZS1 |- *; eapply bytes_at_munch; [exact SZS1| exact MU|];
            intros i Hi; cbn [outside]; split; [|exact I];
            unfold shadow_of, SHB, nshz in *; rewrite ?repeat_length in Hi;
            rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
    end.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA1 RT) as RT1.
    (* the callee's post is left for the callee's statement to fix (an evar made outside any binder) *)
    eapply (implMDA_post_evtNS RNG _ s _ _).
    { (* dsl_zalloc(V, 112) at sp - 16 *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocAW.dsl_zalloc_specA AI MSETF RESV RNG L (sp + -16) vA 112 lo v d s LB).
      all: first [ assumption | (vat_close; assumption) | exact WF | exact AL | exact LIVE | exact LR | exact HA1 | exact VF
                 | (unfold amem_rng, HIGHMEM_LO, SHB, VSIZE; lia) | exact U2 | exact U1 | exact RV | exact RT1
                 | exact SZV1 | exact SZS2 | exact FIMG | exact FV | exact FVS
                 | (unfold ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia)
                 | (Z.div_mod_to_equations; lia) | lia
                 | (eapply rng_sub; [exact FSTK| lia| lia]) | exact FSTK ]. }
    (* back in new_stream at + 0x20 *)
    intros r s' RNG' ms' (LE & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2
                    & EMS & MI2 & ST2 & SOE & RT2 & SZV2 & ZP & RR).
    subst ms'.
    (* the return address as the callee's post states it: the literal of the MS at the call *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity])
    end.
    (* the frame cells survive the call: they lie at / above the callee's sp, client addresses there *)
    lazymatch type of ZP with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zpresA _ _ _ _ ?m1 _ =>
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp + -16) x ->
                 ~ (vA + 176 <= x < vA + 192) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m1 m2 x)
        by (intros x Hx HC NV; destruct (ZP x Hx HC NV) as [E W]; apply rd_keep_eq; [exact E| exact W])
    end.
    lazymatch goal with FR : rw_cells psegs ?m1 (sp + -16) ?cs |- _ =>
      assert (FR2 : rw_cells psegs m2 (sp + -16) cs)
        by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs m1 m2 _ cs FR);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| left; lia| lia]);
      clear FR
    end.
    (* the footprint after the call holds the image (fa_ready's read) and the stack (the epilogue's loads) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FIMG) as FIMG2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
    destruct r as [[|] d'].
    - (* granted: the block A, the stream q = A + 16 *)
      destruct RR as (p & A & EP & EA & BR & LOK2 & HA2 & BLK & VAT2 & RA & RAS).
      subst a0.
      pose proof BR as (BK & BN0 & BTOP & BM16).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 (or_introl eq_refl))
        as (_ & _ & _ & _ & ABS & _).
      assert (NEV : HB p A (16 + 112) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cV) FA fn) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2
                    (or_introl eq_refl) (or_intror INV) NEV) as DJV.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJV.
      assert (BV : vA + 648 <= A \/ A + (16 + 112) <= vA) by lia.
      (* RETARGET r4 (              ,    ): the 11-15 image end         (=         ) is the AU image end AddrAU.img_hi
         (= ABase.AIMG_HI, unfolded in BK) *)
      assert (A0 : AddrAU.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
      (* fa_ready after the call: a client address the callee keeps *)
      assert (FAR2 : rw_cells psegs m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)]).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep psegs _ m2 _ _ FAR).
        intros x Hx. cbn [cells_size csize] in Hx. destruct ACIF as (iv & IN & L1 & L2). apply KP; [lia| | lia].
        right; left. exists iv. split; [exact IN| lia]. }
      clear FAR ACIF.
      clear DJV NEV.
      (* the stream q = A + 16; its 14 shadow bytes are zero (AI_block's ablock_shadow, granules 2 .. 15) *)
      assert (SZQ : u8ro psegs m2 (Z.shiftr (A + 16) 3 + SHB) (repeat (Z_to_bv 8 0) 14)).
      { unfold u8ro, bytes_at.
        split; [unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        split; [cbn [length repeat]; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
        intros i Hi. cbn [length repeat] in Hi. rewrite nth_error_repeat by lia.
        pose proof (ABS (2 + Z.of_nat i) ltac:(lia) ltac:(lia)) as E.
        replace (8 * (2 + Z.of_nat i) + 8 <=? 16 + 112) with true in E by (symmetry; apply Z.leb_le; lia).
        unfold mrd.
        replace (wa (Z.shiftr (A + 16) 3 + SHB + Z.of_nat i))
          with (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + (2 + Z.of_nat i)))
          by (f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        rewrite E. reflexivity. }
      clear ABS.
      assert (RQ : rng RNG' (A + 16) 112) by (eapply rng_sub; [exact RA| lia| lia]).
      assert (RQS : rng RNG' (Z.shiftr (A + 16) 3 + SHB) 14).
      { eapply rng_sub; [exact RAS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      (* q's shadow lies in the shadow band: apart from the block, V, the stack and the image *)
      (* stated against the stream q = A + 16 itself, the store tactic's own terms (A_wantinfWA.wi_hooksA's SQB) *)
      assert (SQB : 0 <= Z.shiftr (A + 16) 3 + SHB
                    /\ (Z.shiftr (A + 16) 3 + SHB + 14 <= A + 16 \/ A + 16 + 112 <= Z.shiftr (A + 16) 3 + SHB)
                    /\ Z.shiftr (A + 16) 3 + SHB + 14 <= lo).
      { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      (* the block's cells: the header at A, the zeroed z_stream at A + 16 in five parts *)
      pose proof (proj1 (Startup_kit.rw_cells_app psegs m2 A
                           [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 112))]
                           [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))]) BLK) as [BH BQ].
      clear BLK. cbn [cells_size csize Nat.add] in BQ.
      replace (A + Z.of_nat 16) with (A + 16) in BQ by lia.
      assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
      pose proof (rw_cells_split_CB psegs m2 (A + 16) [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat BQ E112) as BQ5.
      cbn [mk_CB_cells app] in BQ5. clear BQ.
      replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in BQ5 by (vm_compute; reflexivity).
      replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112)))))))
        with (repeat (Z_to_bv 8 0) 24) in BQ5 by (vm_compute; reflexivity).
      set (q := A + 16) in *. assert (QA : q = A + 16) by reflexivity. clearbody q.
      assert (Q8 : q mod 8 = 0) by (rewrite QA; Z.div_mod_to_equations; lia).
      pose proof (munch_refl [(q + 64, q + 88)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
      set (SQ := Z.shiftr q 3 + SHB) in *. assert (ESQ : id (SQ = Z.shiftr q 3 + SHB)) by reflexivity. clearbody SQ.
      (* the shadow window's length as a number, for the store tactic's disjointness check (wi_hooksA's HN14) *)
      assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
      hide BV. hide SQB. hide BK.
      vat_open VAT2.
      (* beqz a0 (not taken: q > 0) *)
      zstep. brF_f K. clear K.
      (* the UBSan check (+ 0x24, + 0x28): and a1,a0,7 ; bnez a1 -> unimp : q is 8-aligned *)
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 q) by lia. brF_f K. clear K.
      (* add a1,a0,64 ; srl ; add ; lbu shadow(q + 64) ; bnez *)
      zstep. zstep. zstep. vsh q 64 SQ ESQ. shz_rd SZQ 8. zstep. zstep. if_false.
      (* auipc ; lbu fa_ready ; auipc ; add ; neg ; and ; add a1,a0,72 ; sd zalloc_hook,64(a0) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
      (* srl ; add ; lbu shadow(q + 72) ; bnez *)
      (* the shadow fact as the store left it: found at the current memory by its type *)
      zstep. zstep. vsh q 72 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegs mx SQ _ |- _ => shz_rd H 9 end
      end.
      zstep. zstep. if_false.
      (* neg ; auipc ; add ; and ; add a1,a0,80 ; sd zfree_hook,72(a0) *)
      zstep. zstep. zstep. zstep. zstep. unhide BV. unhide SQB. zstep. hide BV. hide SQB.
      (* srl ; add ; lbu shadow(q + 80) ; bnez ; sd zero,0(a1) *)
      zstep. zstep. vsh q 80 SQ ESQ.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : u8ro psegs mx SQ _ |- _ => shz_rd H 10 end
      end.
      zstep. zstep. if_false.
      unhide BV. unhide SQB. zstep. hide BV. hide SQB.
      (* ld ra ; ld s0 ; add sp,16 ; ret *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : rw_cells psegs mx (sp + -16) _ |- _ => rename H into FR3 end;
        lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      unhide BV. unhide SQB. unhide BK. subst q.
      apply evtF_done. split; [exact LE|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.new_stream_postA. do 16 eexists.
      split; [reflexivity|].
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv _ ?mf /\ _ =>
        assert (HAf : AHEAPa L RNG' (psa_m s') (HB p A (16 + 112) :: LB) mf)
          by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG' (psa_m s') _ m2 mf
                        [(A + 16 + 64, A + 16 + 88)] HA2 MU2 WM2 _);
              constructor; [right; left; exists (HB p A (16 + 112)); split; [left; reflexivity| cbn; lia]| constructor])
      end.
      split; [assumption|]. split; [exact ST3|]. split; [exact SOE|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA2 HAf RT2)|].
      split.
      { unfold shz0, u8ro in SZV2 |- *. eapply bytes_at_munch; [exact SZV2| exact MU2|].
        intros i Hi. cbn [outside]. split; [|exact I]. rewrite repeat_length in Hi.
        (* V's shadow lies in the shadow band [0x7fff8000, 0x10007fff8000); the block lies below or above it *)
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
      { apply (proj2 (Startup_kit.rw_cells_app psegs _ A
                        [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + 112))]
                        [CB 64 (repeat (Z_to_bv 8 0) 64);
                         C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook);
                         C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook);
                         C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)])).
        split; [assumption|].
        cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption. }
      split; [vat_close; assumption|].
      split; [exact RA| exact RAS].
    - (* refused: a0 = 0, the epilogue *)
      destruct RR as (LBIG & -> & EA & -> & HA2 & VAT2). subst a0.
      zstep. brF_t K. clear K.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : stk psegs mx lo _ |- _ => rename H into ST3 end
      end.
      zstep. zstep. release_frame FR2 ST3 sp. zstep. zstep.
      apply evtF_done. split; [exact LE|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamF.new_stream_postA. do 16 eexists.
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
