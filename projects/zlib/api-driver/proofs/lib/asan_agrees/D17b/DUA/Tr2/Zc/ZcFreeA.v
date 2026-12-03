(* reloc14 4bf7fe5499bdc2a47a046c1b7a75b7ee *)
(*         (ZC on ASan, items 2 / 5's free site;           item 2): [ade_zcfreeA], ONE free through the zc hook, the
   twin of             's ZdEndA1.ade_hfreeA at HKA_ZC: from zcfree's entry (a0 = opaque, a1 = the block's own address:
   zlib's zcfree has no header, HKA_ZC's hdr is 0; ra = the call's ra) to the caller's ra. zcfree is `mv a0,a1 ; j free`
   (its 8 bytes), then the heap interface's AI_free, implementing [replayD (ZF b :: rest)] up to [replayD rest] at the
   table without b. The unwinder stops at once when s0 lies below sp (the caller's z_stream), so free records the trace
   [AFREE_PC; ra]. NEW.
   Release path (          ,               ): the continuation takes afree_post's AFpZone.fpk. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AImg AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.

(** zlib's zcfree ([a1115], 8 bytes) *)
Definition A_ZCFREE : Z := AddrA.f_zcfree.

Section ZcFree.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  Lemma ade_zcfreeA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (b : N) (blk : ablk3) (rest : list zev)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa L RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - AFREE_STACK -> sp mod 16 = 0 ->
    sp + 16 < al_top L ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> bv_unsigned s0 <= sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
    rng RNG lo (al_top L - lo) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa L RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) sp m m' ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (ab3_addr blk))
               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_ZCFREE) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo b blk rest Q HA LR BM MI ST LOA LOS SP16 STOP U2 S0L RA4 RAN FSTK K.
    destruct blk as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
    pose proof (bmapA_lookup _ _ _ _ LR BM) as LK. cbn [fst snd] in LK.
    assert (INB : In (to_ablock (p, A, n)) (map to_ablock (LO ++ LBL) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ BM). }
    unfold to_ablock in INB. cbn [fst snd] in INB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INB) as (BN & BR & _).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (A0 : AddrA.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold AFREE_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as NDH.
    pose proof (lb_remove_lremA _ _ _ _ LO FK LR BM NDH) as ELB. cbn [fst] in ELB.
    (* the model: getD ; the lookup ; free p ; drop b ; the rest *)
    cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_getD. rewrite LK.
    (* zcfree: mv a0,a1 ; j free *)
    apply A_zallocA.implMDA_prefix.
    unfold A_ZCFREE.
    zstep. zstep.
    apply evtF_done.
    eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                      ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (psa_m st)
                      (map to_ablock (LO ++ LBL) ++ FK) p lo m (psa_m s') RNG' ms')).
    - apply A_hookF.implMDA_afree.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_free AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st)
                  (map to_ablock (LO ++ LBL) ++ FK) p A n lo []);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
        all: first [ exact HA | exact INB | exact MI | exact ST
                   | (apply aunw_lowA; rewrite ?unsigned_lit by lia; first [exact U2| exact FSTK| lia])
                   | exact RA4 | exact RAN | reflexivity | (f_equal; lia) | lia
                   | (eapply rng_sub; [exact FSTK| lia| lia]) ].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - intros [] s' RNG' ms' [SOE PO].
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST2 & HPR & HA2).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs) in *.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2.
      rewrite unsigned_lit in HPR, ST2 by lia.
      rewrite ELB in HA2, HPR.
      apply implMDA_modify_then.
      eapply K; [exact LE| exact HA2| exact SOE| exact MI2| exact ST2| exact HPR].
  Qed.
End ZcFree.
