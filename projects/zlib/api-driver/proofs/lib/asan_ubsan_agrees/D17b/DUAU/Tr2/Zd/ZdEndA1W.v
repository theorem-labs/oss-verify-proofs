(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* the WALK part of the both twin of                  under the split by name: [ade_hfreeA], re-walked on the both image's fa_zfree_hook (listing l.92792-     : nine instructions, seven on the path to free). From       's converted text          (its split), taken over by           's seat B; the non-walk part is ZdEndA1.v. SECOND TEXT OF IT (       's        as backup ruler,                  ,              concurring): [ade_hfreeA]'s frame-pointer premise is widened from [bv_unsigned s0 <= sp] to [bv_unsigned s0 <= sp \/ al_top L - 16 <= bv_unsigned s0]: the unwinder stops at once in either case (ABase.uc_stop), and a caller may enter the hook with s0 at or above the stack's top less 16 (the        names the both inflateReset, entered with s0 = -2; that site is not read by seat B). One premise; in the proof the unwinder step, and one closing step for the heap interface's other frame-pointer premise [s0 <> sp + 8] (from AI_layout's [al_top L mod 4096 = 0] and [sp mod 16 = 0]); the rest is the first text's. *)
(*              (ASan deflate, deflateEnd's kill, part 1,           ): the kit of the deflateEnd walk in implMDA form.
   - the model: deflateEnd on a legal state logs its frees (deflateEnd_runA), replayed in issue order (de_freesA);
   - the block bookkeeping: a free removes the block the D-state's table names from the heap list
     (lb_remove_lremA, over the arm statements' list shape [map to_ablock (LO ++ LBL) ++ FK]);
   - [ade_hfreeA]: ONE free, from fa_zfree_hook's entry (a0 = opaque, a1 = the block's address + 32, ra = the
     call's ra) to the caller's ra: the hook's path to free (on the both image seven instructions: beqz a1; li a0,32;
     beq a1,a0 -> unimp; li a0,31; bgeu a0,a1 -> unimp; addi a0,a1,-32; j free) and the heap interface's AI_free, implementing [replayD (ZF b :: rest)] up to [replayD rest] at the table without b. The
     unwinder stops at once (s0 = strm + 56 lies below sp, in the heap), so free records the trace [AFREE_PC; ra]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation hb_ids := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids.
#[local] Abbreviation lb_remove := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
(* b5: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1.


(* ===================================================================== *)
(** ** One free through the zfree hook                                    *)
(* ===================================================================== *)
Section HFree.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  Lemma ade_hfreeA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
      (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (b : N) (blk : ablk3) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
      (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL b = Some blk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo <= sp - AFREE_STACK -> sp mod 16 = 0 ->
    sp + 16 < al_top L ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> (bv_unsigned s0 <= sp \/ al_top L - 16 <= bv_unsigned s0) -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (al_top L - lo) ->
    (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa L RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) sp m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF b :: rest) d) st Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A))
               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo b blk rest Q HA LR BM MI ST LOA LOS SP16 STOP U2 S0L RA4 RAN FSTK K.
    destruct blk as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
    pose proof (bmapA_lookup _ _ _ _ LR BM) as LK. cbn [fst snd] in LK.
    assert (INB : In (to_ablock (p, A, n)) (map to_ablock (LO ++ LBL) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ BM). }
    unfold to_ablock in INB. cbn [fst snd] in INB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INB) as (BN & BR & _).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (A0 : AddrAU.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).   (*           C5 AU port (   ): the 11-15 image end (a decimal literal) is AddrAU.img_hi (= ABase.AIMG_HI on AU); proof only *)
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & TOPM & TOP47 & _ & _ & _ & _ & _).
    unfold AFREE_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as NDH.
    pose proof (lb_remove_lremA _ _ _ _ LO FK LR BM NDH) as ELB. cbn [fst] in ELB.
    (* the model: getD ; the lookup ; free p ; drop b ; the rest *)
    cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_getD. rewrite LK.
    (* the hook: beqz a1 (A + 32 > 0) ; BOTH: li a0,32 ; beq a1,a0 -> unimp ; li a0,31 ; bgeu a0,a1 -> unimp (the
       payload's address is above 32: the block is above the image) ; addi a0,a1,-32 ; j free: the steps of the laid
       A_hookFW.zfree_hookA_ok on the same nine instructions *)
    apply A_zallocA.implMDA_prefix.
    unfold A_FA_ZFREE, HOOK_HDR_A.
    zstep. brF_f Br. clear Br.
    zstep. zstep. brF_f Br. clear Br.
    zstep. zstep. brF_f Br. clear Br.
    zstep. zstep.
    apply evtF_done.
    eapply (A_zallocA.implMDA_liftP_bind RNG (afreeD p) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                      ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (psa_m st)
                      (map to_ablock (LO ++ LBL) ++ FK) p lo m (psa_m s') RNG' ms')).
    - apply A_hookF.implMDA_afree.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_free AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st)
                  (map to_ablock (LO ++ LBL) ++ FK) p A n lo []);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
        all: first [ exact HA | exact INB | exact MI | exact ST
                   | (progress unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw; left;
                      rewrite ?unsigned_lit by lia; split; [lia|];
                      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; lia|];
                      split; [cbn; lia|]; split; [exact U2| exact FSTK])
                   | exact RA4 | exact RAN | reflexivity | (f_equal; lia) | lia
                   | (eapply rng_sub; [exact FSTK| lia| lia])
                   | (* the interface's [s0 <> sp + 8] when s0 is at or above the top less 16: the top is a multiple
                        of 4096 (AI_layout) and sp one of 16, so the top less 16 is at least sp + 16 *)
                     (clear - S0L STOP SP16 TOPM; Z.div_mod_to_equations; lia) ].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - intros [] s' RNG' ms' [SOE PO].
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST2 & HPR & HA2).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs) in *.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2.
      rewrite unsigned_lit in HPR, ST2 by lia.
      rewrite ELB in HA2, HPR.
      apply implMDA_modify_then.
      eapply K; [exact LE| exact HA2| exact SOE| exact MI2| exact ST2| exact HPR].
  Qed.
End HFree.
