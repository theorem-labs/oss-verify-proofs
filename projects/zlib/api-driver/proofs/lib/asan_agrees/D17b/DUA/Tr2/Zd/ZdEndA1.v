(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zd/ZdEndA1.v (       , md5                                 ) by           's               (no change) +              (20 paths, 28 qualified names); one hand row (   ): the image top written as the decimal         -> AddrA.img_hi; claim                   Imports Zi/A_hookF (mine) and Sp/ASpKitE0 (            ). *)
(*              (ASan deflate, deflateEnd's kill, part 1,           ): the kit of the deflateEnd walk in implMDA form.
   - the model: deflateEnd on a legal state logs its frees (deflateEnd_runA), replayed in issue order (de_freesA);
   - the block bookkeeping: a free removes the block the D-state's table names from the heap list
     (lb_remove_lremA, over the arm statements' list shape [map to_ablock (LO ++ LBL) ++ FK]);
   - [ade_hfreeA]: ONE free, from fa_zfree_hook's entry (a0 = opaque, a1 = the block's address + 32, ra = the
     call's ra) to the caller's ra: the hook's three instructions (beqz; addi a0,a1,-32; j free) and the heap
     interface's AI_free, implementing [replayD (ZF b :: rest)] up to [replayD rest] at the table without b. The
     unwinder stops at once (s0 = strm + 56 lies below sp, in the heap), so free records the trace [AFREE_PC; ra]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLogFacts.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation hb_ids := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids.
#[local] Abbreviation lb_remove := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.lb_remove.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.

(* ===================================================================== *)
(** ** The model                                                          *)
(* ===================================================================== *)
(** the ids deflateEnd frees, in issue order (the replay's) *)
Definition de_freesA (ds : deflate_state) : list N :=
  oblkA (ds_pending_buf_blk ds) ++ oblkA (ds_head_blk ds) ++ oblkA (ds_prev_blk ds) ++ oblkA (ds_window_blk ds)
  ++ [ds_self_blk ds].

(** deflateEnd on a legal state: the frees (newest first) and its rc; the tick untouched (U's deflateEnd_run) *)
Lemma deflateEnd_runA : forall (req garb : Z -> Z -> Z) ds zc (g : zghost), Deflate.deflateStateCheck ds = false ->
  Deflate.deflateEnd_m (hooksD req garb) ds zc g
  = Prog.MRet (zret0 (zc_strm zc) (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK),
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.dend_frees ds ++ zg_log g)).
Proof.
  intros req garb ds zc g C. unfold Deflate.deflateEnd_m. rewrite C.
  unfold Deflate.deflateEnd_core, Deflate.try_free, ZLogFacts.dend_frees, ZLogFacts.ofree.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma rev_dend_freesA : forall ds, rev (ZLogFacts.dend_frees ds) = map ZF (de_freesA ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, de_freesA, ZLogFacts.ofree, oblkA.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

(* ===================================================================== *)
(** ** The block bookkeeping                                              *)
(* ===================================================================== *)
(** the table's entry for b and the library list's block at the same position *)
Lemma bmapA_lookup : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  blk_lookup b bl = Some (fst (fst blk), ab3_size blk).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (E1 & E2 & Hr). destruct (i =? b)%N; [injection H as <-; rewrite E1, E2; reflexivity|].
  exact (IH LBL b blk Hr H).
Qed.

Lemma lremA_split : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  exists L1 L2, LBL = L1 ++ blk :: L2 /\ lremA b bl LBL = L1 ++ L2.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (_ & _ & Hr). destruct (i =? b)%N.
  - injection H as <-. exists [], LBL. split; reflexivity.
  - destruct (IH LBL b blk Hr H) as (L1 & L2 & E1 & E2). exists (blk0 :: L1), L2. rewrite E2, E1. split; reflexivity.
Qed.

(** freeing the block the table names: the heap list loses exactly that block *)
Lemma lb_remove_lremA : forall bl LBL b blk (LO : list ablk3) (FK : list ablock),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk -> List.NoDup (hb_ids (map to_ablock (LO ++ LBL) ++ FK)) ->
  lb_remove (fst (fst blk)) (map to_ablock (LO ++ LBL) ++ FK) = map to_ablock (LO ++ lremA b bl LBL) ++ FK.
Proof.
  intros bl LBL b blk LO FK Hr H ND.
  destruct (lremA_split bl LBL b blk Hr H) as (L1 & L2 & E1 & E2). rewrite E2. subst LBL.
  destruct blk as [[p A] t]. cbn [fst].
  rewrite app_assoc in ND |- *. rewrite app_assoc.
  exact (ASpKitE0.lb_remove_midA p (LO ++ L1) L2 A t FK ND).
Qed.

(** the table after one replayed free: still a relation, still NoDup, the other ids' blocks unchanged *)
Lemma lbl_relA_remove : forall b bl LBL, lbl_relA bl LBL -> lbl_relA (blk_remove b bl) (lremA b bl LBL).
Proof. intros. apply LibRepAP.lbl_relA_rem. assumption. Qed.

Lemma NoDup_blk_remove : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (blk_remove b bl)).
Proof. intros b bl ND. rewrite <- LibRepAP.bremA_remove. apply LibRepAP.NoDup_bremA. exact ND. Qed.

(* ===================================================================== *)
(** ** The monad                                                          *)
(* ===================================================================== *)
Section Kit.
  Context {rc : runConstT}.

  (** [modify f ;;; X] at d is X at f d *)
  Lemma implMDA_modify_then : forall {B} RNG (f : DS -> DS) (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt (f d)) s Q ms -> implMDA RNG (bindD (DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B RNG f X d s Q ms H. unfold bindD, DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** the unwinder at a free whose frame pointer lies below sp, with sp + 16 below the stack's top: it stops at once *)
  Lemma aunw_lowA : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp + 16 < al_top L ->
    In [PC; bv_unsigned ra] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 R. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw.
    left. split; [exact Hsp|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop; lia|].
    split; [cbn; lia|]. split; [exact U2| exact R].
  Qed.
End Kit.

(* ===================================================================== *)
(** ** One free through the zfree hook                                    *)
(* ===================================================================== *)
Section HFree.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  Lemma ade_hfreeA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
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
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))
               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_FA_ZFREE) fc None m (seg_rom psegs)).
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
    (* r2 (          ,    ): the 11-15 text wrote its image top as the decimal        ; r2's is AddrA.img_hi *)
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
    (* the hook: beqz a1 (A + 32 > 0) ; addi a0,a1,-32 ; j free *)
    apply A_zallocA.implMDA_prefix.
    unfold A_FA_ZFREE, HOOK_HDR_A.
    zstep. brF_f Br. clear Br. zstep. zstep.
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
End HFree.
