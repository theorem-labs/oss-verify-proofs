(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeListSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import ZdEndStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation hb_ids := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.hb_ids.
#[local] Abbreviation lb_remove := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK.

 
 
 
Lemma ek_sd_alloc_n_self : forall (d : DS) X, sd_alloc_n (sd_blocks d X) (d_alloc_n d) = sd_blocks d X.
Proof. intros [] X; reflexivity. Qed.

Section EKit.
  Context {rc : runConstT}.

  Lemma ek_bindD : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  Lemma ek_getD : forall {A} RNG (f : DS -> MDA A) (d : DS) s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma ek_retD : forall {A} RNG (a : A) (d : DS) s Q ms,
    evtF psegsAS RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.

  Lemma ek_modify_ret : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    evtF psegsAS RNG (Q (b, f d) s RNG) ms ->
    implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma ek_liftP_bind : forall {A B} RNG (ma : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) (f : A -> MDA B)
      (d : DS) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.
End EKit.

 
 
 

 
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

 
Lemma lb_remove_lremA : forall bl LBL b blk (LO : list ablk3) (FK : list ablock),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk -> List.NoDup (hb_ids (map to_ablock (LO ++ LBL) ++ FK)) ->
  lb_remove (fst (fst blk)) (map to_ablock (LO ++ LBL) ++ FK) = map to_ablock (LO ++ lremA b bl LBL) ++ FK.
Proof.
  intros bl LBL b blk LO FK Hr H ND.
  destruct (lremA_split bl LBL b blk Hr H) as (L1 & L2 & E1 & E2). rewrite E2. subst LBL.
  destruct blk as [[p A] t]. cbn [fst].
  rewrite app_assoc in ND |- *. rewrite app_assoc.
  exact (GzFreeListSA.lb_remove_midS p (LO ++ L1) L2 A t FK ND).
Qed.

 
Lemma lbl_relA_remove : forall b bl LBL, lbl_relA bl LBL -> lbl_relA (blk_remove b bl) (lremA b bl LBL).
Proof. intros. apply LibRepAP.lbl_relA_rem. assumption. Qed.

Lemma NoDup_blk_remove : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (blk_remove b bl)).
Proof. intros b bl ND. rewrite <- LibRepAP.bremA_remove. apply LibRepAP.NoDup_bremA. exact ND. Qed.

 
 
 
Section Kit.
  Context {rc : runConstT}.

   
  Lemma implMDA_modify_then : forall {B} RNG (f : DS -> DS) (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt (f d)) s Q ms -> implMDA RNG (bindD (DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B RNG f X d s Q ms H. unfold bindD, DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

   
  Lemma aunw_lowA : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp + 16 < al_top L ->
    In [PC; bv_unsigned ra] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 R. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw.
    left. split; [exact Hsp|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop; lia|].
    split; [cbn; lia|]. split; [exact U2| exact R].
  Qed.
End Kit.

 
 
 
Section HFree.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).

  Lemma ade_hfreeA : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (b : N) (blk : ablk3) (rest : list zev)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa L RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegsAS m -> stk psegsAS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - AFREE_STACK -> sp mod 16 = 0 ->
    sp + 16 < al_top L ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> bv_unsigned s0 <= sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
    rng RNG lo (al_top L - lo) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk L RNG RNG' ->    
       AHEAPa L RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aheap_pres CI
         (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) sp m m' ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (ab3_addr blk + HOOK_HDR_A))
               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_FA_ZFREE) fc None m (seg_rom psegsAS)).
  Proof.
    intros L RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo b blk rest Q HA LR BM MI ST LOA LOS SP16 STOP U2 S0L RA4 RAN FSTK K.
    destruct blk as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
    pose proof (bmapA_lookup _ _ _ _ LR BM) as LK. cbn [fst snd] in LK.
    assert (INB : In (to_ablock (p, A, n)) (map to_ablock (LO ++ LBL) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ BM). }
    unfold to_ablock in INB. cbn [fst snd] in INB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA INB) as (BN & BR & _).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.

  assert (A0 : AddrAS.img_hi <= A) by (destruct BK as [[B1 _]|[B1 _]]; lia).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold AFREE_STACK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA) as NDH.
    pose proof (lb_remove_lremA _ _ _ _ LO FK LR BM NDH) as ELB. cbn [fst] in ELB.
     
    cbn [ZHooksD.replayD]. apply ek_getD. rewrite LK.
     
    apply A_zallocA.implMDA_prefix.
    unfold A_FA_ZFREE, HOOK_HDR_A.
    zstep. brF_f Br. clear Br. zstep. zstep.
    apply evtF_done.
    eapply (ek_liftP_bind RNG (afreeD p) _ d st
              (fun (u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.afree_post CI AHEAPa L RNG
                      ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (psa_m st)
                      (map to_ablock (LO ++ LBL) ++ FK) p lo m (psa_m s') RNG' ms')).
    - apply A_hookF.implMDA_afree.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
      + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_free AI L RNG
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m st)
                  (map to_ablock (LO ++ LBL) ++ FK) p A n lo []);
          rewrite ?unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK.
        all: first [ exact HA | exact INB | exact MI | exact ST
                   | (apply aunw_lowA; rewrite ?unsigned_lit by lia; first [exact U2| exact FSTK| lia])
                   | exact RA4 | exact RAN | reflexivity | (f_equal; lia) | lia
                   | (eapply rng_sub; [exact FSTK| lia| lia]) ].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - intros [] s' RNG' ms' [SOE PO].
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST2 & HPR & HA2).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs) with (seg_rom psegsAS) in *.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in MI2, ST2.
      rewrite unsigned_lit in HPR, ST2 by lia.
      rewrite ELB in HA2, HPR.
      apply implMDA_modify_then.
      eapply K; [exact LE| exact HA2| exact SOE| exact MI2| exact ST2| exact HPR].
  Qed.
End HFree.
