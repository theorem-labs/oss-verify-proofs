(*                        (                        ,                   ; AU r2 pin         ): D17b/DUAU/Tr2/Sp/A_refileIF.v
   =            's               (                        ) of the placed ASan r2                              (           
   a0293d2d,                     ; 0 replay lines), the proof of the AU D17b/DUAU/Tr2/Sp/A_refileIS.refile_infFA_stmt.
   Two Section-hypothesis rows respelled to the AU forms of the placed AU                 (and AU               l.409-410),
   whose minvc_close_killA they feed: ACI_BUFH's bound = addr! (AddrAU.d_stdin__buf + 0x20); ACI_RSEG's range =
   [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (relabel_au REVIEW-RSEG). Its import Sp/A_shrinkA is relabelled the same way
   (same claim). Same names and statements otherwise.
   ASan r2 history (           ):           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Sp/A_refileIF.v. *)
(* reloc14 ed5101fd33cc83e4846b4d5bf4414a47 *)
(*         (ASan refile_inf (F), the proof of        's A_refileIS.refile_infFA_stmt; r0           ,          ):
   RE-FILING A K_INF SLOT after an in-place inflate-family call that FREES some of its blocks (inflateReset2's window),
   the (F) twin of A_refileIA.refile_infSA:
   - [refile_agreeIFA]: refile_agreeIA with the call's frame rule and post over the heap's list AFTER the call; every
     surviving block ([survA]: the library arena's and the other slots') is in it;
   - [zt_slot_ok_refileIA]: as in A_refileIA;
   - the library at the new entry over the shrunk table by        's A_shrinkA.lu_shrinkA (LU_SHRINK_A);
   - the VM side: refile_infSA's at the unshrunk D-state, then ZKillPendA.dinv_blocksA / ZdKillA1's lemmas;
   - the opened invariant by             's ZdKillCloseA.minvc_close_killA (the list may shrink), with X cut to the
     addresses still clients after the call: an address of a freed block that is still a client lies in a block of
     the list after the call (the heap's blocks are disjoint and above the image and the shadow band). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA A_sitesA A_pendGA LibRepAP A_refileS A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_shrinkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdKillCloseA ZdKillA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** two ids the block map sends to the same block are the same id (the library's blocks are distinct) *)
Lemma bmapA_injA : forall bl LBL b1 b2 (x : ablk3), List.NoDup LBL -> bmapA bl LBL b1 = Some x -> bmapA bl LBL b2 = Some x ->
  b1 = b2.
Proof.
  induction bl as [|[b' pr] bl IH]; intros [|blk LBL] b1 b2 x ND E1 E2; cbn in E1, E2; try discriminate.
  inversion ND as [|? ? NI ND']; subst.
  destruct (N.eqb_spec b' b1) as [<-|N1]; destruct (N.eqb_spec b' b2) as [<-|N2].
  - reflexivity.
  - injection E1 as <-. exfalso. apply NI. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In. exact E2.
  - injection E2 as <-. exfalso. apply NI. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In. exact E1.
  - eapply IH; eassumption.
Qed.

Lemma to_ablock_injA : forall (b1 b2 : ablk3), to_ablock b1 = to_ablock b2 -> b1 = b2.
Proof. intros [[p1 A1] n1] [[p2 A2] n2] E. cbn in E. injection E as E1 E2 E3. subst. reflexivity. Qed.

(** a payload-arena block is an arena block (       's A_pendCloseA.pay_arena_In, restated so this file needs no
    unlaid row) *)
Lemma pay_arena_InA : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold A_hsiteS.pay_arenaA in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.


Section RefileIA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  (** what an in-place call on slot [i]'s stream leaves of the library: every address the representation reads
      outside the slot's own footprint is kept (U's AG in A_refile.refile_def_n) *)
  (** the blocks the call keeps: the library arena's and every other slot's state blocks *)
  Definition survA (d : DS) (LA LBL : list ablk3) (i : nat) (b : ablk3) : Prop :=
    In b LA \/ exists j b', (j < 16)%nat /\ j <> i /\ In b' (obj_blksA (h_p (nth j (d_h d) h_empty)))
                            /\ bmapA (d_blocks d) LBL b' = Some b.

  (** refile_agreeA when the call may free some of slot i's blocks: its frame rule and post are over the heap list
      after the call [LB'], which keeps every surviving block *)
  Lemma refile_agreeIFA : forall F RNG s LA LBL sp m m' (d : DS) ps HA L' RNG' st' LB' (i : nat) pv z st,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB' sp a ->
       ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' LB' m' -> (forall b, survA d LA LBL i b -> In (to_ablock b) LB') ->
    LIBX m d ps LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (i < 16)%nat -> h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st) -> nth i ps 0 = pv ->
    keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                          \/ (exists j, (j < 16)%nat /\ j <> i
                                        /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)).
  Proof.
    intros F RNG s LA LBL sp m m' d ps HA L' RNG' st' LB' i pv z st AOK HP SPL ZP HP' INC LX NDB HI EI EPV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    (* the blocks of LA ++ LBL: inside the heap's bounds; two different ones are apart *)
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2)) by (intros E; apply NE; apply to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    (* LA's blocks and LBL's are distinct; LBL has no repeats *)
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (NDLBL : List.NoDup LBL)
      by (apply (NoDup_map_inv to_ablock); exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ NDL)).
    assert (NDS : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PERM| exact NDB]).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply pay_arena_InA; exact Hb).
    assert (PAL : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b LA)
      by (intros b Hb; apply pay_arena_InA; exact Hb).
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    (* slot i: its z_stream in a payload block of LA *)
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. destruct SRi as (_ & _ & SRi). rewrite EI in SRi.
    destruct SRi as ((bi & Hbi & Epi & Hni) & _). rewrite EPV in Epi.
    pose proof (BB bi (PAI bi Hbi)) as (BI0 & BIs & BI1).
    assert (OCCi : h_p (nth i (d_h d) h_empty) <> None) by (rewrite EI; discriminate).
    (* where the slot's footprint X lies *)
    assert (XW : forall a, A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                 (ab3_addr bi <= a < ab3_addr bi + ab3_size bi)
                 \/ exists b' blk', In b' (inf_blksA st) /\ bmapA (d_blocks d) LBL b' = Some blk' /\ In blk' LBL
                                    /\ ab3_addr blk' <= a < ab3_addr blk' + ab3_size blk').
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. unfold fp_strmA in Hs. lia.
      - right. exists b', blk'. split; [exact Hb'|]. split; [exact E'|]. split; [exact (LBLI _ _ E')| exact Hr']. }
    (* an address of a block of LA other than bi, or of LBL outside the slot's blocks, is not in X *)
    assert (NXA : forall b a, In b LA -> b <> bi -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a).
    { intros b a Hb NE Ha Xa. destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr)].
      - destruct (DJ b bi (in_or_app _ _ _ (or_introl Hb)) (PAI bi Hbi) NE) as [D|D]; lia.
      - destruct (DJ b blk' (in_or_app _ _ _ (or_introl Hb)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' Hb IL)) as [D|D];
          lia. }
    (* the statics and ihdr: client image, below the heap *)
    assert (KST : forall a, 0 <= a < 2^64 -> statics_rngA a \/ ihdr_rangeA a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha0 Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrAU.d_dsl_alloc_armed <= a < (AddrAU.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [exact Ha0| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BI0.
      destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
      pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> survA d LA LBL i b -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Hs Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INC _ Hs) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* a client block of the list after the call *)
    assert (CLB : forall b a, survA d LA LBL i b -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB' sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INC _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    intros a Ha0 [HST|[HT|(j & Hj & NEj & HS)]].
    - exact (KST a Ha0 (or_introl HST)).
    - destruct (TFP m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a Ha0 (or_intror Hi))|].
      assert (HbL : In b LA) by (apply In_lib_arenaA; exact Hb).
      apply ZP; [exact Ha0| exact (CLB b a (or_introl HbL) Hr)|].
      intros Xa. destruct (XW a Xa) as [_|(b' & blk' & Hb' & E' & IL & Hr')].
      + unfold A_refileS.strm_XA in Xa. destruct Xa as [Hs|(b' & blk' & Hb' & E' & Hr')].
        * apply (SAP i a HI); [rewrite EI; reflexivity| rewrite EPV; exact Hs| exact HT].
        * destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (LBI _ _ E') (LALBL b blk' HbL (LBLI _ _ E'))) as [D|D];
            lia.
      + destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' HbL IL))
          as [D|D]; lia.
    - (* another slot's footprint *)
      assert (OCCj : h_p (nth j (d_h d) h_empty) <> None).
      { intros E. unfold slot_fpA in HS. rewrite E in HS. exact HS. }
      pose proof (SWA i j HI Hj (not_eq_sym NEj) OCCi OCCj) as NPV. rewrite EPV in NPV.
      pose proof (SLOTS j Hj) as SRj. unfold slot_repA in SRj. destruct SRj as (_ & _ & SRj). unfold slot_fpA in HS.
      (* the payload block of slot j is not bi *)
      assert (PBJ : forall bj, In bj (A_hsiteS.pay_arenaA LA) -> nth j ps 0 = ab3_addr bj + 16 -> bj <> bi).
      { intros bj Hbj Ej ->. apply NPV. rewrite Ej, Epi. reflexivity. }
      (* a slot-j state block: not one of slot i's *)
      assert (SBJ : forall bj blkj a1, In bj (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL bj = Some blkj -> ab3_addr blkj <= a1 < ab3_addr blkj + ab3_size blkj ->
                    ~ A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a1).
      { intros bj blkj a1 Hbj Ej Ha Xa. pose proof (LBLI _ _ Ej) as ILj.
        destruct (XW a1 Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr')].
        - destruct (DJ bi blkj (PAI bi Hbi) (in_or_app _ _ _ (or_intror ILj)) (LALBL bi blkj (PAL bi Hbi) ILj)) as [D|D];
            lia.
        - destruct (ablk3_eq_dec blk' blkj) as [->|NE].
          + pose proof (bmapA_injA _ _ _ _ _ NDLBL E' Ej) as ->.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.slots_disjointA (d_h d) i j bj NDS (not_eq_sym NEj)
                     ltac:(rewrite HL16; exact HI) ltac:(rewrite HL16; exact Hj)); [rewrite EI; exact Hb'| exact Hbj].
          + destruct (DJ blk' blkj (in_or_app _ _ _ (or_intror IL)) (in_or_app _ _ _ (or_intror ILj)) NE) as [D|D]; lia. }
      assert (SVJ : forall b0 blk0, In b0 (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL b0 = Some blk0 -> survA d LA LBL i blk0)
        by (intros b0 blk0 H0 E0; right; exists j, b0; auto).
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj]|] eqn:EJ; try contradiction.
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (or_introl (PAL bj Hbj)) ltac:(lia))|].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (or_introl (PAL bj Hbj)) ltac:(lia))|].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (or_introl (PAL bj Hbj)) ltac:(lia))|].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (SVJ b' blk' ltac:(cbn [obj_blksA]; exact Hb') E') Hr')|].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) (or_introl (PAL bj Hbj)) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') (SVJ b' blk' ltac:(cbn [obj_blksA]; exact Hb') E') Hr').
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (or_introl (PAL bj Hbj)) ltac:(lia))|].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (SVJ b' blk' ltac:(cbn [obj_blksA]; exact Hb') E') Hr')|].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) (or_introl (PAL bj Hbj)) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') (SVJ b' blk' ltac:(cbn [obj_blksA]; exact Hb') E') Hr').
  Qed.

  (** the arm-level preservation over V's window from a call's frame rule whose write set X lies in heap blocks of
      LA ++ LBL (pc-inflate's PRI5 in A_wisiteA, for a call in place) *)
  Lemma presFA_refileIFA : forall F RNG s LA LBL LBL' sp m m' L' RNG' st' (X : Z -> Prop),
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' (LBa F LA LBL') m' ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL LBL' sp m m' L' RNG' st' X AOK HP SPL SPS ZP HP' XIN.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XB : forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                   /\ ab3_addr b + ab3_size b <= ATOP
                   /\ In (to_ablock b) (LBa F LA LBL)).
    { intros a Xa. destruct (XIN a Xa) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror Hb))) as (BK & _ & BT).
      split; [exact BK|]. split; [exact BT|]. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    (* a block of the callers' list or a fake frame is not one of LA ++ LBL *)
    assert (NLB : forall bq b, In bq (ac_lb F) -> In b (LA ++ LBL) -> to_ablock bq <> to_ablock b).
    { intros bq b Hq Hb. pose proof ND as ND2. unfold LBa in ND2. rewrite map_app, <- app_assoc in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact Hq|].
      apply in_or_app; left. apply in_map. exact Hb. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b (LA ++ LBL) -> bq <> to_ablock b).
    { intros bq b Hq Hb E. pose proof ND as ND2. unfold LBa in ND2.
      apply (nodup_app_neq _ _ (to_ablock b) bq ND2); [apply in_map; apply in_or_app; right; exact Hb| exact Hq| symmetry; exact E]. }
    (* X is not in the shadow band *)
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa. destruct (XB _ Xa) as (b & Hb & Hr & BK & BT & _).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    intros a Ha HC. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XB a Xa) as (b & _ & Hr & _ & BT & _). lia.
    - apply ZP; [exact Ha| |].
      + right; right; left. exists (to_ablock bq). split.
        * apply in_or_app; left; apply in_map. apply in_or_app; left; exact Hb.
        * destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      + intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
        assert (INq : In (to_ablock bq) (LBa F LA LBL))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                    (NLB bq b Hb Hb')) as [D|D];
          destruct bq as [[pb Ab] kb]; destruct b as [[pb' Ab'] kb'];
          unfold ab3_addr, ab3_size in Hr, Hr'; cbn [fst snd] in Hr, Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      assert (INq : In bq (LBa F LA LBL)) by (apply in_or_app; right; exact Hb).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                  (NFK bq b Hb Hb')) as [D|D];
        destruct b as [[pb' Ab'] kb']; unfold ab3_addr, ab3_size in Hr'; cbn [fst snd] in Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; left; exact Hi|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      destruct Hi as (iv & Hiv & Hri).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in B0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI, B0. lia.
    - destruct Ha' as [X1|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| |].
        * right; right; right. exists a'.
          split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
        * apply XNS. lia.
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP
                      (in_or_app _ _ _ (or_intror Hb)) HP' (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & BB). cbn in B0, BB.
          apply ZP; [| |].
          -- unfold shadow_of, SHB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
             rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          -- right; right; right. exists a'.
             split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
             symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of.
          -- apply XNS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia.
  Qed.

  (** the table invariant's facts for an inflate slot re-filed with CAR kept and its header id kept or cleared *)
  Lemma zt_slot_ok_refileIA : forall (d : DS) e z st z' st' hn, ZtInvU.ztinv d -> In e (d_h d) ->
    h_p e = Some (ZO_inf z st) -> (LibRepA.CARS st -> LibRepA.CARS st') ->
    (is_head st' = 0 \/ is_head st' = is_head st) ->
    zt_slot_okA (d_t d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}.
  Proof.
    intros d e z st z' st' hn H Hin Hp HC HH.
    pose proof H as (_ & _ & _ & _ & _ & IF & _ & (_ & RI) & IC & _).
    unfold zt_slot_okA. cbn [h_p]. split; [| exact (HC (IC e z st Hin Hp))].
    destruct HH as [H0|E]; [left; exact H0|]. rewrite E.
    destruct (Z.eq_dec (is_head st) 0) as [H0|H0]; [left; exact H0| right].
    destruct (RI e z st Hin Hp) as [X|X]; [contradiction|]. split; [exact X| exact (IF e z st Hin Hp H0)].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** THE SITE                                                        *)
  (* ------------------------------------------------------------------ *)
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst), for LibRepAP.lu_sameA *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the VM's handle relation does not look into an inflate stream's state (hpA's form: only the payload word) *)
  Hypothesis HPI : forall z st z' st' pv, hp (Some (ZO_inf z st)) pv -> hp (Some (ZO_inf z' st')) pv.
  (** A_pendGA's laws, as there *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  Theorem refile_infFA : A_refileIS.refile_infFA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Proof.
    unfold A_refileIS.refile_infFA_stmt.
    intros F RNG RNG' d s s' m m' c LA LBL errv HA slot z z' st st' hn pv sp fr AOK MO LX DI SLT NTH PWS SPL SPS FPLE ZP
           FRI HP' SOE AEF' MI' RT' ST' SR' EPERM ECAR EHD.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (NDS : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PERM| exact NDB]).
    (* the surviving blocks are in the heap's list after the call *)
    assert (SURV : forall b, survA d LA LBL i b -> In (to_ablock b) (LBa F LA (lremsA fr (d_blocks d) LBL))).
    { intros b [Hb|(j & b' & Hj & NEj & Hb' & E')].
      - apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact Hb.
      - apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right.
        assert (NF : ~ In b' fr).
        { intros HF. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.slots_disjointA (d_h d) j i b' NDS NEj
                              ltac:(rewrite HL16; exact Hj) ltac:(rewrite HL16; exact HI) Hb').
          rewrite EI. cbn [obj_blksA]. exact (FRI b' HF). }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_rems fr (d_blocks d) LBL b' NDB NF LRL).
        exact E'. }
    (* what the call keeps of the library (refile_agreeIFA) *)
    pose proof (refile_agreeIFA F RNG s LA LBL sp m m' d (pws c) HA (ac_L F) RNG' (psa_m s')
                  (LBa F LA (lremsA fr (d_blocks d) LBL)) i pv z st AOK HP SPL ZP HP' SURV LX NDB HI EI PWi) as AG.
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    (* the library at the new entry over the shrunk table (LU_SHRINK_A) *)
    set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}).
    assert (LX' : librepAx srep_defA srep_infA trepA tfpA m'
                    (sd_blocks (sd_h d (set_nth i (d_h d) eN)) (bremsA fr (d_blocks d))) (set_nth i (pws c) pv)
                    LA (lremsA fr (d_blocks d) LBL) HA).
    { apply (A_shrinkA.lu_shrinkA srep_defA srep_infA trepA tfpA REPL m m' d (pws c) LA LBL HA i eN pv fr LX HI NDB).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. exact EPERM.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - apply (zt_slot_ok_refileIA d (nth i (d_h d) h_empty) z st z' st' hn ZTI); [| exact EI| exact ECAR| exact EHD].
        apply nth_In. rewrite HL16. exact HI.
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    set (d1 := sd_blocks d (bremsA fr (d_blocks d))).
    assert (EDN : sd_blocks (sd_h d (set_nth i (d_h d) eN)) (bremsA fr (d_blocks d)) = A_refileIS.refile_iA d1 slot z' st' hn)
      by (unfold A_refileIS.refile_iA, eN, d1, i; rewrite set_nthN_set_nth; destruct d; reflexivity).
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EDN, EPS in LX'.
    set (dV := A_refileIS.refile_iA d1 slot z' st' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    (* the VM side: the re-filed D-state before the table shrinks (as refile_infSA), then the shrink *)
    set (dS := A_refileIS.refile_iA d slot z' st' hn).
    assert (ECOMM : dV = sd_blocks dS (bremsA fr (d_blocks d)))
      by (unfold dV, dS, d1, A_refileIS.refile_iA; destruct d; reflexivity).
    assert (DIVS : dinv dS).
    { unfold dS, A_refileIS.refile_iA.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_INF; lia| exact HNR]. }
    assert (RELS : vm_rel hp (ac_pay F) (ac_cfg F) dS c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold dS, A_refileIS.refile_iA. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. fold i.
      assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
      assert (HR0 : h_rel hp (nth i (d_h d) h_empty) (nth i (mv_h c) hzero)) by (apply hs_rel_nth; [exact HSR| lia]).
      destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:EC.
      rewrite NTHi in HR0. cbn in HR0. destruct HR0 as (Ek & Hp & Pr & En).
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA (mv_h c) i (k, p, n))
        by (rewrite <- EC; apply nth_error_nth'; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.hs_rel_putA; [exact HSR| lia|].
      cbn. split; [exact Ek|]. split; [exact (HPI _ _ _ _ _ Hp)|]. split; [lia| exact En]. }
    assert (DIV : dinv dV).
    { rewrite ECOMM. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.dinv_blocksA; [exact DIVS|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillA1.ids_ok_bremsA. exact (di_ids _ DIVS). }
    assert (RELV : vm_rel hp (ac_pay F) (ac_cfg F) dV c)
      by (rewrite ECOMM; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillA1.vm_rel_sd_blocksA; exact RELS).
    (* where the call's write set lies *)
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    (* the close takes X inside the heap's list after the call: the call's footprint, at the addresses still clients *)
    set (LBL' := lremsA fr (d_blocks d) LBL).
    set (X' := fun a => A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a
                        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL') sp a).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDP.
    assert (NLB : forall x b, In x (ac_lb F ++ LA) -> In b LBL -> to_ablock x <> to_ablock b).
    { intros x b Hx Hb E. unfold LBa in NDP. apply NoDup_app_remove_r in NDP.
      rewrite app_assoc, map_app in NDP.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA _ _ _ NDP);
        [apply in_map; exact Hx| rewrite E; apply in_map; exact Hb]. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b LBL -> bq <> to_ablock b).
    { intros bq b Hq Hb E. unfold LBa in NDP.
      apply (nodup_app_neq _ _ (to_ablock b) bq NDP); [| exact Hq| symmetry; exact E].
      apply in_map. apply in_or_app; right. apply in_or_app; right. exact Hb. }
    assert (XOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL' X').
    { intros a [[Hs|(b' & blk' & Hb' & E' & Hr')] HC].
      - left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E') as INL.
        destruct (in_dec N.eq_dec b' fr) as [Hf|Hf].
        + (* a freed block: an address of it that is still a client lies in a block of the list after the call *)
          pose proof (blkA_range AI _ _ _ F LA LBL m blk' HP (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INL)))))
            as (BK & _ & BT).
          assert (INP : In (to_ablock blk') (LBa F LA LBL))
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; right; exact INL).
          pose proof (@ATOP_lo rc) as AL. pose proof AOK as (_ & ALO & ALS & _).
          destruct blk' as [[pk Ak] nk]. unfold ab3_addr, ab3_size in Hr', BK, BT. cbn [fst snd] in Hr', BK, BT.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
          destruct HC as [HS|[(iv & Hiv & Hri)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
          * exfalso. unfold ARM_STACK_A in *. lia.
          * exfalso. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HIm.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HIm. lia.
          * apply in_app_or in Hb. destruct Hb as [Hb|Hb].
            -- apply in_map_iff in Hb. destruct Hb as (x & <- & Hx).
               apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [| apply in_app_or in Hx; destruct Hx as [Hx|Hx]].
               ++ exfalso. assert (NE : to_ablock x <> to_ablock (pk, Ak, nk)) by (apply NLB; [apply in_or_app; left; exact Hx| exact INL]).
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hx) INP NE) as D.
                  destruct x as [[px Ax] nx]. cbn in D, Hr. lia.
               ++ exfalso. assert (NE : to_ablock x <> to_ablock (pk, Ak, nk)) by (apply NLB; [apply in_or_app; right; exact Hx| exact INL]).
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                                ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hx)
                                INP NE) as D.
                  destruct x as [[px Ax] nx]. cbn in D, Hr. lia.
               ++ right; right. exists x. split; [exact Hx|]. destruct x as [[px Ax] nx]. unfold ab3_addr, ab3_size. cbn in Hr |- *. lia.
            -- exfalso. pose proof (NFK b (pk, Ak, nk) Hb INL) as NE.
               pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                             ltac:(apply in_or_app; right; exact Hb) INP NE) as D.
               cbn in D. lia.
          * exfalso. assert (A47 : 0 <= a' < 2^47).
            { destruct Ha' as [Ha'|[(iv & Hiv & Hri)|(cl & FA & fn & Hb & Hr)]].
              - pose proof (@ATOP_hi rc) as AH. lia.
              - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HIm.
                pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HLm.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HIm. lia.
              - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' Hb)
                  as (B0 & _ & B1).
                pose proof (@ATOP_hi rc) as AH. cbn in B0, B1.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.shad_in_band a' A47) as SB.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SB. lia.
        + right; right. exists blk'. split; [| exact Hr'].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_rems fr (d_blocks d) LBL b' NDB Hf LRL).
          exact E'. }
    assert (XIN : forall a, A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                  exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - exists bi. split; [apply in_or_app; left; apply pay_arena_InA; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'. }
    (* the opened invariant after the call (            's ZdKillCloseA.minvc_close_killA: the list may shrink) *)
    assert (MOV : MemInvAo LIB hp AI glob_shzA F RNG' dV s' m' c LA LBL' errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillCloseA.minvc_close_killA LIB hp AI glob_shzA GS_ACI ACI_DSLC
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                LIB F RNG RNG' d dV s s' m m' c LA LBL LBL' errv sp X').
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - exact FPLE.
      - intros a Ha0 HC NX. apply (ZP a Ha0 HC). intros Xa. exact (NX (conj Xa HC)).
      - exact XOK.
      - exact HP'.
      - exact SOE.
      - unfold dV, A_refileIS.refile_iA, d1. destruct d. exact AEF'.
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - unfold dV, A_refileIS.refile_iA, d1. destruct d. reflexivity.
      - unfold dV, A_refileIS.refile_iA, d1. destruct d. reflexivity.
      - unfold dV, A_refileIS.refile_iA, d1. destruct d. reflexivity.
      - unfold dV, A_refileIS.refile_iA, d1. destruct d. reflexivity.
      - exists HA. exact LX'. }
    split; [exact MOV|].
    split; [exact (presFA_refileIFA F RNG s LA LBL (lremsA fr (d_blocks d) LBL) sp m m' (ac_L F) RNG' (psa_m s') _ AOK HP
                     SPL SPS ZP HP' XIN)|].
    split; [exact DIV| exact LX'].
  Qed.
End RefileIA.
