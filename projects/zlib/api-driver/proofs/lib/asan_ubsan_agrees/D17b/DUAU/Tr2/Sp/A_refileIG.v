(*                      (                     ,            's YES       ;               row 276): r2 AU kit
   D17b/DUAU/Tr2/Sp/A_refileIG.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG: the 11-15       Both
   DUA/Sp/A_refileIG.v (refile_infGA, the proof of A_refileIS.refile_infGA_stmt: re-filing a K_INF slot after a granting
   inflate call), whole file, the 11-15 names and statements, by            's                  (TOOLS a6ae4f0b: port_r4 +
               + retarget_r5; namecheck / decscan / hexdec clean). RETARGET decisions (REVIEW lines): the statics window's
   end (l.178) = (addr! (AddrAU.d_sc_win + 0x8)) (on the AU pin d_dsl_alloc_armed .. d_sc_win + 8 holds statics_rngA and
   ihdr_rangeA, inside [A_DSLC_LO, A_DSLC_HI)); ACI_SSP / ACI_BUFH / ACI_RSEG in the canonical spellings of the laws site
   sites/au/AsanLawsA_r2 ed.2 (                  ): AddrAU.d___stack_chk_guard (8 bytes); [AddrAU.d_ofl_lock,
   (addr! (AddrAU.d_stdin__buf + 0x20))); [AddrAU.seg0_lo, (AddrAU.seg0_hi + 0x1000)) (no addr!, so it matches
   aci_rseg_lawA_r2 syntactically). No statement changed beyond these values. Cross-check (no import):          's ASan r2
   A_refileIG 2442fc95. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                     (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA); body whole paths to twinned texts given `Both.`: AsanW.ABase 20, AsanW.AMalloc_iface 16, DUA.Sp.A_hsiteA 3, DUA.Sp.A_pendGLA 2, DUA.Sp.A_sitesA 4, DUA.Sp.ArmKitM2A 1, DUA.Sp.LibRepAP 13, DUA.Sp.RelroLawsA 2, DUA.Zi.A_hookStmt 4; five 11-15 image literals relabelled to the Both image at its l.174 (the statics window's two ends), l.393 (the stack guard) and l.394 (the stdio lock .. stdin buffer window) (the 11-15 literals are not repeated here; their r2 forms: see          's r2 header above). *)
(* reloc14 83608706978b5e22cac58f244c268e88 *)
(*         (ASan refile_inf (G), the proof of        's A_refileIS.refile_infGA_stmt r1;
   r1           ,          ): RE-FILING A K_INF SLOT after an inflate-family call that may grant blocks (the window:
   inflateSetDictionary, arm 16), the K_INF twin of        's A_refileA.refile_defA, piece for piece:
   - [refile_agreeIGA]: refile_agreeA with the slot's footprint at ZO_inf (A_refileIS.strm_XIA, inf_blksA) and a
     second write set Y beside it (here the zalloc hook's two counters, [yok_hookA]);
   - [zt_slot_ok_refileIA]: the table invariant's inflate-slot facts (INF_HEAD_FIT, HEAD_ROLES, INF_CAR) carried by
     the call's two premises (CAR kept; the header id kept or cleared);
   - LibRepAP.LU_REPLACE_A_ok re-files the slot in the library over the grown table (nb ++ d_blocks d, NL ++ LBL);
   - the opened invariant is rebuilt by the call's close (A_pendGLA.minvc_close_callLA, the list grown by NL);
   - dinv of the new D-state uses r1's premise, the tick counter's room [d_alloc_n d' < 2^31]. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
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
  (** the extra cells a call may write beside the stream (the zalloc hook's counters): image data, apart from the
      library's statics and ihdr, inside the library window *)
  Definition yokA (Y : Z -> Prop) : Prop :=
    forall a, Y a -> 0 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI /\ ~ statics_rngA a /\ ~ ihdr_rangeA a
                     /\ alib_w a.

  Lemma refile_agreeIGA : forall F RNG s LA LBL sp m m' (d : DS) ps HA L' RNG' st' LB' (i : nat) pv z st (Y : Z -> Prop),
    yokA Y ->
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ (A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ Y a) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (i < 16)%nat -> h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st) -> nth i ps 0 = pv ->
    keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                          \/ (exists j, (j < 16)%nat /\ j <> i
                                        /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)).
  Proof.
    intros F RNG s LA LBL sp m m' d ps HA L' RNG' st' LB' i pv z st Y YOK AOK HP SPL ZP HP' INC LX NDB HI EI EPV.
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
    (* Y misses every block of LA ++ LBL (heap, above the image) and the statics / ihdr *)
    assert (YNB : forall a b, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ Y a).
    { intros a b Hb Ha Ya. destruct (YOK a Ya) as (Y1 & _). pose proof (BB b Hb) as (B0 & _). lia. }
    assert (YNS : forall a, statics_rngA a \/ ihdr_rangeA a -> ~ Y a).
    { intros a [Ha|Ha] Ya; destruct (YOK a Ya) as (_ & Y2 & Y3 & _); contradiction. }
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
      assert (R : AddrAU.d_dsl_alloc_armed <= a < (addr! (AddrAU.d_sc_win + 0x8))) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [exact Ha0| right; left; exists iv; split; [exact IN| lia]|].
      intros [Xa|Ya]; [| exact (YNS a Ha Ya)]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BI0.
      destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
      pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* a client block of the list *)
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    intros a Ha0 [HST|[HT|(j & Hj & NEj & HS)]].
    - exact (KST a Ha0 (or_introl HST)).
    - destruct (TFP m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a Ha0 (or_intror Hi))|].
      assert (HbL : In b LA) by (apply In_lib_arenaA; exact Hb).
      apply ZP; [exact Ha0| exact (CLB b a (in_or_app _ _ _ (or_introl HbL)) Hr)|].
      intros [Xa|Ya]; [| exact (YNB a b (in_or_app _ _ _ (or_introl HbL)) Hr Ya)].
      destruct (XW a Xa) as [_|(b' & blk' & Hb' & E' & IL & Hr')].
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
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj]|] eqn:EJ; try contradiction.
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        intros [Xa|Ya]; [exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa)| exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya)].
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
        intros [Xa|Ya]; [exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa)| exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya)].
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          intros [Xa|Ya]; [exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa)| exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya)].
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          intros [Xa|Ya]; [exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr' Xa)| exact (YNB a blk' (LBI _ _ E') Hr' Ya)].
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))|].
          intros [Xa|Ya]; [exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia) Xa)| exact (YNB a bj (PAI bj Hbj) ltac:(lia) Ya)].
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
          intros [Xa|Ya]; [exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr' Xa)| exact (YNB a blk' (LBI _ _ E') Hr' Ya)].
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
  Qed.

  (** the arm-level preservation over V's window from a call's frame rule whose write set X lies in heap blocks of
      LA ++ LBL (pc-inflate's PRI5 in A_wisiteA, for a call in place) *)
  Lemma presFA_refileIGA : forall F RNG s LA LBL LBLh sp m m' L' RNG' st' (X Y : Z -> Prop),
    yokA Y ->
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ (X a \/ Y a) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' (LBa F LA LBLh) m' ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL LBLh sp m m' L' RNG' st' X Y YOK AOK HP SPL SPS ZP HP' XIN.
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
    - apply ZP; [exact Ha| left; lia|].
      intros [Xa|Ya]; [destruct (XB a Xa) as (b & _ & Hr & _ & BT & _); lia|].
      destruct (YOK a Ya) as (Y1 & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Y1. lia.
    - apply ZP; [exact Ha| |].
      + right; right; left. exists (to_ablock bq). split.
        * apply in_or_app; left; apply in_map. apply in_or_app; left; exact Hb.
        * destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      + intros [Xa|Ya].
        2: { destruct (YOK a Ya) as (Y1 & _).
             pose proof (blkA_range AI _ _ _ F LA LBL m bq HP (in_or_app _ _ _ (or_introl Hb))) as (BKq & _ & _).
             destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr, BKq. cbn [fst snd] in Hr, BKq.
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKq, Y1. lia. }
        destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
        assert (INq : In (to_ablock bq) (LBa F LA LBL))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                    (NLB bq b Hb Hb')) as [D|D];
          destruct bq as [[pb Ab] kb]; destruct b as [[pb' Ab'] kb'];
          unfold ab3_addr, ab3_size in Hr, Hr'; cbn [fst snd] in Hr, Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
      intros [Xa|Ya].
      2: { destruct (YOK a Ya) as (Y1 & _).
           pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                         (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & _).
           unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0, Y1. lia. }
      destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      assert (INq : In bq (LBa F LA LBL)) by (apply in_or_app; right; exact Hb).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                  (NFK bq b Hb Hb')) as [D|D];
        destruct b as [[pb' Ab'] kb']; unfold ab3_addr, ab3_size in Hr'; cbn [fst snd] in Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; left; exact Hi|].
      intros [Xa|Ya]; [| destruct (YOK a Ya) as (_ & _ & _ & Y4); exact (NA Y4)].
      destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      destruct Hi as (iv & Hiv & Hri).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in B0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI, B0. lia.
    - destruct Ha' as [X1|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| |].
        * right; right; right. exists a'.
          split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
        * intros [Xa|Ya]; [exact (XNS a' ltac:(lia) Xa)|].
          destruct (YOK _ Ya) as (Y1 & _). unfold shadow_of, SHB in Y1. rewrite Z.shiftr_div_pow2 in Y1 by lia.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Y1. Z.div_mod_to_equations. lia.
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
          -- unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
             intros [Xa|Ya]; [exact (XNS a' ltac:(lia) Xa)|].
             destruct (YOK _ Ya) as (Y1 & _). unfold shadow_of, SHB in Y1. rewrite Z.shiftr_div_pow2 in Y1 by lia.
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Y1. Z.div_mod_to_equations. lia.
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

  (** the zalloc hook's two counters meet yokA *)
  Lemma yok_hookA : yokA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA.
  Proof.
    intros a Ha. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Ha.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, statics_rngA, ihdr_rangeA, alib_w, A_DSLC_LO, A_DSLC_HI.
    lia.
  Qed.

  (** the grants' D-state (pc-inflate's A_wisiteA.vm_wf_allocW / dinv_allocW / ids_ok_growW, restated so this file
      needs no arm-site row) *)
  Lemma vm_wf_allocGA : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
  Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

  Lemma dinv_allocGA : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
  Proof.
    intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply vm_wf_allocGA; assumption.
  Qed.

  Lemma NoDup_app_disjGA : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
    List.NoDup (l1 ++ l2).
  Proof.
    induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
    inversion N1 as [|? ? NI N1']; subst. constructor.
    - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
    - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
  Qed.

  Lemma ids_ok_growGA : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
    (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
  Proof.
    intros nb bl n k [FB DB] NBI NBD Hk. split.
    - apply Forall_app. split.
      + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
      + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
    - rewrite map_app. apply NoDup_app_disjGA; [exact NBD| exact DB|].
      intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
      rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
  Qed.

  (** V's record does not look at the D-state's table or its tick counter *)
  Lemma vm_rel_sd_blocksGA : forall hp0 P C (d : DS) X c, vm_rel hp0 P C d c -> vm_rel hp0 P C (sd_blocks d X) c.
  Proof. intros hp0 P C [] X c H. exact H. Qed.
  Lemma vm_rel_sd_allocGA : forall hp0 P C (d : DS) k c, vm_rel hp0 P C d c -> vm_rel hp0 P C (sd_alloc_n d k) c.
  Proof. intros hp0 P C [] k c H. exact H. Qed.

  (** (G):        's A_refileIS r1 statement (33496ddb), which carries the tick counter's room
      [d_alloc_n d' < 2^31] that this proof needs for dinv *)
  Theorem refile_infGA : A_refileIS.refile_infGA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Proof.
    unfold A_refileIS.refile_infGA_stmt.
    intros F RNG RNG' d d' s s' m m' c LA LBL NL errv HA slot z z' st st' hn pv sp nb AOK MO LX DI SLT NTH PWS SPL SPS
           FPLE ZP ED' ALN ROOM FRESH NDnb LREL HP' SOE AEF' MI' RT' ST' SR' PERM' ECAR EHD.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_inf z st)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    (* what the call keeps of the library: refile_agreeIGA with the hook's counters as Y *)
    assert (INC : incl (LBa F LA LBL) (LBa F LA (NL ++ LBL))).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| apply in_or_app; right; exact Hb].
      apply in_or_app; left. apply in_map_iff in Hb. destruct Hb as (x & <- & Hx). apply in_map.
      apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left; exact Hx|].
      apply in_or_app; right. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left; exact Hx|].
      apply in_or_app; right. apply in_or_app; right. exact Hx. }
    pose proof (refile_agreeIGA F RNG s LA LBL sp m m' d (pws c) HA (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) i pv z st
                  _ yok_hookA AOK HP SPL ZP HP' INC LX NDB HI EI PWi) as AG.
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    (* the library at the new entry over the grown table (LU_REPLACE_A) *)
    set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (di_ids _ DI) as (Fa & _). rewrite Forall_forall in Fa.
      pose proof (Fa x Hx) as Fx. pose proof (FRESH b Hb) as Fb. subst b. lia. }
    assert (LX' : librepAx srep_defA srep_infA trepA tfpA m'
                    (sd_blocks (sd_h d (set_nth i (d_h d) eN)) (nb ++ d_blocks d)) (set_nth i (pws c) pv)
                    LA (NL ++ LBL) HA).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_REPLACE_A_ok srep_defA srep_infA trepA tfpA REPL
               m m' d (pws c) LA LBL HA i eN pv nb NL LX HI LREL FRS).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. exact PERM'.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - apply (zt_slot_ok_refileIA d (nth i (d_h d) h_empty) z st z' st' hn ZTI); [| exact EI| exact ECAR| exact EHD].
        apply nth_In. rewrite HL16. exact HI.
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EPS in LX'.
    set (dV := A_refileIS.refile_iA d' slot z' st' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    (* the VM side: the re-filed D-state before the grants (as refile_infSA), then the grants *)
    set (dS := A_refileIS.refile_iA d slot z' st' hn).
    assert (ECOMM : dV = sd_alloc_n (sd_blocks dS (nb ++ d_blocks d)) (d_alloc_n d')).
    { unfold dV, dS, A_refileIS.refile_iA. rewrite ED'. destruct d. reflexivity. }
    assert (LXV : LIBX m' dV (pws c) LA (NL ++ LBL) HA).
    { rewrite ECOMM. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA);
        [exact LX'| | |]; unfold dS, A_refileIS.refile_iA, eN, i; rewrite ?set_nthN_set_nth; destruct d; reflexivity. }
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
    { pose proof (vw_alloc_n _ WF) as AN. rewrite ECOMM. apply dinv_allocGA; [exact DIVS| lia|].
      eapply ids_ok_growGA; [exact (di_ids _ DI)| exact FRESH| exact NDnb| lia]. }
    assert (RELV : vm_rel hp (ac_pay F) (ac_cfg F) dV c)
      by (rewrite ECOMM; apply vm_rel_sd_allocGA; apply vm_rel_sd_blocksGA; exact RELS).
    (* where the call's write set lies: the stream's footprint and the hook's cells *)
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    set (X := fun a => A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a
                       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    assert (XOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL X).
    { intros a [[Hs|(b' & blk' & Hb' & E' & Hr')]|Hh].
      - left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - right; right. exists blk'. split; [| exact Hr'].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'.
      - right; left; exact Hh. }
    assert (XIN : forall a, A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
                  exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - exists bi. split; [apply in_or_app; left; apply pay_arena_InA; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'. }
    (* the opened invariant after the call (A_pendGLA.minvc_close_callLA: the list grows by NL) *)
    assert (MOV : MemInvAo LIB hp AI glob_shzA F RNG' dV s' m' c LA (NL ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.minvc_close_callLA_fpk LIB hp AI glob_shzA GS_ACI ACI_DSLC
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                LIB F RNG RNG' d dV s s' m m' c LA LBL NL errv sp X).
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - exact FPLE.
      - exact ZP.
      - exact XOK.
      - exact HP'.
      - exact SOE.
      - rewrite ECOMM. unfold dS, A_refileIS.refile_iA. rewrite ED' in AEF'. destruct d. exact AEF'.
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - rewrite ECOMM. unfold dS, A_refileIS.refile_iA. destruct d. reflexivity.
      - rewrite ECOMM. unfold dS, A_refileIS.refile_iA. destruct d. reflexivity.
      - rewrite ECOMM. unfold dS, A_refileIS.refile_iA. destruct d. reflexivity.
      - rewrite ECOMM. unfold dS, A_refileIS.refile_iA. destruct d. reflexivity.
      - exists HA. exact LXV. }
    split; [exact MOV|].
    split; [exact (presFA_refileIGA F RNG s LA LBL (NL ++ LBL) sp m m' (ac_L F) RNG' (psa_m s')
                     (A_refileIS.strm_XIA (bmapA (d_blocks d) LBL) pv st)
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA yok_hookA AOK HP SPL SPS ZP HP' XIN)|].
    split; [exact DIV| exact LXV].
  Qed.
End RefileIA.
