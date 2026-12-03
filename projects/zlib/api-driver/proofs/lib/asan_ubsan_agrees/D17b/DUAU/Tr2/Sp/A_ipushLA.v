(*                      (                       ;                   ; api r2         , lps         ): the AU KIT
                                = the RELABEL (                                      ) of          's placed ASan r2
   D17b/DUA/Tr2/Sp/A_ipushLA.v (md5         ; 0 replay lines; image-free): cur_closeA, the stream's cursor stores re-filed
   in place, over the placed AU A_refileIG.refile_infGA. One home (   ): the relabel only. By hand, after the tool's
   REVIEW lines: ACI_BUFH / ACI_RSEG spelled as the placed AU A_refileIG (the d_stdin__buf bound by addr!, the AU
   canonical page range [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000)), which refile_infGA takes them as. The ASan header
   follows. *)
(*                      (                      ;    ): the r2 text D17b/DUA/Tr2/Sp/A_ipushLA.v =        
   D17b/DUA/Sp/A_ipushLA.v (replay-free) through           's recipe (relabel_a1: LIT 4, LAYOUT 1, UNMAPPED 1; repath_a1:
   21 From lines, 19 qualified names to the D17b/DUA/Tr2 paths; no strings), then       's two hand rows in the Section
   hypotheses, as in my r2 A_refileIG (placed,         ), whose refile_infGA they are passed to: ACI_BUFH's bound
   (d_stdin__buf + 0x20) (the relabel left 11-15's literal: r2 has three symbols named buf) and ACI_RSEG's bound (the
   relabel's ReInitialize + 0x170 is not the RELRO segment's end). No statement or proof line changed otherwise. *)
(*         (ASan arm 20 [inf_push], r0           ): the arm's own stores into the slot's z_stream (dsl.c sets the four
   cursors before inflate and clears them after it; U's A_ipushL) at the concrete library: [cur_closeA] re-files the
   slot with the same entry, by        's proved (G) re-file (A_refileIG.refile_infGA, nothing granted) and the
   cursor frame law (ZiRepLawsA.srep_infA_cur_frame): every address of the stream's footprint but its cursor cells is
   kept, so the stream stays represented, and the invariant and the library follow. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIS A_refileIG RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** an inflate slot's VM relation reads only the payload word *)
Lemma hpA_infA : forall z st z' st' pv, hpA (Some (ZO_inf z st)) pv -> hpA (Some (ZO_inf z' st')) pv.
Proof. intros z st z' st' pv H. exact H. Qed.

(** re-filing a slot with the entry it holds changes nothing *)
Lemma refile_i_sameA : forall (d : DS) (slot : N) z st hn, (slot < 16)%N -> length (d_h d) = 16%nat ->
  nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
  A_refileIS.refile_iA d slot z st hn = d.
Proof.
  intros d slot z st hn SL LEN E. unfold A_refileIS.refile_iA. rewrite <- E.
  rewrite set_nthN_set_nth, nthN_nth.
  replace (set_nth (N.to_nat slot) (d_h d) (nth (N.to_nat slot) (d_h d) h_empty)) with (d_h d).
  - destruct d; reflexivity.
  - symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA.
    apply nth_error_nth'. lia.
Qed.

Section P20L.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  (** the cursor stores, as a call in place on the slot that writes only its cursor cells: the caller gives the frame
      rule (client addresses at sp, the cursor cells aside, kept) and the post's heap facts *)
  Lemma cur_closeA : forall F RNG (d : DS) s m m' c LA LBL errv HA (slot : N) z st hn pv sp,
    actx_siteA F -> MemInvAo LIB hpA AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ cur_ivlA pv a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
    mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) ->
    MemInvAo LIB hpA AI glob_shzA F RNG d s m' c LA LBL errv /\ presFA AI F (winVA F) m m'
    /\ LIBX m' d (pws c) LA LBL HA.
  Proof.
    intros F RNG d s m m' c LA LBL errv HA slot z st hn pv sp AOK MO LX DI SLT NTH PWS SPL SPS ZP HP' AEF' MI' RT' ST' CUR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & SR).
    rewrite PWi in SR.
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (BIA : In bi (LA ++ LBL))
      by (apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi).
    pose proof (BB bi BIA) as (BI0 & BIs & BI1).
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; exact (LBLI _ _ E)).
    (* LA's blocks and LBL's are distinct, and two distinct blocks are apart *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2))
        by (intros E; apply NE; apply A_refileIG.to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    assert (BIL : In bi LA) by (apply A_refileIG.pay_arena_InA; exact Hbi).
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INB _ Hb) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* the stream at m': the cursor frame law *)
    assert (SR' : ZiRepA.srep_infA m' (bmapA (d_blocks d) LBL) HA pv z st).
    { apply (ZiRepLawsA.srep_infA_cur_frame m m' (bmapA (d_blocks d) LBL) HA pv z st SR); [| exact CUR'].
      intros a Ha0 Ha.
      destruct Ha as [[Hs NC]|[(b' & blk' & Hb' & E' & Hr')|(a' & HA' & ->)]].
      - apply ZP; [exact Ha0| exact (CLB bi a BIA ltac:(unfold fp_strmA in Hs; lia))| exact NC].
      - apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
        intros C. unfold cur_ivlA in C.
        destruct (DJ bi blk' BIA (LBI _ _ E') (LALBL bi blk' BIL (LBLI _ _ E'))) as [D|D]; lia.
      - destruct HA' as [Hs|(b' & blk' & Hb' & E' & Hr')].
        + exact (KBS bi a' BIA ltac:(unfold fp_strmA in Hs; lia)).
        + exact (KBS blk' a' (LBI _ _ E') Hr'). }
    (* the re-file with the same entry (A_refileIG.refile_infGA, nothing granted) *)
    assert (ED : sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n d) = d) by (destruct d; reflexivity).
    pose proof (vw_alloc_n _ WF) as AN.
    assert (RG : MemInvAo LIB hpA AI glob_shzA F RNG (A_refileIS.refile_iA d slot z st hn) s m' c LA ([] ++ LBL) errv
                 /\ presFA AI F (winVA F) m m' /\ dinv (A_refileIS.refile_iA d slot z st hn)
                 /\ LIBX m' (A_refileIS.refile_iA d slot z st hn) (pws c) LA ([] ++ LBL) HA).
    { eapply (A_refileIG.refile_infGA SD SI ZtRepA.trepA ZtRepA.tfpA AI ZtRepLawsA.trepA_fp ACI_DSLC hpA glob_shzA
                LibRepFullA.rep_lawsA_full hpA_infA GS_FRAME ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG RNG d d s s m m' c LA LBL [] errv HA slot z z st st hn pv sp []);
        [ exact AOK| exact MO| exact LX| exact DI| exact SLT| exact NTH| exact PWS| exact SPL| exact SPS
        | first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]
        | intros a Ha0 HC NX; apply ZP; [exact Ha0| exact HC|];
          intros C; apply NX; left; left; unfold fp_strmA; unfold cur_ivlA in C; lia
        | symmetry; exact ED| lia| lia| intros b []| constructor| first [constructor| exact I| reflexivity]
        | exact HP'| reflexivity
        | exact AEF'| exact MI'| exact RT'| exact ST'| exact SR'| apply Permutation_refl| intros X; exact X
        | right; reflexivity ]. }
    destruct RG as (MO' & PR' & DI' & LX').
    cbn [app] in MO', LX'.
    rewrite (refile_i_sameA d slot z st hn SLT (vw_h_len _ WF) NTH) in MO', LX'.
    split; [exact MO'|]. split; [exact PR'| exact LX'].
  Qed.
End P20L.
