(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP RMallocE RF_freeE SchedRepS GzCallConcP GzRepsC ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiEndWalkP ZiEndWalkPProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p ZdRepP ZdEndWalk1ZP ZdEndWalk1ZLP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1ZU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFreeCalleeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts GzCloseM GzCloseCalleeS GzCloseWCalleeS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP SysCellsP TrampSysStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DSZ := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition hptr (L : N -> option block) (hdr : Z) (ob : option N) (P : Z) : Prop :=
  match ob with
  | Some b => exists blk, L b = Some blk /\ P = blk_addr blk + hdr
  | None => P = 0
  end.

 
Lemma ids_ne_apart : forall (L : N -> option block) b1 b2 blk1 blk2 A1 A2 n1 n2 hdr,
  L b1 = Some blk1 -> L b2 = Some blk2 -> A1 = blk_addr blk1 + hdr -> A2 = blk_addr blk2 + hdr -> 0 < n1 -> 0 < n2 ->
  (A1 + n1 <= A2 \/ A2 + n2 <= A1) -> b1 <> b2.
Proof. intros L b1 b2 blk1 blk2 A1 A2 n1 n2 hdr H1 H2 E1 E2 N1 N2 AP E. subst b2. rewrite H1 in H2. injection H2 as <-. lia. Qed.

 
Lemma all_apart_in : forall a n r, ZdRepP.all_apart ((a, n) :: r) -> forall b k, In (b, k) r -> a + n <= b \/ b + k <= a.
Proof. intros a n r [F _] b k Hin. rewrite Forall_forall in F. exact (F (b, k) Hin). Qed.
Lemma all_apart_tl : forall x r, ZdRepP.all_apart (x :: r) -> ZdRepP.all_apart r.
Proof. intros [a n] r [_ T]. exact T. Qed.

 
 
 
Lemma lrems_keep : forall F bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) -> List.NoDup F -> In k LBL ->
  In k (LibBlkMap.lrems F bl LBL) \/ exists b, In b F /\ LibBlkMap.bmap bl LBL b = Some k.
Proof.
  induction F as [|b F IH]; intros bl LBL k Hr ND NDF Hk; [left; exact Hk|].
  cbn [LibBlkMap.lrems]. apply NoDup_cons_iff in NDF. destruct NDF as (NIb & NDF').
  pose proof (LibBlkMap.lrem_brem_rel b bl LBL Hr) as Hr'.
  pose proof (LibBlkMap.NoDup_brem b bl ND) as ND'.
  assert (BM : forall x, x <> b -> LibBlkMap.bmap (LibBlkMap.brem b bl) (LibBlkMap.lrem b bl LBL) x = LibBlkMap.bmap bl LBL x).
  { intros x NE. rewrite LibBlkMap.brem_remove. exact (LibBlkMap.bmap_rem b bl LBL x ND NE Hr). }
  assert (Hk' : In k (LibBlkMap.lrem b bl LBL) \/ LibBlkMap.bmap bl LBL b = Some k).
  { destruct (LibBlkMap.bmap bl LBL b) as [blk|] eqn:EB.
    - destruct (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b bl LBL blk Hr EB)) Hk) as [<-|H];
        [right; reflexivity| left; exact H].
    - left. rewrite (LibBlkMap.lrem_none b bl LBL Hr EB). exact Hk. }
  destruct Hk' as [Hk'|Hb]; [| right; exists b; split; [left; reflexivity| exact Hb]].
  destruct (IH _ _ k Hr' ND' NDF' Hk') as [H|(b' & Hb' & Lb')]; [left; exact H|].
  right. exists b'. split; [right; exact Hb'|]. rewrite <- (BM b'); [exact Lb'|]. intros ->. exact (NIb Hb').
Qed.

Lemma brems_lookup : forall F (bl : list (N * (bptr * Z))) x, List.NoDup (map fst bl) ->
  ZHooksD.blk_lookup x (LibBlkMap.brems F bl) = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x bl.
Proof.
  induction F as [|b F IH]; intros bl x ND; [reflexivity|].
  cbn [LibBlkMap.brems existsb]. rewrite (IH _ x (LibBlkMap.NoDup_brem b bl ND)).
  rewrite LibBlkMap.brem_remove, (GzFreeCalleeP.lookup_blk_removeP b x bl ND). cbn [existsb]. rewrite orb_false_r.
  destruct (N.eqb x b), (existsb (N.eqb x) F); reflexivity.
Qed.

Lemma NoDup_brems : forall F (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (LibBlkMap.brems F bl)).
Proof.
  induction F as [|b F IH]; intros bl ND; [exact ND|]. cbn [LibBlkMap.brems]. apply IH. apply LibBlkMap.NoDup_brem. exact ND.
Qed.

Lemma brems_incl : forall F (bl : list (N * (bptr * Z))) x, In x (LibBlkMap.brems F bl) -> In x bl.
Proof.
  induction F as [|b F IH]; intros bl x H; [exact H|]. cbn [LibBlkMap.brems] in H.
  apply IH in H. rewrite LibBlkMap.brem_remove in H. exact (GzFreeCalleeP.blk_remove_inclP b bl x H).
Qed.

 
Lemma dexit_fields : forall (d : DSZ) bl',
  DState.d_blocks (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = bl'
  /\ DState.d_t (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_t d
  /\ DState.d_alloc_n (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_alloc_n d
  /\ DState.d_sched32 (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_sched32 d
  /\ DState.d_cfg (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)) = DState.d_cfg d
  /\ DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d)
     = DState.sd_blocks d (DState.d_blocks (DState.sd_alloc_n (DState.sd_blocks d bl') (DState.d_alloc_n d))).
Proof. intros d bl'. destruct d. repeat split; reflexivity. Qed.

 
Lemma zliftD_unit_tail : forall {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks zghost -> ZIface.SM zghost A) (d : DSZ) a g
    st (Q : unit * DSZ -> PState -> machine_state -> Prop) ms,
  m (hooksD req garb) (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  implM psegsS (zliftD raw_malloc raw_free req garb m d) st (fun r st' ms' => Q (tt, snd r) st' ms') ms ->
  implM psegsS (zliftD raw_malloc raw_free req garb (fun hk => ZIface.sbind (m hk) (fun _ => ZIface.sret tt)) d) st Q ms.
Proof.
  intros A req garb m d a g st Q ms E H.
  apply (proj1 (ZcLift.zliftD_unfold psegsS raw_malloc raw_free req garb m d a g st _ ms E)) in H.
  apply (proj2 (ZcLift.zliftD_unfold psegsS raw_malloc raw_free req garb
                  (fun hk => ZIface.sbind (m hk) (fun _ => ZIface.sret tt)) d tt g st Q ms
                  ltac:(cbv beta; unfold ZIface.sbind; cbv beta; rewrite E; reflexivity))).
  eapply ZcLift.implMD_bind_contP; [| exact H|].
  { eapply ZcLift.mleaves_mono; [apply ZcLift.replayD_leaves| intros; exact I]. }
  intros u d' s' ms' _ H'. apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l. exact H'.
Qed.

Section B.
  Context {rc : runConstT}.

   
  Lemma wr_at_subh : forall (m : mem) A n A' n', wr_at psegsS m A n -> A <= A' -> 0 <= n' -> A' + n' <= A + n ->
    wr_at psegsS m A' n'.
  Proof using.
    intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
    replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
  Qed.

   
  Lemma cell_rw_C8h : forall (m : mem) a v A n, MemRel.cell psegsS m a 8 v -> wr_at psegsS m A n -> A <= a -> a + 8 <= A + n ->
    rw_cells psegsS m a [C8 (Z_to_bv 64 v)].
  Proof using.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C8 psegsS); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.
  Lemma cell_rw_C4h : forall (m : mem) a v A n, MemRel.cell psegsS m a 4 v -> wr_at psegsS m A n -> A <= a -> a + 4 <= A + n ->
    rw_cells psegsS m a [C4 (Z_to_bv 64 v)].
  Proof using.
    intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
    split; [apply (CellBridge.cell_ro_cells_C4 psegsS); [exact C| lia| lia]|]. cbn. eapply wr_at_subh; [exact W| lia| lia| lia].
  Qed.

   
  Theorem srep_dend_bytes : forall hk (m : mem) L HA pv z ds, 0 <= ZRepP.hk_hdr hk ->
    ZdRepP.srep_def_h hk m L HA pv z ds ->
    exists S PB HD PR WN,
      rw_cells psegsS m (pv + 56) (ZiEndWalkP.zs4_cells S (ZRepP.hk_za hk) (ZRepP.hk_zf hk) 0)
      /\ 0 < pv /\ pv mod 8 = 0
      /\ rw_cells psegsS m S [C8 (Z_to_bv 64 pv)] /\ rw_cells psegsS m (S + 8) [C4 (Z_to_bv 64 (ds_status ds))]
      /\ rw_cells psegsS m (S + 16) [C8 (Z_to_bv 64 PB)] /\ rw_cells psegsS m (S + 96) [C8 (Z_to_bv 64 WN)]
      /\ rw_cells psegsS m (S + 112) [C8 (Z_to_bv 64 PR)] /\ rw_cells psegsS m (S + 120) [C8 (Z_to_bv 64 HD)]
      /\ 0 < S /\ S + 5968 <= 2^47 /\ S mod 8 = 0
      /\ Deflate.deflateStateCheck ds = false /\ -2^31 <= ds_status ds < 2^31
      /\ (exists bS, L (ds_self_blk ds) = Some bS /\ S = blk_addr bS + ZRepP.hk_hdr hk /\ S + 5968 <= blk_addr bS + blk_size bS)
      /\ hptr L (ZRepP.hk_hdr hk) (ds_pending_buf_blk ds) PB /\ hptr L (ZRepP.hk_hdr hk) (ds_head_blk ds) HD
      /\ hptr L (ZRepP.hk_hdr hk) (ds_prev_blk ds) PR /\ hptr L (ZRepP.hk_hdr hk) (ds_window_blk ds) WN
      /\ List.NoDup (ZdEndWalk1ZU.de_frees ds).
  Proof using.
    intros hk m L HA pv z ds H0 (ds' & DQ & S0' & R4 & [CHK MR] & _).
    destruct S0' as (S & p & gh & SAt).
    destruct SAt as (ZSr & PSTRM & S0 & S8 & SH & GZ & SC & ARr & TLr & RG & DZ & DB8 & WAr & PAr & HDr & PBr & BLK & WRb & APt & DIv).
    destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    destruct WRb as (WRS & _). unfold DS6p.ds6p_SIZE in WRS.
    destruct BLK as ((bS & LS & ES & RS) & (iw & EWi & (bw & LW & EWa & RW)) & (ip & EPi & (bp & LP & EPa & RP))
                     & (ih & EHi & (bh & LH & EHa & RH)) & (ib & EBi & (bb & LBb & EBa & RB)) & _).
    unfold DS6p.ds6p_SIZE in RS.
    destruct DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & _). unfold DS6p.ds6p_SIZE in SHI.
    destruct RG as (STR & _).
    destruct DZ as (WB & HB & WS & _ & HS & _ & _ & LS6 & _ & AW & AP & AH & ABf & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdTwinU.DEQs_f _ _ DQ) as DQf.
    assert (EST : ds_status ds' = ds_status ds) by (first [tauto | symmetry; tauto]).
    assert (ESF : ds_self_blk ds' = ds_self_blk ds) by (first [tauto | symmetry; tauto]).
    assert (EW : ds_window_blk ds' = ds_window_blk ds) by (first [tauto | symmetry; tauto]).
    assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by (first [tauto | symmetry; tauto]).
    assert (EH : ds_head_blk ds' = ds_head_blk ds) by (first [tauto | symmetry; tauto]).
    assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by (first [tauto | symmetry; tauto]).
    clear DQf.
    rewrite ESF in LS. rewrite EW in EWi. rewrite EP in EPi. rewrite EH in EHi. rewrite EB in EBi. rewrite EST in STR.
    pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CSTAT.
    pose proof (DS6p.ds6p_pending_buf _ _ _ _ SC) as CPB. pose proof (DS6p.ds6p_window _ _ _ _ SC) as CWN.
    pose proof (DS6p.ds6p_prev _ _ _ _ SC) as CPR. pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD.
    rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CSTAT. rewrite EST in CSTAT.
     
    assert (EF : ZdEndWalk1ZU.de_frees ds = [ib; ih; ip; iw; ds_self_blk ds])
      by (unfold ZdEndWalk1ZU.de_frees; rewrite EWi, EPi, EHi, EBi; reflexivity).
    pose proof (Z.pow_pos_nonneg 2 (ds_w_bits ds') ltac:(lia) ltac:(lia)) as PW.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds') ltac:(lia) ltac:(lia)) as PH.
    pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits ds' - 1) ltac:(lia) ltac:(lia)) as PL.
    assert (NW : 0 < arr_len (ds_window ds')) by lia. assert (NP : 0 < 2 * arr_len (ds_prev ds')) by lia.
    assert (NH : 0 < 2 * arr_len (ds_head ds')) by lia. assert (NB : 0 < arr_len (ds_pending_buf ds')) by lia.
    assert (NS : 0 < DS6p.ds6p_SIZE) by (unfold DS6p.ds6p_SIZE; lia).
    unfold ZdRepP.dsk_apart in APt. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AS_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AW_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AP_. apply all_apart_tl in APt.
    pose proof (all_apart_in _ _ _ APt) as AH_.
    assert (NDF : List.NoDup (ZdEndWalk1ZU.de_frees ds)).
    { rewrite EF.
      constructor; [| constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]].
      - intros [E|[E|[E|[E|[]]]]].
        + exact (ids_ne_apart L ih ib bh bb _ _ _ _ _ LH LBb EHa EBa NH NB (AH_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L ip ib bp bb _ _ _ _ _ LP LBb EPa EBa NP NB (AP_ _ _ (or_intror (or_introl eq_refl))) E).
        + exact (ids_ne_apart L iw ib bw bb _ _ _ _ _ LW LBb EWa EBa NW NB
                   (AW_ _ _ (or_intror (or_intror (or_introl eq_refl)))) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ib bS bb _ _ _ _ _ LS LBb ES EBa NS NB
                   (AS_ _ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) E).
      - intros [E|[E|[E|[]]]].
        + exact (ids_ne_apart L ip ih bp bh _ _ _ _ _ LP LH EPa EHa NP NH (AP_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L iw ih bw bh _ _ _ _ _ LW LH EWa EHa NW NH (AW_ _ _ (or_intror (or_introl eq_refl))) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ih bS bh _ _ _ _ _ LS LH ES EHa NS NH
                   (AS_ _ _ (or_intror (or_intror (or_introl eq_refl)))) E).
      - intros [E|[E|[]]].
        + exact (ids_ne_apart L iw ip bw bp _ _ _ _ _ LW LP EWa EPa NW NP (AW_ _ _ (or_introl eq_refl)) E).
        + exact (ids_ne_apart L (ds_self_blk ds) ip bS bp _ _ _ _ _ LS LP ES EPa NS NP (AS_ _ _ (or_intror (or_introl eq_refl))) E).
      - intros [E|[]].
        exact (ids_ne_apart L (ds_self_blk ds) iw bS bw _ _ _ _ _ LS LW ES EWa NS NW (AS_ _ _ (or_introl eq_refl)) E).
      - intros []. }
    exists S, (DSLayout.p_pending_buf p), (DSLayout.p_head p), (DSLayout.p_prev p), (DSLayout.p_window p).
    split; [apply ZiEndWalkPProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
    split; [exact PV0|]. split; [exact PV8|].
    split; [eapply cell_rw_C8h; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia]|].
    split; [eapply cell_rw_C4h; [exact CSTAT| exact WRS| lia| lia]|].
    split; [eapply cell_rw_C8h; [exact CPB| exact WRS| lia| lia]|].
    split; [eapply cell_rw_C8h; [exact CWN| exact WRS| lia| lia]|].
    split; [eapply cell_rw_C8h; [exact CPR| exact WRS| lia| lia]|].
    split; [eapply cell_rw_C8h; [exact CHD| exact WRS| lia| lia]|].
    split; [exact S0|]. split; [lia|]. split; [exact S8|].
    split; [exact CHK|]. split; [exact STR|].
    split; [exists bS; split; [exact LS|]; split; [exact ES| lia]|].
    split; [unfold hptr; rewrite EBi; exists bb; split; [exact LBb| exact EBa]|].
    split; [unfold hptr; rewrite EHi; exists bh; split; [exact LH| exact EHa]|].
    split; [unfold hptr; rewrite EPi; exists bp; split; [exact LP| exact EPa]|].
    split; [unfold hptr; rewrite EWi; exists bw; split; [exact LW| exact EWa]|].
    exact NDF.
  Qed.

  Lemma hptr_dptrZ : forall bl LBL ob P, hptr (LibBlkMap.bmap bl LBL) 0 ob P -> ZdEndWalk1ZU.dptr bl LBL ob P.
  Proof using. intros bl LBL [b|] P H; cbn in H |- *; [destruct H as (blk & E1 & E2); exists blk; rewrite Z.add_0_r in E2; auto| exact H]. Qed.

End B.

 
 
 
Lemma de_gz_in : forall ds b, In b (ZdEndWalk1ZU.de_frees ds) <-> In b (gz_def_blks ds).
Proof.
  intros ds b. unfold ZdEndWalk1ZU.de_frees, gz_def_blks, gz_oblk, oblk.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); cbn; tauto.
Qed.

Lemma existsb_eqb_iff : forall x l1 l2, (forall y, In y l1 <-> In y l2) -> existsb (N.eqb x) l1 = existsb (N.eqb x) l2.
Proof.
  intros x l1 l2 H.
  destruct (existsb (N.eqb x) l1) eqn:E1, (existsb (N.eqb x) l2) eqn:E2; try reflexivity; exfalso.
  - apply existsb_exists in E1. destruct E1 as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y.
    assert (T : existsb (N.eqb x) l2 = true) by (apply existsb_exists; exists x; split; [apply H; exact Hy| apply N.eqb_refl]).
    rewrite T in E2. discriminate E2.
  - apply existsb_exists in E2. destruct E2 as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y.
    assert (T : existsb (N.eqb x) l1 = true) by (apply existsb_exists; exists x; split; [apply H; exact Hy| apply N.eqb_refl]).
    rewrite T in E1. discriminate E1.
Qed.

 
 
 
 
Lemma dend_model : forall (d : DSZ) (ds : deflate_state) (z : ZIface.zstrm) st Q ms,
  Deflate.deflateStateCheck ds = false ->
  implM psegsS (zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0
                   (fun hk => Deflate.deflateEnd_m hk ds (ZIface.mkZCall [] 0 z)) d) st
    (fun r st' ms' => Q (tt, snd r) st' ms') ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) d) st Q ms.
Proof.
  intros d ds z st Q ms CHK H.
  set (mz := fun (G : Type) (zh : ZIface.zhooks G) =>
               ZIface.sbind (Deflate.deflateEnd_m zh ds (ZIface.mkZCall [] 0 z)) (fun _ => ZIface.sret tt)).
  change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) d)
    with (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => mz ZHooksS.zgS (ZHooksS.gh_z hk)) d).
  pose proof (ZdEndWalk1ZU.deflateEnd_run ZHooksD.req_zc ZHooksD.G0 ds (ZIface.mkZCall [] 0 z)
                (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) CHK) as RD.
  assert (NODENY : ZHooksS.has_deny (ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0 (mz zghost) d) = false).
  { unfold ZHooksSFacts.zlog, mz. cbv beta. unfold ZIface.sbind. cbv beta. rewrite RD. cbn [zg_log].
    rewrite app_nil_r. unfold ZLogFacts.dend_frees, ZLogFacts.ofree.
    destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity. }
  pose proof (zliftD_unit_tail ZHooksD.req_zc ZHooksD.G0 (fun hk => Deflate.deflateEnd_m hk ds (ZIface.mkZCall [] 0 z))
                d _ _ st Q ms RD H) as HZ.
  pose proof (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsS unit ZHooksD.req_zc ZHooksD.G0
                       (mz zghost) d st Q ms NODENY) HZ) as HZC.
  clear RD NODENY HZ H.
  destruct (ds_pending_buf_blk ds) eqn:E1, (ds_head_blk ds) eqn:E2, (ds_prev_blk ds) eqn:E3, (ds_window_blk ds) eqn:E4;
    (eapply (ZliftSKitP.zliftS_of_zc raw_malloc raw_free psegsS unit ZHooksD.G0 mz d tt);
     [ unfold mz, Deflate.deflateEnd_m; cbv beta; rewrite CHK; unfold Deflate.deflateEnd_core, Deflate.try_free;
       rewrite ?E1, ?E2, ?E3, ?E4; reflexivity
     | unfold mz, Deflate.deflateEnd_m; cbv beta; rewrite CHK; unfold Deflate.deflateEnd_core, Deflate.try_free;
       rewrite ?E1, ?E2, ?E3, ?E4; reflexivity
     | reflexivity| reflexivity| reflexivity| reflexivity| exact HZC ]).
Qed.

 
 
 
Section DEndP.
  Context {rc : runConstT}.

  Theorem dend_gz_spec_zSP : forall D, ZdEndWalk1ZP.DE_STACK_P <= D ->
    @GzCloseWCalleeS.dend_gz_spec_zS_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC AddrPS.f_deflateEnd D.
  Proof using.
    intros D HD. unfold GzCloseWCalleeS.dend_gz_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           pv z ds lo B A0 IR CHK IL LOC PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOCL & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    assert (EA0 : a0 = Z_to_bv 64 pv) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
     
    destruct LOC as (k & Ik & Kk1 & Kk2 & KNF).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR0 ltac:(apply in_or_app; right; exact Ik)) as KR.
    unfold RMalloc_iface.rblock_range in KR.
     
    destruct IR as (HA & SR).
    destruct (srep_dend_bytes ZRepP.HK_ZC m _ HA pv z ds ltac:(cbn; lia) SR)
      as (S & PB & HDp & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK' & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_ZC] in ZS, ES, DPB, DHD, DPR, DWN. rewrite Z.add_0_r in ES.
    assert (BS' : exists bS0, LibBlkMap.bmap (DState.d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; auto).
     
    assert (KIN : In k (LibBlkMap.lrems (ZdEndWalk1ZU.de_frees ds) (DState.d_blocks d) LBL)).
    { destruct (lrems_keep _ _ _ k HL0 HND NDF Ik) as [IN'|(b & Hb & Lb)]; [exact IN'|].
      exfalso. exact (KNF b (proj1 (de_gz_in ds b) Hb) Lb). }
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (DE0 : 0 <= ZdEndWalk1ZP.DE_STACK_P) by (vm_compute; discriminate).
     
    apply dend_model; [exact CHK|].
    pose proof (@ZdEndWalk1ZLP.dend_walkZPL_proof rc (ZcHookP.zc_zfree_raw_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e))
                  ZHooksD.req_zc) as E.
    unfold ZdEndWalk1ZLP.dend_walkZPL in E.
    eapply implM_mono.
    { eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc
                                         BrkKeepMalloc.brk_keeps_raw_free); [| exact HBRK].
      eapply E with (LB := LB) (LBL := LBL) (lo := lo) (ab := B)
                    (errv := Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) (S := S) (opq := 0)
                    (PB := PB) (HD := HDp) (PR := PR) (WN := WN).
      - exact HR0.
      - exact HL0.
      - exact HND.
      - exact HERR.
      - exact HAUX.
      - exact HMI.
      - exact HSTK.
      - exact HATL.
      - lia.
      - exact HSPB.
      - exact HB47.
      - reflexivity.
      - exact ZS.
      - exact PV0.
      - lia.
      - exact PV8.
      - right. right. exists k. split; [apply in_or_app; right; exact KIN| lia].
      - lia.
      - left. lia.
      - exact CS.
      - exact CST.
      - exact C16.
      - exact C96.
      - exact C112.
      - exact C120.
      - exact S0.
      - exact SH.
      - exact S8.
      - exact CHK.
      - exact STR.
      - exact BS'.
      - exact (hptr_dptrZ _ _ _ _ DPB).
      - exact (hptr_dptrZ _ _ _ _ DHD).
      - exact (hptr_dptrZ _ _ _ _ DPR).
      - exact (hptr_dptrZ _ _ _ _ DWN).
      - exact NDF. }
    intros [zr d'] st' ms' [POST BRK']. cbv beta iota in POST |- *.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    subst ms' d'.
    set (BL' := LibBlkMap.brems (ZdEndWalk1ZU.de_frees ds) (DState.d_blocks d)) in *.
    set (LBL' := LibBlkMap.lrems (ZdEndWalk1ZU.de_frees ds) (DState.d_blocks d) LBL) in *.
    destruct (dexit_fields d BL') as (DB & DT & DA & DSc & DC & DE).
    assert (AG : DrvAgree.magree psegsS
                   (fun a => RMalloc_iface.rclient_addr (LB ++ LBL') (bv_unsigned sp) a /\ ~ (pv + 56 <= a < pv + 64)) m m').
    { intros a Ha (Hc & Hx). exact (RP' a Ha Hc Hx). }
    unfold GzCloseCalleeS.callee_post. cbv beta iota.
    exists t0', t1', t2', (Z_to_bv 64 (zr_rc zr)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL'.
    split; [reflexivity|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      refine (conj _ (conj (conj HFRM BRK') (conj _ _))).
      - split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|].
        split; [exact HP'|].
        split; [rewrite DB; exact (LibBlkMap.lbl_rel_rems _ _ _ HL0)|].
        split.
        {  
          unfold PSpPres.rpres. intros a Ha Hcl Hx. apply RP'; [exact Ha| |].
          - destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; exact Hc1| right; left; exact Hc1|].
            apply in_app_or in Hkb. destruct Hkb as [HkbB|HkbL].
            + right. right. exists kb. split; [apply in_or_app; left; exact HkbB| exact Hr].
            + destruct (lrems_keep _ _ _ kb HL0 HND NDF HkbL) as [IN'|(b & Hb & Lb)].
              * right. right. exists kb. split; [apply in_or_app; right; exact IN'| exact Hr].
              * exfalso. apply Hx. left. left. exists b, kb. split; [exact (proj1 (de_gz_in ds b) Hb)|]. split; [exact Lb| exact Hr].
          - intros Hw. apply Hx. left. right. exact Hw. }
        split.
        {  
          rewrite DT.
          eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha. cbv beta.
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. split.
          - right. left. split; [clear - Ha; lia|].
            unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
              RMallocRep.RGOT_SSP. clear - Ha; lia.
          - intros Hw. lia. }
        split.
        {  
          rewrite DT. exact ERR'. }
        split.
        {  
          assert (SCH' : SchedRepS.sched_repS m' d).
          { eapply SchedRepS.sched_repS_magree; [exact AG| | exact HSCH]. intros a Ha. cbv beta.
            unfold SchedRepS.sched_fpS, DPSImg.PAEF_BLOCK, DPSImg.PAEF_EXT in Ha. split.
            - right. left. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia.
            - intros Hw. lia. }
          eapply GzCallConcP.gzc_sched_dstate; [exact SCH'| rewrite DSc; reflexivity| rewrite DA; reflexivity|
                                                rewrite DC; reflexivity]. }
         
        intros k' Hk'.
        destruct (lrems_keep _ _ _ k' HL0 HND NDF Hk') as [IN'|(b & Hb & Lb)]; [left; exact IN'| right].
        intros a Ha. left. exists b, k'. split; [exact (proj1 (de_gz_in ds b) Hb)|]. split; [exact Lb| exact Ha].
      - rewrite DB. exact (NoDup_brems _ _ HND).
      - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. rewrite DB, DA. split.
        + rewrite Forall_forall in *. intros x Hx. apply HID1. exact (brems_incl _ _ x Hx).
        + exact (NoDup_brems _ _ HID2). }
    split; [| exact I].
     
    unfold GzCloseCalleeS.freed_post.
    split; [exact DE|].
    split; [intros x; rewrite DB, (brems_lookup _ _ x HND), (existsb_eqb_iff x _ _ (de_gz_in ds)); reflexivity|].
    split.
    { intros k0 Hk0 Hn.
      destruct (lrems_keep _ _ _ k0 HL0 HND NDF Hk0) as [IN'|(b & Hb & Lb)]; [exact IN'|].
      exfalso. exact (Hn b (proj1 (de_gz_in ds b) Hb) Lb). }
    intros x k0 Hx Hm. rewrite DB.
    rewrite (LibBlkMap.bmap_rems _ _ _ x HND ltac:(intros Hin; apply Hx; exact (proj1 (de_gz_in ds x) Hin)) HL0).
    exact Hm.
  Qed.
End DEndP.
