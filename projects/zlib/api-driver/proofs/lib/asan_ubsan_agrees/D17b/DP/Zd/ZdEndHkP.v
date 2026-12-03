(** *                 the P twin of               , deflateEnd at a hook kind, srep-level (unit-d;          ,                     item 4).

    ZcHkStmtP.deflateEnd_hkP hk req is deflateEnd's contract over the representation (srep_def_h hk). It follows from
    the byte-level walk at that hook kind (            's ZdEndWalk1P.dend_walkP at the fa hooks, unit-d's
    ZdEndWalk1ZP.dend_walkZP at zlib's zcalloc / zcfree) by ONE bridge over hk, [srep_dend_bytes]. The bridge is the
    srep-to-bytes step KILL_DEF_U does inline (ZdKillU), at any hook kind:
    - the DEQs twin keeps the status and the five block ids;
    - zsrep's four cells are the walk's zs4 cells (opaque 0);
    - DS6u's strm / status / four array-pointer cells are rw cells inside the struct's writable range;
    - dsk_blocks names the five blocks (a live stream has all four arrays);
    - dsk_apart with dsizesU's positive sizes keeps the five ids distinct, which KILL_DEF_U took from the slot table.
    [deflateEnd_zcP] / [deflateEnd_faP] are the two instances. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP AddrP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiEndWalkPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiEndHkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdEndWalk1P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdEndWalk1ZP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1ZU.   (* image free: deq_eq, de_frees, dptr *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookP ZcHkStmtP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a state's array pointer at hook kind [hk]: NULL when it has no block, else the block's address plus hk's header *)
Definition hptr (L : N -> option block) (hdr : Z) (ob : option N) (P : Z) : Prop :=
  match ob with
  | Some b => exists blk, L b = Some blk /\ P = blk_addr blk + hdr
  | None => P = 0
  end.

(** two grants that are apart, both nonempty, name different ids *)
Lemma ids_ne_apart : forall (L : N -> option block) b1 b2 blk1 blk2 A1 A2 n1 n2 hdr,
  L b1 = Some blk1 -> L b2 = Some blk2 -> A1 = blk_addr blk1 + hdr -> A2 = blk_addr blk2 + hdr -> 0 < n1 -> 0 < n2 ->
  (A1 + n1 <= A2 \/ A2 + n2 <= A1) -> b1 <> b2.
Proof. intros L b1 b2 blk1 blk2 A1 A2 n1 n2 hdr H1 H2 E1 E2 N1 N2 AP E. subst b2. rewrite H1 in H2. injection H2 as <-. lia. Qed.

(** ZdRepP.all_apart: the head is apart from every later range, the tail is all apart *)
Lemma all_apart_in : forall a n r, ZdRepP.all_apart ((a, n) :: r) -> forall b k, In (b, k) r -> a + n <= b \/ b + k <= a.
Proof. intros a n r [F _] b k Hin. rewrite Forall_forall in F. exact (F (b, k) Hin). Qed.
Lemma all_apart_tl : forall x r, ZdRepP.all_apart (x :: r) -> ZdRepP.all_apart r.
Proof. intros [a n] r [_ T]. exact T. Qed.

Section B.
  Context {rc : runConstT}.

  (** ** The bridge: srep_def_h hk gives the walk's byte premises at hk's constants *)
  Theorem srep_dend_bytes : forall hk (m : mem) L HA pv z ds, 0 <= ZRepP.hk_hdr hk ->
    ZdRepP.srep_def_h hk m L HA pv z ds ->
    exists S PB HD PR WN,
      rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S (ZRepP.hk_za hk) (ZRepP.hk_zf hk) 0)
      /\ 0 < pv /\ pv mod 8 = 0
      /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 (ds_status ds))]
      /\ rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 PB)] /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 WN)]
      /\ rw_cells psegs m (S + 112) [C8 (Z_to_bv 64 PR)] /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 HD)]
      /\ 0 < S /\ S + 5968 <= 2^47 /\ S mod 8 = 0
      /\ Deflate.deflateStateCheck ds = false /\ -2^31 <= ds_status ds < 2^31
      /\ (exists bS, L (ds_self_blk ds) = Some bS /\ S = blk_addr bS + ZRepP.hk_hdr hk /\ S + 5968 <= blk_addr bS + blk_size bS)
      /\ hptr L (ZRepP.hk_hdr hk) (ds_pending_buf_blk ds) PB /\ hptr L (ZRepP.hk_hdr hk) (ds_head_blk ds) HD
      /\ hptr L (ZRepP.hk_hdr hk) (ds_prev_blk ds) PR /\ hptr L (ZRepP.hk_hdr hk) (ds_window_blk ds) WN
      /\ List.NoDup (ZdEndWalk1U.de_frees ds).
  Proof.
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
    assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
    assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
    rewrite ESF in LS. rewrite EW in EWi. rewrite EP in EPi. rewrite EH in EHi. rewrite EB in EBi. rewrite EST in STR.
    pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CSTAT.
    pose proof (DS6p.ds6p_pending_buf _ _ _ _ SC) as CPB. pose proof (DS6p.ds6p_window _ _ _ _ SC) as CWN.
    pose proof (DS6p.ds6p_prev _ _ _ _ SC) as CPR. pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD.
   
    rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CSTAT. rewrite EST in CSTAT.
    (* the five ids are distinct: their ranges are apart and nonempty *)
    assert (EF : ZdEndWalk1U.de_frees ds = [ib; ih; ip; iw; ds_self_blk ds])
      by (unfold ZdEndWalk1U.de_frees; rewrite EWi, EPi, EHi, EBi; reflexivity).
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
    assert (NDF : List.NoDup (ZdEndWalk1U.de_frees ds)).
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
    split; [eapply ZiEndHkP.cell_rw_C8h; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia]|].
    split; [eapply ZiEndHkP.cell_rw_C4h; [exact CSTAT| exact WRS| lia| lia]|].
    split; [eapply ZiEndHkP.cell_rw_C8h; [exact CPB| exact WRS| lia| lia]|].
    split; [eapply ZiEndHkP.cell_rw_C8h; [exact CWN| exact WRS| lia| lia]|].
    split; [eapply ZiEndHkP.cell_rw_C8h; [exact CPR| exact WRS| lia| lia]|].
    split; [eapply ZiEndHkP.cell_rw_C8h; [exact CHD| exact WRS| lia| lia]|].
    split; [exact S0|]. split; [lia|]. split; [exact S8|].
    split; [exact CHK|]. split; [exact STR|].
    split; [exists bS; split; [exact LS|]; split; [exact ES| lia]|].
    split; [unfold hptr; rewrite EBi; exists bb; split; [exact LBb| exact EBa]|].
    split; [unfold hptr; rewrite EHi; exists bh; split; [exact LH| exact EHa]|].
    split; [unfold hptr; rewrite EPi; exists bp; split; [exact LP| exact EPa]|].
    split; [unfold hptr; rewrite EWi; exists bw; split; [exact LW| exact EWa]|].
    exact NDF.
  Qed.

  Lemma hptr_dptrZ : forall bl LBL ob P, hptr (bmap bl LBL) 0 ob P -> ZdEndWalk1ZU.dptr bl LBL ob P.
  Proof. intros bl LBL [b|] P H; cbn in H |- *; [destruct H as (blk & E1 & E2); exists blk; rewrite Z.add_0_r in E2; auto| exact H]. Qed.

  (** ** The two instances *)
  Theorem deflateEnd_zcP : forall req, ZdEndWalk1ZP.dend_walkZP req -> ZcHkStmtP.deflateEnd_hkP ZRepP.HK_ZC req.
  Proof.
    intros req WALK. unfold ZcHkStmtP.deflateEnd_hkP.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA ds z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM PVR PVA PVS.
    destruct (srep_dend_bytes ZRepP.HK_ZC m _ HA pv z ds ltac:(cbn; lia) SR)
      as (S & PB & HD & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_ZC] in ZS, ES, DPB, DHD, DPR, DWN. rewrite Z.add_0_r in ES.
    assert (PVH : pv + 112 <= 2^47) by (unfold ZdStmtDP.ZSTRM_SIZE in PVA; lia).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; auto).
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv ds z pv S 0 PB HD PR WN HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PVA PVS
                CS CST C16 C96 C112 C120 S0 SH S8 CHK STR BS' (hptr_dptrZ _ _ _ _ DPB) (hptr_dptrZ _ _ _ _ DHD)
                (hptr_dptrZ _ _ _ _ DPR) (hptr_dptrZ _ _ _ _ DWN) NDF). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkPProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
    split; [exact EMS|]. split; [exact FRM|]. repeat (split; [eassumption|]).
    eapply rpres_weaken; [exact RP'| lia| intros b Hb; exact Hb| intros a Ha; cbv beta in *; lia].
  Qed.

  Theorem deflateEnd_faP : ZdEndWalk1P.dend_walkP -> ZcHkStmtP.deflateEnd_hkP ZRepP.HK_FA req_fa.
  Proof.
    intros WALK. unfold ZcHkStmtP.deflateEnd_hkP.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA ds z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM PVR PVA PVS.
    destruct (srep_dend_bytes ZRepP.HK_FA m _ HA pv z ds ltac:(cbn; unfold ZRepP.HOOK_HDR; lia) SR)
      as (S & PB & HD & PR & WN & ZS & PV0 & PV8 & CS & CST & C16 & C96 & C112 & C120 & S0 & SH & S8 & CHK & STR
          & (bS & BS & ES & RS) & DPB & DHD & DPR & DWN & NDF).
    cbn [ZRepP.hk_za ZRepP.hk_zf ZRepP.hk_hdr ZRepP.HK_FA] in ZS, ES, DPB, DHD, DPR, DWN.
    assert (PVH : pv + 112 <= 2^47) by (unfold ZdStmtDP.ZSTRM_SIZE in PVA; lia).
    assert (BS' : exists bS0, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS0 /\ S = blk_addr bS0 + HookP.HOOK_HDR
                              /\ S + 5968 <= blk_addr bS0 + blk_size bS0) by (exists bS; split; [exact BS| split; [unfold HookP.HOOK_HDR; unfold ZRepP.HOOK_HDR in ES; exact ES| exact RS]]).
    eapply implM_mono.
    { exact (WALK d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                lo ab errv ds z pv S 0 PB HD PR WN HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PVA PVS
                CS CST C16 C96 C112 C120 S0 SH S8 CHK STR BS' DPB DHD DPR DWN NDF). }
    intros [zr d'] s' ms' POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED' & HP' & SO' & MI' & ST' & ERR' & AUX' & ZS' & RP').
    apply ZiEndWalkPProof.zs4_cells_split in ZS'. destruct ZS' as (ZST' & _).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
    split; [exact EMS|]. split; [exact FRM|]. repeat (split; [eassumption|]).
    eapply rpres_weaken; [exact RP'| lia| intros b Hb; exact Hb| intros a Ha; cbv beta in *; lia].
  Qed.

  (** ** From free's contract alone (the walks' discharges) *)
  Theorem deflateEnd_zcP_ok : rfree_stmt -> ZcHkStmtP.deflateEnd_hkP ZRepP.HK_ZC req_zc.
  Proof. intros FREE. apply deflateEnd_zcP. exact (ZdEndWalk1ZP.dend_walkZP_proof (ZcHookP.zc_zfree_raw_ok FREE) req_zc). Qed.

  Theorem deflateEnd_faP_ok : rfree_stmt -> ZcHkStmtP.deflateEnd_hkP ZRepP.HK_FA req_fa.
  Proof. intros FREE. apply deflateEnd_faP. exact (ZdEndWalk1P.dend_walkP_proof (HookRawPProof.zfree_hook_raw_ok FREE)). Qed.
End B.
