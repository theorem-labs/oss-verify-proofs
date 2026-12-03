(*           for        (claim                ;    ,    ,    ,    )            (api r2          UBSAN, lps         ):
                             = the UBSan (DU) twin of          's plain                           (draft md5         ; 11-15 w2
   D17b/DP/Sp/A_pendCP.v,        ), same module and lemma names (   ), every statement and proof the plain text's. Users: the DU
   copy / init call-site proofs (du/dcopy_call_site_r2, du/icopy_call_site_r2,       ).
   The substitutions, and only these (tools/mk_pendCP_du.sed):
   - image modules D17b.DP {DPImg, RMalloc*, StdioFiles, RDriver_iface, RMalloc_ifaceP, AddrP} -> the D17b.DU twins (AddrU);
   - D17b.DP.Tr2.{PSpFrame, ArmStmtP, LibRepP} -> D17b.DU.Tr2.{PSpFrame, ArmStmtP, LibRepP} (DU LibRepP:           fae5162c);
   - D17b.DP.Tr2.Sp.{PA_fr_lib, PA_lib, PA_minv, PA_supd, A_closeXP, A_hputLP} -> the D17b.DU.Tr2.Sp twins;
   - D17b.DP.Sp.PSpPres (rpres) -> D17b.DU.Sp.USpPres (its 11-15 UBSan twin);
   - the hook cells: ZdStmtDP.hook_XP (D17b/DP/Tr2/Sp/ZdStmtDP.v l.60) -> HookU.hook_X (D17b/DU/Tr2/Sp/HookU.v l.62,       ;
     the same two ranges: PAEF_BLOCK + 8 .. + 12 and the fa_n cell, through AddrU).
   NOT BUILT until D17b/DU/Tr2/Sp/{HookU, A_closeXP, A_hputLP} are in       (A_closeXP:          ; A_hputLP: no claim yet). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_supd A_closeXP A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the arena's head block is a library block once the list has four (A_sites.head_in_lib_arena, restated) *)
Lemma head_in_lib_arena : forall (b : block) LA, (4 <= length (b :: LA))%nat -> In b (lib_arena (b :: LA)).
Proof.
  intros b LA HL. unfold lib_arena. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|k]]] eqn:E; try lia. replace (S (S (S (S k))) - 3)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.
(** ... and a payload block once the list has five (A_sites.head_in_pay_arena, restated; LibRepP rev2) *)
Lemma head_in_pay_arena : forall (b : block) LA, (5 <= length (b :: LA))%nat -> In b (pay_arena (b :: LA)).
Proof.
  intros b LA HL. unfold pay_arena. cbn [length] in HL |- *.
  destruct (length LA) as [|[|[|[|k]]]] eqn:E; try lia. replace (S (S (S (S (S k)))) - 4)%nat with (S k) by lia. cbn. left. reflexivity.
Qed.

Section PendG.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** dsl.c's statics are client image addresses apart from the hook's cells *)
  Lemma statics_client : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 ->
    0 <= a < 2^64 /\ AddrU.seg2_lo <= a < AddrU.img_hi /\ ~ ralloc_static a /\ ~ HookU.hook_X a /\ AddrU.img_lo <= a.
  Proof. intros a Ha. unfold PDSL_STATICS, ralloc_static, HookU.hook_X, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK in *. lia. Qed.

  (** WHAT A CALL WRITING THE HEAD BLOCK'S PAYLOAD AND THE HOOK CELLS LEAVES OF THE REPRESENTATION (at the grown list) *)
  Lemma call_agree : forall F st m m' (blk : block) LA0 LBL HA (d : DS) ps sp pv,
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d ps LA0 LBL HA ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ HookU.hook_X a) m m' ->
    (forall a, lib_fp tfp d ps (blk :: LA0) LBL HA a -> m' (wa a) = m (wa a))
    /\ (forall a, fp_strm pv a -> tfp (d_t d) (blk :: LA0) HA a -> False)
    /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv).
  Proof.
    intros F st m m' blk LA0 LBL HA d ps sp pv HP LX Epv Hsz PR.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    set (L := ac_lb F ++ (blk :: LA0) ++ LBL) in *.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INB : In blk L) by (unfold L; apply in_or_app; right; left; reflexivity).
    assert (INX : forall B, In B LA0 \/ In B LBL -> In B L).
    { intros B [HB|HB]; unfold L; apply in_or_app; right; right; apply in_or_app; [left| right]; exact HB. }
    assert (IDX : forall B, In B LA0 \/ In B LBL -> blk_id blk <> blk_id B).
    { intros B HB. apply (ids_apart_parts (ac_lb F) [blk] (LA0 ++ LBL)); [unfold L in ND; exact ND| left; reflexivity| apply in_or_app; exact HB]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (G1 & G2 & G3 & G4 & G5).
    (* an address of a block of LA0 / LBL: client, apart from the head block, not a hook cell *)
    assert (BLK : forall B a, In B LA0 \/ In B LBL -> blk_addr B <= a < blk_addr B + blk_size B ->
              m' (wa a) = m (wa a) /\ ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros B a HB Ha. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INX B HB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      pose proof (rheap_apart st L m B blk a HP (INX B HB) INB (not_eq_sym (IDX B HB)) Ha) as NB.
      split; [| exact NB].
      refine (proj1 (PR a ltac:(lia) _ _)); [right; right; exists B; split; [exact (INX B HB)| exact Ha]|].
      intros [X|X]; [apply NB; lia| pose proof (hook_X_img a X) as (_ & HI); lia]. }
    (* dsl.c's statics: client image, apart from the head block *)
    assert (STA : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> m' (wa a) = m (wa a) /\ ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros a Ha. destruct (statics_client a Ha) as (S1 & S2 & S3 & S4 & S5). split; [| lia].
      refine (proj1 (PR a S1 _ _)); [right; left; split; [exact S2| exact S3]|]. intros [X|X]; [lia| exact (S4 X)]. }
    pose proof (LibRepP.lux_trep LX) as TR. pose proof (LibRepP.lux_slot_rep LX) as SL. pose proof (LibRepP.lux_la3 LX) as HL.
    (* trep's footprint at the grown list lies in the statics or in a block of the old list *)
    assert (TFP : forall a, tfp (d_t d) (blk :: LA0) HA a ->
              (PDSL_STATICS <= a < PDSL_STATICS + 88) \/ exists B, In B LA0 /\ blk_addr B <= a < blk_addr B + blk_size B).
    { intros a Ha. destruct (trep_arena _ _ _ _ blk TR HL) as [_ SUB].
      destruct (trep_fp _ _ _ _ _ TR (SUB a Ha)) as [Hi|(B & HB & Hr)]; [left; unfold ihdr_range in Hi; lia| right; exists B; split; [apply lib_arena_sub; exact HB| exact Hr]]. }
    (* a slot's footprint lies in a block of the old list or of the library's *)
    assert (SLT : forall j a, (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
              exists B, (In B LA0 \/ In B LBL) /\ blk_addr B <= a < blk_addr B + blk_size B).
    { intros j a Hj Hs. pose proof (SL j Hj) as SR. eapply slot_rep_blk in SR; [| exact (slot_fp_some _ _ _ _ Hs)].
      destruct SR as (B & n & HB & Ew & Rn & Hn & FP). destruct (FP a Hs) as [Ha|(b' & B' & Hb' & EB' & Ra')].
      - exists B. split; [left; apply lib_arena_sub; exact HB| lia].
      - exists B'. split; [right; eapply bmap_In; exact EB'| exact Ra']. }
    split; [| split].
    - intros a [Ha|[Ha|(j & Hj & Hs)]].
      + exact (proj1 (STA a ltac:(lia))).
      + destruct (TFP a Ha) as [Hs|(B & HB & Hr)]; [exact (proj1 (STA a Hs))| exact (proj1 (BLK B a (or_introl HB) Hr))].
      + destruct (SLT j a Hj Hs) as (B & HB & Hr). exact (proj1 (BLK B a HB Hr)).
    - intros a Hs Ht. unfold fp_strm in Hs. change (Z.of_N SIZEOF_z_stream) with 112 in Hs.
      destruct (TFP a Ht) as [Hi|(B & HB & Hr)].
      + destruct (STA a Hi) as [_ NB]. apply NB. lia.
      + destruct (BLK B a (or_introl HB) Hr) as [_ NB]. apply NB. lia.
    - intros j Hj HN E. pose proof (SL j Hj) as SR. eapply slot_rep_blk in SR; [| exact HN].
      destruct SR as (B & n & HB & Ew & Rn & Hn & _).
      assert (RB : blk_addr B <= blk_addr B < blk_addr B + blk_size B) by lia.
      destruct (BLK B (blk_addr B) (or_introl (lib_arena_sub _ _ HB)) RB) as [_ NB]. apply NB. lia.
  Qed.

  (** the call's footprint inside the head block's payload is library domain *)
  Lemma head_libdom : forall (blk : block) LA0 LBL pv, (3 <= length LA0)%nat -> pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    libdom (blk :: LA0) LBL (fun a => pv <= a < pv + 112).
  Proof.
    intros blk LA0 LBL pv HL Epv Hsz a Ha. right. exists blk. split; [apply head_in_lib_arena; cbn [length]; lia| lia].
  Qed.
  Lemma rpres_call_up : forall F (blk : block) LA0 LBL sp pv m m',
    sp <= ac_sp F -> rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ HookU.hook_X a) m m' ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) (fun a => pv <= a < pv + 112)) m m'.
  Proof.
    intros F blk LA0 LBL sp pv m m' SPS PR. eapply rpres_weaken; [exact PR| exact SPS| intros b Hb; exact Hb|].
    intros a [Ha|Ha]; [left; right; exact Ha| right; exact Ha].
  Qed.

  (** THE CLOSE AFTER A GRANTING INIT / COPY CALL: the opened relation before the call (the representation at the list before
      the grant), the call's facts, the grants and the new stream's representation -> the pending relation *)
  Lemma pend_close : forall F (d d' : DS) st st' m m' (c : vmc) (blk : block) LA0 LBL HA (o : DslZlib.zobj) (pv n sp : Z)
      (nb : list (N * (bptr * Z))) (NL : list block) (errv' : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) (blk :: LA0) -> scratch_ok m d (blk :: LA0) ->
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d (pws c) LA0 LBL HA ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    sp <= ac_sp F -> rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ HookU.hook_X a) m m' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st -> PCONSTS_any F m' ->   (* Orig/: the band, from the caller (PA_hnO.pconsts_rpresO) *)
    RHEAP st' (ac_lb F ++ (blk :: LA0) ++ NL ++ LBL) m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = nb ++ d_blocks d -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    lbl_rel nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blks (Some o)) ->
    srep_of srep_def srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv o ->
    zt_obj_ok (d_t d) o n ->   (* P revision 3 (          , GZNUL_P): ztinv (a fresh stream: gzhead / is_head 0); E7.0f: at the hput's n *)
    MemInvPc (librepPend srep_def srep_inf trep tfp o pv n nb) hpP F d' st' m' c.
  Proof.
    intros F d d' st st' m m' c blk LA0 LBL HA o pv n sp nb NL errv' AOK V REL WF CH SCR HP LX PAY CFG IB1 IB2 IB3 UP UR SO Epv Hsz
           SPS PR MI' ST' HSO BAND' HP' ALLOCINJ' ERR' AUX' V' REL' WF' Eh Et Eb Ea Ep Ec LRn FRS LP PM SR ZO.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (call_agree F st m m' blk LA0 LBL HA d (pws c) sp pv HP LX Epv Hsz PR) as (AG & TA & DW).
    pose proof (LibRepP.lux_la3 LX) as HL. pose proof (LibRepP.lux_la4 LX) as HL4.
    assert (LX1 : LIBX m d (pws c) (blk :: LA0) LBL HA) by (eapply lrx_arena; first [exact LX| exact trep_arena]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    assert (IA : in_lib_arena (blk :: LA0) pv (Z.of_N SIZEOF_z_stream)).
    { exists blk. split; [apply head_in_pay_arena; cbn [length]; lia|]. split; [exact Epv|]. change (Z.of_N SIZEOF_z_stream) with 112. exact Hsz. }
    assert (PVR : 0 < pv < 2^64) by lia.
    assert (LRP : librepPend srep_def srep_inf trep tfp o pv n nb m' d' (pws c) (blk :: LA0) (NL ++ LBL)).
    { eapply pend_intro;
        first [exact LX1| exact AG| exact LRn| exact FRS| exact LP| exact PM| exact IA| exact PVR| exact SR| exact TA| exact DW| exact ZO| exact Eh| exact Et| exact Eb
              | exact srep_def_frame| exact srep_inf_frame| exact trep_frame]. }
    eapply (minvc_close_hookX (librepPend srep_def srep_inf trep tfp o pv n nb) hpP F d d' st st' m m' (fun a => pv <= a < pv + 112) c c (blk :: LA0) LBL (NL ++ LBL) errv');
      first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact UP| exact UR| exact SO| exact AOK
            | exact (rpres_call_up F blk LA0 LBL sp pv m m' SPS PR)| exact (head_libdom blk LA0 LBL pv HL Epv Hsz)
            | exact MI'| exact ST'| exact HSO| exact BAND'| exact HP'| exact ALLOCINJ'| exact ERR'| exact AUX'| exact LRP| exact V'| exact REL'| exact WF'| reflexivity
            | exact Ea| exact Et| exact Ep| exact Ec].
  Qed.

  (** the same call, failed (no grant): the ordinary relation *)
  Lemma plain_close : forall F (d d' : DS) st st' m m' (c : vmc) (blk : block) LA0 LBL HA (pv sp : Z) (errv' : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) (blk :: LA0) -> scratch_ok m d (blk :: LA0) ->
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> LIBX m d (pws c) LA0 LBL HA ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk ->
    sp <= ac_sp F -> rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ HookU.hook_X a) m m' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st -> PCONSTS_any F m' ->   (* Orig/: the band, from the caller (PA_hnO.pconsts_rpresO) *)
    RHEAP st' (ac_lb F ++ (blk :: LA0) ++ LBL) m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    MemInvPc LIB hpP F d' st' m' c.
  Proof.
    intros F d d' st st' m m' c blk LA0 LBL HA pv sp errv' AOK V REL WF CH SCR HP LX PAY CFG IB1 IB2 IB3 UP UR SO Epv Hsz
           SPS PR MI' ST' HSO BAND' HP' ALLOCINJ' ERR' AUX' V' REL' WF' Eh Et Eb Ea Ep Ec.
    destruct (call_agree F st m m' blk LA0 LBL HA d (pws c) sp pv HP LX Epv Hsz PR) as (AG & _ & _).
    pose proof (LibRepP.lux_la3 LX) as HL. pose proof (LibRepP.lux_la4 LX) as HL4.
    assert (LX1 : LIBX m d (pws c) (blk :: LA0) LBL HA) by (eapply lrx_arena; first [exact LX| exact trep_arena]).
    assert (LR' : LIB m' d' (pws c) (blk :: LA0) LBL).
    { exists HA. eapply lrx_vm; [eapply (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame); [exact LX1| exact AG]| exact Eh| exact Et| exact Eb]. }
    eapply (minvc_close_hookX LIB hpP F d d' st st' m m' (fun a => pv <= a < pv + 112) c c (blk :: LA0) LBL LBL errv');
      first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact UP| exact UR| exact SO| exact AOK
            | exact (rpres_call_up F blk LA0 LBL sp pv m m' SPS PR)| exact (head_libdom blk LA0 LBL pv HL Epv Hsz)
            | exact MI'| exact ST'| exact HSO| exact BAND'| exact HP'| exact ALLOCINJ'| exact ERR'| exact AUX'| exact LR'| exact V'| exact REL'| exact WF'| reflexivity
            | exact Ea| exact Et| exact Ep| exact Ec].
  Qed.
End PendG.
