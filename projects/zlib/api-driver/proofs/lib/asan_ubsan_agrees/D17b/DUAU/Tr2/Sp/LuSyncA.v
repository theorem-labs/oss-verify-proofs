(*                      (                        , A_refileIP's import closure; api r2         , lps         ): the AU KIT
                              = the RELABEL (                                      ; paths only) of            's placed
   ASan r2                           (0 replay lines). By hand: LibRepZiA stays the placed image-free
   D17b/DUA/Tr2/Sp/LibRepZiA (its one home,    ; the tool had re-pathed it to DUAU, where no copy exists). Same names
   and statements. LibRepZiA CHECK: its whole Require closure (67 modules,                      ) has no ASan image path
   (no AddrA / DAImg / DUA.Tr2 vocabulary) but its own location; so this D17b.DUA Require is not an r39 leak.
   The ASan header follows. *)
(*                        (              import chain,                   and       ; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/Sp/LuSyncA.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Sp/LuSyncA.v
   (0 replay lines; relabel changed nothing), with two edits by           's ONE-HOME        (         ): the nine LibRepU
   lemmas come from D17b/DUA/Tr2/Sp/LibRepZiA (fe4219f5; Require, qualified LibRepZiA.<name>; no LibRepU import), and the
   DEF_HDRP sentence of ztinvA_head_putS is cbn [zt_heads zt_set_heads], as in LibRepZiA.ztinv_head_put (r2's DU ZtInvU
   edition). Same names. *)
(*         (ASan arm 20's re-file after inflate, r0           ,          ): THE LIBRARY UPDATE for inflate's call, at
   LibRepA.librepAx over the concrete tables (DUA/ZtRepA): the slot re-filed over the grant (LU_REPLACE_A's form) AND
   the header record written back by the model's hd_put_sync (DUA/ZtSyncA.TREP_HEAD_PUT_SYNC_A, proved in
   DUA/ZtSyncPfA). The port of        's DU/Sp/U_infpush.lu_replace_sync / lu_replace_hd, piece for piece:
   - [ztinvA_head_putS] / [ztinvA_ibuf_putS]: LibRepU's ztinv_head_put / ztinv_ibuf_put at the ASan D-state (as
     LibRepAP restates ztinv_set);
   - [hfit_bufs_keptA]: the record still fits its caps (U_infpush.hfit_bufs_kept20);
   - [lu_replace_syncA]: LibRepAP.lu_replaceA's proof with the table written back; the footprint only shrinks
     (ZtSyncPfA.tfpA_put_sync_subA), so the apartness facts carry;
   - [lu_replace_hdA]: lu_replace_syncA, or LibRepAP.LU_REPLACE_A_ok when the stream names no header (id 0).
   The header's view and the record's fit are premises (the caller has both from the slot's zt_slot_okA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require LibRepZiA.   (* image-free (no ASan path); its one home,     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtLawsA ZtSyncA ZtSyncPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA LibRepAP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

(* ===================================================================== *)
(** ** the model invariant after the write-back                          *)
(* ===================================================================== *)
(** a view for a header no deflate stream names (LibRepU.ztinv_ibuf_put) *)
Lemma ztinvA_ibuf_putS : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB) Hid ND. zi_unfoldA.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (LibRepZiA.zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply LibRepZiA.zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| exact WB]].
    + intros e z ds Hin Hp C. destruct (LibRepZiA.zi_ib_update_keys_inv _ _ _ _ C) as [E|C'];
        [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right; apply LibRepZiA.zi_ib_update_keys_in; exact Gv].
    + exact IC.
Qed.

(** an inflate head rewritten in place keeps ztinv when the new record still fits its caps (LibRepU.ztinv_head_put) *)
Lemma ztinvA_head_putS : forall (d : DS) id g, ZtInvU.ztinv d -> In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g ->
  ZtInvU.ztinv (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g))).
Proof.
  intros d id g ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH) Hv FG.
  pose proof (zi_view_headA _ IB id Hv) as Hid.
  assert (KEYS : forall x, In x (map fst (hd_update (zt_heads (d_t d)) id g)) <-> In x (map fst (zt_heads (d_t d)))).
  { intros x; split; [intros Hx; destruct (LibRepZiA.zi_hd_update_ids _ _ _ _ Hx) as [->|H]; [exact Hid| exact H]
                     | apply LibRepZiA.zi_hd_update_ids_in]. }
  assert (NDF : forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
  { intros e z ds Hin Hp E. apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
  zi_unfoldA.
  cbn [sd_t d_t d_h zt_set_heads zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| exact N1]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) id g))) by (apply in_map; exact He).
    apply KEYS in Hx. apply in_map_iff in Hx. destruct Hx as (e' & Ee & He'). rewrite <- Ee. exact (proj1 (Forall_forall _ _) HF e' He'). }
  split; [intros k v Hk; apply KEYS; exact (IB k v Hk)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split; [exact RD| exact RI]| split; [exact IC| split; [exact WB|]]]]]]]].
  5: { intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads zt_set_heads]. rewrite LibRepZiA.zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply KEYS; exact Gin|]. rewrite LibRepZiA.zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right; apply KEYS; exact Gin].
  - intros e z st Hin Hp NZ. destruct (Z.eq_dec (is_head st) id) as [E|NE].
    + rewrite E, LibRepZiA.zi_hd_lookup_same. exact FG.
    + rewrite LibRepZiA.zi_hd_lookup_other by exact NE. exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. rewrite LibRepZiA.zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact (XL e z ds Hin Hp NZ).
Qed.

(** the write-back keeps the record fitting its caps (U_infpush.hfit_bufs_kept20) *)
Lemma hfit_bufs_keptA : forall g g', ZiHdKept.hfit g -> ZtSyncA.bufs_keptA g g' -> ZiHdKept.hfit g'.
Proof.
  intros g g' (F1 & F2 & F3) (K1 & K2 & K3 & C1 & C2 & C3). unfold ZiHdKept.hfit, ZiHdKept.bfit in *. unfold ZtSyncA.buf_keptA in *.
  rewrite C1, C2, C3.
  split; [| split].
  - destruct (gzh_extra g') as [l'|]; [| exact I]. destruct K1 as (l & E & L). rewrite E in F1. rewrite L. exact F1.
  - destruct (gzh_name g') as [l'|]; [| exact I]. destruct K2 as (l & E & L). rewrite E in F2. rewrite L. exact F2.
  - destruct (gzh_comment g') as [l'|]; [| exact I]. destruct K3 as (l & E & L). rewrite E in F3. rewrite L. exact F3.
Qed.

(** the model's hd_put_sync on the D-state (       's A_refileIPS.hput_syncA, as a table function) *)
Definition hput_tA (t : zt) (id : Z) (g : gz_header) : zt := if id =? 0 then t else ZtSyncA.put_syncA t id g.

(* ===================================================================== *)
(** ** THE UPDATE                                                        *)
(* ===================================================================== *)
Section LuSync.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis REPL : rep_lawsA srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA.
  #[local] Notation LX := (librepAx srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Notation SR := (slot_repA srep_defA srep_infA).

  (** LU_REPLACE_A for inflate's call: the slot re-filed over the grant AND the header written back *)
  Lemma lu_replace_syncA : forall m m' (d : DS) ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3) id g',
      LX m d ps LA LBL HA -> (i < 16)%nat -> ZtLawsA.ihdr_apartA LA ->
      (* the header has a view (the slot's zt_slot_okA), and the record still fits its caps *)
      In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g' ->
      ZtSyncA.bufs_keptA (hd_lookup (zt_heads (d_t d)) id) g' -> ZtRepA.head_repA m' LA HA (id, g') ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a
                            \/ (ZtRepA.tfpA (d_t d) LA HA a
                                /\ forall r, In r (ZtRepA.head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r))
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      SR m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> ZtRepA.tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (ZtSyncA.put_syncA (d_t d) id g') e' ->
      bytes_tfp_newA (ZtRepA.tfpA (d_t d) LA HA) pv' e' ->
      LX m' (sd_blocks (sd_h (sd_t d (ZtSyncA.put_syncA (d_t d) id g')) (set_nth i (d_h d) e')) (nb ++ d_blocks d))
        (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' nb NL id g' (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi IAP Hv FG BK HR Hnb Hfresh Hperm AG SR' APn NW ZOK BTn.
    destruct REPL as (SDF & SIF & SDM & SIM & _).
    pose proof ZI as (_ & IB & _).
    pose proof (zi_view_headA _ IB id Hv) as Hid.
    set (t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g')).
    assert (NDF : forall e z ds, In e (d_h (sd_t d t1)) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
    { intros e z ds Hin Hp E. pose proof ZI as (_ & _ & _ & _ & _ & _ & _ & (RD & _) & _). apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
    pose proof (ztinvA_ibuf_putS (sd_t d t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) g') (ztinvA_head_putS d id g' ZI Hv FG)
                  (LibRepZiA.zi_hd_update_ids_in _ _ _ _ Hid) NDF) as ZI1.
    assert (ZI2 : ZtInvU.ztinv (sd_t d (ZtSyncA.put_syncA (d_t d) id g'))) by (eapply ztinvA_ext; [| | exact ZI1]; reflexivity).
    pose proof (ztinvA_set _ i e' ZI2 ZOK) as ZI'. clearbody t1.
    assert (SUB : forall a, ZtRepA.tfpA (ZtSyncA.put_syncA (d_t d) id g') LA HA a -> ZtRepA.tfpA (d_t d) LA HA a)
      by (intros a; exact (ZtSyncPfA.tfpA_put_sync_subA m (d_t d) LA HA id g' a TR Hid BK)).
    unfold librepAx. cbn [d_t d_blocks d_h sd_h sd_blocks sd_t]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|]]]]]]]].
    - assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    rw_cells psegs m' X cs).
      { intros X cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - eapply ZtSyncPfA.trepA_head_put_sync_ok; [exact TR| exact IAP| exact Hid| intros _; exact Hv| exact BK| exact HR|].
      intros a Ha0 Ha. apply (AG a Ha0). right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply (slot_repA_map srep_defA srep_infA SDM SIM).
        * eapply (slot_repA_frame srep_defA srep_infA SDF SIF); [apply SL; exact Hj|].
          intros a Ha0 Ha. apply (AG a Ha0). right; right. exists j. auto.
        * intros b Hb. apply (bmapA_app_new nb NL (d_blocks d) LBL b Hnb). intros Hin.
          destruct (proj1 (in_map_iff fst (d_blocks d) b) (slot_ids_inA _ _ j b PM Hb)) as (x & Ex & Hx).
          exact (Hfresh b x Hin Hx Ex).
    - apply lbl_relA_app; [exact Hnb| exact LB].
    - rewrite map_app. pose proof (slots_blksA_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blksA (h_p (nth i (d_h d) h_empty))) in *.
      assert (Q : Permutation (slots_blksA (set_nth i (d_h d) e') ++ OB) ((map fst nb ++ slots_blksA (d_h d)) ++ OB)).
      { etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; symmetry; exact Hperm|].
        rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [| symmetry; exact Q]. apply Permutation_app_head. exact PM.
    - intros j a Hj HLj Hs Ht. apply SUB in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. rewrite nth_set_nth_same in Hs by lia. exact (APn HLj a Hs Ht).
      + rewrite nth_set_nth_other in HLj by exact NE. rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs Ht).
    - split; [apply words_apartA_set; [exact DW| exact H16| exact P16| exact NW]|].
      split; [eapply ztinvA_ext; [| | exact ZI']; reflexivity|].
      intros j a bs Hj HBj Hs Ht. apply SUB in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_newA in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs Ht).
      + rewrite nth_set_nth_other in HBj by exact NE. rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs Ht).
  Qed.

  (** lu_replace_syncA, or LU_REPLACE_A when the stream names no header (id 0: hd_put_sync changes nothing) *)
  Lemma lu_replace_hdA : forall m m' (d : DS) ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3) id g',
      LX m d ps LA LBL HA -> (i < 16)%nat -> ZtLawsA.ihdr_apartA LA ->
      (id <> 0 -> In id (map fst (zt_ibufs (d_t d))) /\ ZiHdKept.hfit g'
                  /\ ZtSyncA.bufs_keptA (hd_lookup (zt_heads (d_t d)) id) g' /\ ZtRepA.head_repA m' LA HA (id, g')) ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a
                            \/ (ZtRepA.tfpA (d_t d) LA HA a
                                /\ (id <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)))
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      SR m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> ZtRepA.tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (hput_tA (d_t d) id g') e' ->
      bytes_tfp_newA (ZtRepA.tfpA (d_t d) LA HA) pv' e' ->
      LX m' (sd_blocks (sd_h (sd_t d (hput_tA (d_t d) id g')) (set_nth i (d_h d) e')) (nb ++ d_blocks d))
        (set_nth i ps pv') LA (NL ++ LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' nb NL id g' LR Hi IAP HD Hnb Hfresh Hperm AG SR' APn NW ZOK BTn.
    unfold hput_tA in *. destruct (Z.eqb_spec id 0) as [E0|N0].
    - assert (AG0 : keepsA m m' (fun a => statics_rngA a \/ ZtRepA.tfpA (d_t d) LA HA a
                     \/ (exists j, (j < 16)%nat /\ j <> i
                                   /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a))).
      { intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [X|[X|X]];
          [left; exact X| right; left; split; [exact X| intros NZ; exfalso; exact (NZ E0)]| right; right; exact X]. }
      subst id.
      pose proof (LU_REPLACE_A_ok srep_defA srep_infA ZtRepA.trepA ZtRepA.tfpA REPL m m' d ps LA LBL HA i e' pv' nb NL LR Hi Hnb
                    Hfresh Hperm AG0 SR' APn NW ZOK BTn) as LS.
      eapply lrx_vmA; [exact LS| | |]; destruct d; reflexivity.
    - destruct (HD N0) as (Hv & FG & BK & HR).
      refine (lu_replace_syncA m m' d ps LA LBL HA i e' pv' nb NL id g' LR Hi IAP Hv FG BK HR Hnb Hfresh Hperm _ SR' APn NW ZOK BTn).
      intros a Ha0 Ha. apply (AG a Ha0).
      destruct Ha as [X|[(X & Y)|X]]; [left; exact X| right; left; split; [exact X| intros _; exact Y]| right; right; exact X].
  Qed.
End LuSync.
