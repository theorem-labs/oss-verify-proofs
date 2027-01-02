(*                               (                              ; the split agreed with           /                 ;       
       /     ):                           = the UBSan twin of          's                           (        ; itself the 11-15
   w2 D17b/DP/Sp/A_hdnewO.v, plain tactics, over the r2 vocabulary; 11-15 has no UBSan text): THE PROOF of HDNEW
   (D17b/DU/Tr2/Sp/A_hdnewO_stmt.hd_new_site_stmtO) at the concrete tables ZtRepU.trep / tfp. ONLY its imports moved to the
   DU vocabulary (D17b/DP AddrP, DPImg, RMalloc*, StdioFiles, RDriver_iface, RMalloc_ifaceP -> D17b/DU; D17b/DP/Tr2 PSpFrame,
   ArmStmtP, LibRepP -> D17b/DU/Tr2; D17b/DP/Tr2/Sp ZtRepP, ZtLawsP, LuNewHeadP, A_hdnewO_stmt -> D17b/DU/Tr2/Sp ZtRepU,
   ZtLawsU, LuNewHeadP, A_hdnewO_stmt, also in the qualified names); statements, proofs and names unchanged. Section
   hypotheses = the 11-15 ones (srep_def_frame, srep_inf_frame, srep_def_HA, srep_inf_HA, trep_frame at ZtRepU, NEW_HEAD :
   ZtLawsU.TREP_NEW_HEAD, discharged by D17b/DU/Tr2/Sp/ZtLawsPfU.trep_new_head_ok e133e8d2). Tool                     
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hdnewO. *)
(*        (seat of             )           , a trial text in my own tree F/trial/tf4, UNREAD: THE PROOF OF THE
   HEADER-NODE SITE on the ORIGINAL (no-patch) plain image, at the concrete tables: [hd_new_siteO] proves
   A_hdnewO_stmt.hd_new_site_stmtO at trep := Orig/DP/ZtRepU.trep, tfp := ZtRepU.tfp (the site is mine whole by
               's word passed by              at          ;         reads; plain arm 18 cites the same name).
   THE PROOF: mmap-port's library law Orig/DP/LuNewHeadP.lu_new_head (in tf4: MY TRIAL EDITION b4t1          of its
   text         , which is red in round o14 at l.255 since r2b's librepPx gained its last conjunct DEF_BLK; two
   changes in that proof, no statement moved) with the packaging in the order of        's superseded
   Orig/DP/Sp/A8P_newhd.a8_newheadP (read; not cited): the header map grows at the new id and its three buffer keys
   ([ha_newO]); the struct's cells give ZtRepU.gzh_cells; each buffer gives ZtRepU.obuf_ptr / obuf_cells; the new
   record's ranges are pairwise apart and inside the new blocks, and the new blocks are apart from the old arena's,
   by RHEAP's block facts; LibRepP.lux_ztinv gives the model invariant the law asks; one memory, so the law's frame
   premise is trivial.
   SECTION HYPOTHESES, ALL LAWS OF THE REPRESENTATION (LuNewHeadP's own six, word for word): srep_def_frame,
   srep_inf_frame (LibRepP's frame laws); srep_def_HA (discharge Orig.DP.Zd.ZdLawsP.srep_def_HA_at_ok), srep_inf_HA
   (Orig.DP.Zi.ZiLawsP.srep_inf_HA_at_ok); trep_frame at ZtRepP (Orig.DP.ZtRepLawsU.trep_frame_ok); NEW_HEAD :
   ZtLawsU.TREP_NEW_HEAD (Orig.DP.ZtLawsPfU.trep_new_head_ok). No hypothesis about an arm's state.
   r0. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtLawsU LuNewHeadP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import A_hdnewO_stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small facts                                                      *)
(* ===================================================================== *)
(** a block of the new prefix is a payload block of the grown arena (the four scratch blocks stay last) *)
Lemma in_pre_pay_arenaO : forall (pre LA : list block) b, In b pre -> (4 <= length LA)%nat -> In b (pay_arena (pre ++ LA)).
Proof.
  intros pre LA b Hb L4. unfold pay_arena. rewrite length_app.
  replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.

Lemma nodup_app_disjO {A} : forall (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND]. destruct H1 as [<-|H1].
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND H1 H2).
Qed.

Lemma nodup_ids_injO : forall (L : list block) b1 b2, List.NoDup (map blk_id L) -> In b1 L -> In b2 L -> blk_id b1 = blk_id b2 -> b1 = b2.
Proof.
  induction L as [|x L IH]; intros b1 b2 ND H1 H2 E; [destruct H1|].
  cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct H1 as [<-|H1], H2 as [<-|H2].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact H2.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact H1.
  - exact (IH b1 b2 ND H1 H2 E).
Qed.

Lemma ranges_apart_le1O : forall rs : list (Z * Z), (length rs <= 1)%nat -> ZtRepU.ranges_apart rs.
Proof.
  intros rs L i j a b NE Hi Hj. exfalso.
  assert (Li : (i < length rs)%nat) by (apply nth_error_Some; rewrite Hi; discriminate).
  assert (Lj : (j < length rs)%nat) by (apply nth_error_Some; rewrite Hj; discriminate). lia.
Qed.

Lemma obuf_range_le1O : forall HA key o, (length (ZtRepU.obuf_range HA key o) <= 1)%nat.
Proof. intros HA key [l|]; unfold ZtRepU.obuf_range; [destruct (HA key); cbn [length]; lia| cbn [length]; lia]. Qed.

Lemma hd_lookup_snocO : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) -> hd_lookup (l ++ [(id, g)]) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g NI; cbn [app hd_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - cbn [map fst In] in NI. rewrite (proj2 (Z.eqb_neq i id)) by tauto. apply IH. tauto.
Qed.

(** the header map with the new id's keys: the struct's address, and each buffer's address where the record has it *)
Definition ha_newO (HA : Z -> option Z) (hid h : Z) (g : gz_header) (pe pn pc : Z) : Z -> option Z :=
  fun k => if k =? hid then Some h
           else if k =? ZtRepU.hkey hid 1 then match gzh_extra g with Some _ => Some pe | None => HA k end
           else if k =? ZtRepU.hkey hid 2 then match gzh_name g with Some _ => Some pn | None => HA k end
           else if k =? ZtRepU.hkey hid 3 then match gzh_comment g with Some _ => Some pc | None => HA k end
           else HA k.

Lemma obuf_ptr_ofO : forall m pre (HA' : Z -> option Z) key o b p,
  hbufO m pre o b p -> (forall l, o = Some l -> HA' key = Some p) -> ZtRepU.obuf_ptr HA' key o p.
Proof. intros m pre HA' key [l|] b p HB HK; unfold ZtRepU.obuf_ptr; [exact (HK l eq_refl)| exact HB]. Qed.

(** a buffer's range, when the record has the buffer: inside its block's payload *)
Lemma obuf_range_inO : forall m pre (HA' : Z -> option Z) key o b p r,
  hbufO m pre o b p -> (forall l, o = Some l -> HA' key = Some p) -> In r (ZtRepU.obuf_range HA' key o) ->
  o <> None /\ In b pre /\ blk_addr b + 16 <= fst r /\ fst r + snd r <= blk_addr b + blk_size b.
Proof.
  intros m pre HA' key [l|] b p r HB HK Hr; [| cbn in Hr; destruct Hr].
  unfold hbufO in HB. destruct HB as (INb & EP & SZ & _). unfold ZtRepU.obuf_range in Hr. rewrite (HK l eq_refl) in Hr.
  destruct Hr as [<-|[]]. split; [discriminate|]. split; [exact INb|]. cbn [fst snd]. lia.
Qed.

Section HdNewO.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  (** LuNewHeadP's Section hypotheses, word for word *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_HA : forall m L HA HA' pv z ds, srep_def m L HA pv z ds ->
      HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
  Hypothesis srep_inf_HA : forall m L HA HA' pv z st, srep_inf m L HA pv z st ->
      HA' (is_head st) = HA (is_head st) -> srep_inf m L HA' pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, ZtRepU.trep m t LA HA ->
      (forall a, ZtRepU.tfp t LA HA a -> m' (wa a) = m (wa a)) -> ZtRepU.trep m' t LA HA.
  Hypothesis NEW_HEAD : ZtLawsU.TREP_NEW_HEAD.

  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

  (** a block of the new prefix lies apart from every block of the old arena *)
  Lemma pre_apartO : forall st (LB pre LA LBL : list block) m b b', RHEAP st (LB ++ (pre ++ LA) ++ LBL) m -> In b pre -> In b' LA ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using Type.
    intros st LB pre LA LBL m b b' HP Hb Hb'.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND.
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | |].
    - apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb.
    - apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. exact Hb'.
    - intros E. apply (nodup_app_disjO _ _ (blk_id b) ND); [apply in_map; exact Hb| rewrite E; apply in_map; exact Hb'].
  Qed.

  (** a buffer the record has: ZtRepP's cells over the grown arena *)
  Lemma obuf_cells_ofO : forall (F : actxP) st m (LA0 LBL pre : list block) (HA' : Z -> option Z) key o b p,
    RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m -> (4 <= length LA0)%nat ->
    hbufO m pre o b p -> (forall l, o = Some l -> HA' key = Some p) -> ZtRepU.obuf_cells m (pre ++ LA0) HA' key o.
  Proof using Type.
    intros F st m LA0 LBL pre HA' key [l|] b p HP L4 HB HK; [| exact I].
    unfold hbufO in HB. destruct HB as (INb & EP & SZ & RC & BY & LN).
    pose proof ATOP_hi as AH.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INb)) as (R1 & R2 & R3 & R4 & R5).
    unfold ZtRepU.obuf_cells. exists p. split; [exact (HK l eq_refl)|].
    split; [exists b; split; [apply in_pre_pay_arenaO; assumption| split; [exact EP| exact SZ]]|].
    split; [unfold ZtRepU.zbytes; exact RC|].
    split; [clear - EP R1; lia|]. split; [clear - EP SZ R4 AH; lia|]. split; [exact LN| exact BY].
  Qed.

  (** THE SITE at the concrete tables *)
  Theorem hd_new_siteO : hd_new_site_stmtO srep_def srep_inf ZtRepU.trep ZtRepU.tfp.
  Proof using srep_def_frame srep_inf_frame srep_def_HA srep_inf_HA trep_frame NEW_HEAD.
    intros F st m d ps LA0 LBL pre HA g hb eb nb cb pe pn pc LX HP INH HBS HC FIT BE BN BC DE DN DC. cbv zeta.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (LibRepP.lux_la4 LX) as L4.
    pose proof (LibRepP.lux_ztinv _ _ _ _ _ _ _ _ _ _ LX) as ZTI.
    pose proof ZTI as ((HF & H1) & IB & _).
    (* ---- the new id is fresh ---- *)
    assert (NIH : ~ In (zt_next_hid (d_t d)) (map fst (zt_heads (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k g0] & Ek & He). rewrite Forall_forall in HF. specialize (HF _ He).
      cbn [fst] in Ek, HF. clear - Ek HF. lia. }
    assert (NIB : ~ In (zt_next_hid (d_t d)) (map fst (zt_ibufs (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k b0] & Ek & He). cbn [fst] in Ek. subst k. exact (NIH (IB _ _ He)). }
    assert (HD1 : zt_heads (snd (zt_new_head (d_t d) g)) = zt_heads (d_t d) ++ [(zt_next_hid (d_t d), g)]).
    { unfold zt_new_head. cbn [snd zt_heads]. apply LuNewHeadP.hd_update_fresh. exact NIH. }
    remember (zt_next_hid (d_t d)) as hid eqn:EHID in *.
    assert (HID0 : 0 < hid) by (clear - H1; lia).
    (* ---- the blocks ---- *)
    assert (INL : forall b, In b pre -> In b (ac_lb F ++ (pre ++ LA0) ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact Hb. }
    assert (APB : forall b1 b2, In b1 pre -> In b2 pre -> b1 <> b2 ->
                    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 I1 I2 NE. eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| exact (INL _ I1)| exact (INL _ I2)|].
      intros E. apply NE. exact (nodup_ids_injO _ _ _ (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (INL _ I1) (INL _ I2) E). }
    assert (BA : LuNewHeadP.blocks_apart pre LA0).
    { intros b1 b2 I1 I2. exact (pre_apartO st (ac_lb F) pre LA0 LBL m b1 b2 HP I1 I2). }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ INH)) as (BH1 & BH2 & BH3 & BH4 & BH5).
    rewrite HBS in BH4.
    (* ---- the header map with the new keys ---- *)
    set (HA' := ha_newO HA hid (blk_addr hb + 16) g pe pn pc).
    assert (HA'0 : HA' hid = Some (blk_addr hb + 16)) by (unfold HA', ha_newO; cbv beta; rewrite Z.eqb_refl; reflexivity).
    assert (KE : forall l, gzh_extra g = Some l -> HA' (ZtRepU.hkey hid 1) = Some pe).
    { intros l E. unfold HA', ha_newO. cbv beta.
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 1) hid)) by (unfold ZtRepU.hkey; clear - HID0; lia).
      rewrite Z.eqb_refl, E. reflexivity. }
    assert (KN : forall l, gzh_name g = Some l -> HA' (ZtRepU.hkey hid 2) = Some pn).
    { intros l E. unfold HA', ha_newO. cbv beta.
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 2) hid)) by (unfold ZtRepU.hkey; clear - HID0; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 2) (ZtRepU.hkey hid 1))) by (unfold ZtRepU.hkey; clear; lia).
      rewrite Z.eqb_refl, E. reflexivity. }
    assert (KC : forall l, gzh_comment g = Some l -> HA' (ZtRepU.hkey hid 3) = Some pc).
    { intros l E. unfold HA', ha_newO. cbv beta.
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 3) hid)) by (unfold ZtRepU.hkey; clear - HID0; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 3) (ZtRepU.hkey hid 1))) by (unfold ZtRepU.hkey; clear; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepU.hkey hid 3) (ZtRepU.hkey hid 2))) by (unfold ZtRepU.hkey; clear; lia).
      rewrite Z.eqb_refl, E. reflexivity. }
    assert (AGR : forall k, k <> hid -> k <> ZtRepU.hkey hid 1 -> k <> ZtRepU.hkey hid 2 -> k <> ZtRepU.hkey hid 3 -> HA' k = HA k).
    { intros k N0 N1 N2 N3. unfold HA', ha_newO. cbv beta.
      rewrite (proj2 (Z.eqb_neq k hid) N0), (proj2 (Z.eqb_neq k _) N1), (proj2 (Z.eqb_neq k _) N2), (proj2 (Z.eqb_neq k _) N3). reflexivity. }
    (* ---- the new record's representation ---- *)
    assert (HR : ZtRepU.head_rep m (pre ++ LA0) HA' (hid, g)).
    { unfold ZtRepU.head_rep. split; [exact HID0|]. split; [| split; [| split]].
      - exists (blk_addr hb + 16). split; [exact HA'0|]. split.
        + exists hb. split; [apply in_pre_pay_arenaO; assumption|]. change (Z.of_N SIZEOF_gz_header) with 80.
          split; [reflexivity| clear - HBS; lia].
        + unfold ZtRepU.gzh_cells. split; [clear - BH1; lia|]. split; [clear - BH2; Z.div_mod_to_equations; lia|].
          split; [clear - BH4 AH; lia|].
          exists pe, pn, pc.
          split; [exact (obuf_ptr_ofO _ _ _ _ _ _ _ BE KE)|]. split; [exact (obuf_ptr_ofO _ _ _ _ _ _ _ BN KN)|].
          split; [exact (obuf_ptr_ofO _ _ _ _ _ _ _ BC KC)|].
          unfold hdr_cellsO in HC. destruct HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13).
          repeat (split; [assumption|]). exact FIT.
      - exact (obuf_cells_ofO F st m LA0 LBL pre HA' _ _ _ _ HP L4 BE KE).
      - exact (obuf_cells_ofO F st m LA0 LBL pre HA' _ _ _ _ HP L4 BN KN).
      - exact (obuf_cells_ofO F st m LA0 LBL pre HA' _ _ _ _ HP L4 BC KC). }
    (* ---- its ranges: the struct, then the buffers it has ---- *)
    assert (HRG : ZtRepU.head_ranges HA' (hid, g) =
                  [(blk_addr hb + 16, 80)] ++ ZtRepU.obuf_range HA' (ZtRepU.hkey hid 1) (gzh_extra g)
                    ++ ZtRepU.obuf_range HA' (ZtRepU.hkey hid 2) (gzh_name g) ++ ZtRepU.obuf_range HA' (ZtRepU.hkey hid 3) (gzh_comment g)).
    { unfold ZtRepU.head_ranges. cbv beta iota. rewrite HA'0. reflexivity. }
    assert (RE : forall r, In r (ZtRepU.obuf_range HA' (ZtRepU.hkey hid 1) (gzh_extra g)) ->
                   gzh_extra g <> None /\ In eb pre /\ blk_addr eb + 16 <= fst r /\ fst r + snd r <= blk_addr eb + blk_size eb)
      by (intros r Hr; exact (obuf_range_inO _ _ _ _ _ _ _ _ BE KE Hr)).
    assert (RNm : forall r, In r (ZtRepU.obuf_range HA' (ZtRepU.hkey hid 2) (gzh_name g)) ->
                   gzh_name g <> None /\ In nb pre /\ blk_addr nb + 16 <= fst r /\ fst r + snd r <= blk_addr nb + blk_size nb)
      by (intros r Hr; exact (obuf_range_inO _ _ _ _ _ _ _ _ BN KN Hr)).
    assert (RC : forall r, In r (ZtRepU.obuf_range HA' (ZtRepU.hkey hid 3) (gzh_comment g)) ->
                   gzh_comment g <> None /\ In cb pre /\ blk_addr cb + 16 <= fst r /\ fst r + snd r <= blk_addr cb + blk_size cb)
      by (intros r Hr; exact (obuf_range_inO _ _ _ _ _ _ _ _ BC KC Hr)).
    assert (RN : ZtRepU.ranges_apart (ZtRepU.head_ranges HA' (hid, g))).
    { rewrite HRG.
      apply LuNewHeadP.ranges_apart_app; [apply ranges_apart_le1O; cbn [length]; lia| |].
      - apply LuNewHeadP.ranges_apart_app; [apply ranges_apart_le1O; apply obuf_range_le1O| |].
        + apply LuNewHeadP.ranges_apart_app; [apply ranges_apart_le1O; apply obuf_range_le1O| apply ranges_apart_le1O; apply obuf_range_le1O|].
          (* the name against the comment *)
          intros a b Ha Hb. destruct (RNm a Ha) as (NNn & INn & A1 & A2). destruct (RC b Hb) as (NNc & INc & B1 & B2).
          assert (NE : nb <> cb) by (intros E; exact (proj2 (proj2 (DC NNc)) NNn (eq_sym E))).
          destruct (APB nb cb INn INc NE) as [X|X]; clear - X A1 A2 B1 B2; lia.
        + (* the extra field against the name and the comment *)
          intros a b Ha Hb. destruct (RE a Ha) as (NNe & INe & A1 & A2). apply in_app_or in Hb. destruct Hb as [Hb|Hb].
          * destruct (RNm b Hb) as (NNn & INn & B1 & B2).
            assert (NE : eb <> nb) by (intros E; exact (proj2 (DN NNn) NNe (eq_sym E))).
            destruct (APB eb nb INe INn NE) as [X|X]; clear - X A1 A2 B1 B2; lia.
          * destruct (RC b Hb) as (NNc & INc & B1 & B2).
            assert (NE : eb <> cb) by (intros E; exact (proj1 (proj2 (DC NNc)) NNe (eq_sym E))).
            destruct (APB eb cb INe INc NE) as [X|X]; clear - X A1 A2 B1 B2; lia.
      - (* the struct against the three buffers *)
        intros a b Ha Hb. destruct Ha as [<-|[]]. cbn [fst snd].
        apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| apply in_app_or in Hb; destruct Hb as [Hb|Hb]].
        + destruct (RE b Hb) as (NNe & INe & B1 & B2).
          assert (NE : hb <> eb) by (intros E; exact (DE NNe (eq_sym E))).
          destruct (APB hb eb INH INe NE) as [X|X]; clear - X HBS B1 B2; lia.
        + destruct (RNm b Hb) as (NNn & INn & B1 & B2).
          assert (NE : hb <> nb) by (intros E; exact (proj1 (DN NNn) (eq_sym E))).
          destruct (APB hb nb INH INn NE) as [X|X]; clear - X HBS B1 B2; lia.
        + destruct (RC b Hb) as (NNc & INc & B1 & B2).
          assert (NE : hb <> cb) by (intros E; exact (proj1 (DC NNc) (eq_sym E))).
          destruct (APB hb cb INH INc NE) as [X|X]; clear - X HBS B1 B2; lia. }
    assert (RIB : LuNewHeadP.ranges_in_blocks (ZtRepU.head_ranges HA' (hid, g)) pre).
    { rewrite HRG. intros r Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr].
      - destruct Hr as [<-|[]]. exists hb. split; [exact INH|]. cbn [fst snd]. clear - HBS. lia.
      - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [| apply in_app_or in Hr; destruct Hr as [Hr|Hr]].
        + destruct (RE r Hr) as (_ & INe & B1 & B2). exists eb. split; [exact INe| split; [exact B1| exact B2]].
        + destruct (RNm r Hr) as (_ & INn & B1 & B2). exists nb. split; [exact INn| split; [exact B1| exact B2]].
        + destruct (RC r Hr) as (_ & INc & B1 & B2). exists cb. split; [exact INc| split; [exact B1| exact B2]]. }
    (* ---- the new table (hd_new): the library law ---- *)
    exists HA'. split; [exact HA'0|]. split; [exact HID0|].
    split.
    { subst hid.
      exact (LuNewHeadP.lu_new_head srep_def srep_inf srep_def_frame srep_inf_frame srep_def_HA srep_inf_HA trep_frame NEW_HEAD
               m m d ps LA0 LBL pre HA HA' g LX ZTI AGR HR RN RIB BA (fun a _ => eq_refl)). }
    rewrite HD1. split; [rewrite map_app, in_app_iff; right; left; reflexivity|].
    split; [apply hd_lookup_snocO; exact NIH|].
    unfold zt_new_head. cbn [snd zt_ibufs]. exact NIB.
  Qed.
End HdNewO.
