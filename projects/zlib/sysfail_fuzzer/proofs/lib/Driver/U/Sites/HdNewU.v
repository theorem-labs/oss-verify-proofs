(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtRepLawsU ZtTfpSU ZtLawsU ZtLawsPfU LuNewHeadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNew_r2 HdNewTU.
Import ListNotations.
Open Scope Z_scope.

Module ZR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.
Module ZRL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.
Module ZTF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.
Module ZLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtLawsPfU.
Module LNH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LuNewHeadP.
Module DZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Module DL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.
Module AS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.
Module RMI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.
Module HR2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNew_r2.
Module HN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNewTU.

#[local] Abbreviation mem := (word -> option byte).

 
Definition ha_new (HA : Z -> option Z) (hid h : Z) (g : gz_header) (pe pn pc : Z) : Z -> option Z :=
  fun k => if k =? hid then Some h
           else if k =? ZR.hkey hid 1 then match gzh_extra g with Some _ => Some pe | None => HA k end
           else if k =? ZR.hkey hid 2 then match gzh_name g with Some _ => Some pn | None => HA k end
           else if k =? ZR.hkey hid 3 then match gzh_comment g with Some _ => Some pc | None => HA k end
           else HA k.

 
Lemma in_pre_pay_arena : forall (pre LA : list block) b, In b pre -> (4 <= length LA)%nat -> In b (AS.pay_arena (pre ++ LA)).
Proof.
  intros pre LA b Hb L4. unfold AS.pay_arena. rewrite length_app.
  replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.

Lemma hkey_neg : forall k j, 0 < k -> 1 <= j <= 3 -> ZR.hkey k j < 0.
Proof. intros k j Hk Hj. unfold ZR.hkey. lia. Qed.

Lemma hkey_inj : forall k k' j j', 1 <= j <= 3 -> 1 <= j' <= 3 -> ZR.hkey k j = ZR.hkey k' j' -> k = k'.
Proof. intros k k' j j' Hj Hj' E. unfold ZR.hkey in E. lia. Qed.

Lemma obuf_ptr_of : forall m pre (HA' : Z -> option Z) key o b p,
  HR2.hbufO m pre o b p -> (forall l, o = Some l -> HA' key = Some p) -> ZR.obuf_ptr HA' key o p.
Proof. intros m pre HA' key [l|] b p HB HK; unfold ZR.obuf_ptr; [exact (HK l eq_refl)| exact HB]. Qed.

Lemma obuf_range_in_new : forall m pre (HA' : Z -> option Z) key o b p r,
  HR2.hbufO m pre o b p -> (forall l, o = Some l -> HA' key = Some p) -> In r (ZR.obuf_range HA' key o) ->
  o <> None /\ In b pre /\ blk_addr b + 16 <= fst r /\ fst r + snd r <= blk_addr b + blk_size b.
Proof.
  intros m pre HA' key [l|] b p r HB HK Hr; [| cbn in Hr; destruct Hr].
  unfold HR2.hbufO in HB. destruct HB as (INb & EP & SZ & _). unfold ZR.obuf_range in Hr. rewrite (HK l eq_refl) in Hr.
  destruct Hr as [<-|[]]. split; [discriminate|]. split; [exact INb|]. cbn [fst snd]. lia.
Qed.

Lemma obuf_cells_new {rc : runConstT} : forall m pre LA (HA' : Z -> option Z) key o b p,
  (4 <= length LA)%nat -> HR2.hbufO m pre o b p ->
  (o <> None -> RMI.rblock_range (blk_addr b) (blk_size b)) ->
  (forall l, o = Some l -> HA' key = Some p) -> ZR.obuf_cells m (pre ++ LA) HA' key o.
Proof.
  intros m pre LA HA' key [l|] b p L4 HB RR HK; [| exact I].
  unfold HR2.hbufO in HB. destruct HB as (INb & EP & SZ & RC & BY & LN).
  destruct (RR ltac:(discriminate)) as (R1 & R2 & R3 & R4 & R5). pose proof (@ATOP_hi rc) as AH.
  unfold ZR.obuf_cells. exists p. split; [exact (HK l eq_refl)|].
  split; [exists b; split; [apply in_pre_pay_arena; assumption| split; [exact EP| exact SZ]]|].
  split; [unfold ZR.zbytes; exact RC|].
  split; [lia|]. split; [lia|]. split; [exact LN| exact BY].
Qed.

Lemma ranges_apart_le1 : forall rs : list (Z * Z), (length rs <= 1)%nat -> ZR.ranges_apart rs.
Proof.
  intros rs L i j a b NE Ha Hb.
  assert (Li : (i < length rs)%nat) by (apply nth_error_Some; rewrite Ha; discriminate).
  assert (Lj : (j < length rs)%nat) by (apply nth_error_Some; rewrite Hb; discriminate).
  exfalso. lia.
Qed.

Lemma obuf_range_le1 : forall HA key o, (length (ZR.obuf_range HA key o) <= 1)%nat.
Proof. intros HA key [l|]; unfold ZR.obuf_range; [destruct (HA key); cbn; lia| cbn; lia]. Qed.

Lemma obuf_range_agree : forall m LA HA HA' key o, ZR.obuf_cells m LA HA key o ->
  (forall p, HA key = Some p -> HA' key = HA key) -> ZR.obuf_range HA' key o = ZR.obuf_range HA key o.
Proof.
  intros m LA HA HA' key [l|] OC AG; [| reflexivity].
  destruct OC as (p & Hp & _). unfold ZR.obuf_range. rewrite (AG p Hp). reflexivity.
Qed.

Lemma flat_map_ext_in {A B} : forall (f g : A -> list B) (l : list A), (forall x, In x l -> f x = g x) ->
  flat_map f l = flat_map g l.
Proof.
  intros f g l. induction l as [|x r IH]; intros E; cbn [flat_map]; [reflexivity|].
  rewrite (E x (or_introl eq_refl)), IH; [reflexivity| intros y Hy; apply E; right; exact Hy].
Qed.



Lemma trep_ranges_grow : forall m t g (pre LA0 : list block) HA HA',
  ZR.trep m t LA0 HA -> 0 < DZ.zt_next_hid t ->
  ~ In (DZ.zt_next_hid t) (map fst (DZ.zt_heads t)) -> ~ In (DZ.zt_next_hid t) (map fst (DZ.zt_ibufs t)) ->
  HA (DZ.zt_next_hid t) = None ->
  (forall k, k <> DZ.zt_next_hid t -> k <> ZR.hkey (DZ.zt_next_hid t) 1 -> k <> ZR.hkey (DZ.zt_next_hid t) 2 ->
     k <> ZR.hkey (DZ.zt_next_hid t) 3 -> HA' k = HA k) ->
  ZR.trep_ranges (snd (DZ.zt_new_head t g)) (pre ++ LA0) HA'
  = ZR.trep_ranges t LA0 HA ++ ZR.head_ranges HA' (DZ.zt_next_hid t, g).
Proof.
  intros m t g pre LA0 HA HA' TR H0 NIH NIB HAH AGR.
  set (hid := DZ.zt_next_hid t) in *.
  pose proof TR as (IR & WR & HRs & ND & HK & RA & VL & VR & NDV).
  destruct WR as (L4 & _).
  assert (KA : forall k, k <> hid -> forall j, 1 <= j <= 3 -> forall p, HA (ZR.hkey k j) = Some p ->
                 HA' (ZR.hkey k j) = HA (ZR.hkey k j)).
  { intros k NE j Hj p Hp. apply AGR.
    - intros E. rewrite E in Hp. rewrite HAH in Hp. discriminate.
    - intros E. apply NE. exact (hkey_inj k hid j 1 Hj ltac:(lia) E).
    - intros E. apply NE. exact (hkey_inj k hid j 2 Hj ltac:(lia) E).
    - intros E. apply NE. exact (hkey_inj k hid j 3 Hj ltac:(lia) E). }
  assert (EH : DZ.zt_heads (snd (DZ.zt_new_head t g)) = DZ.zt_heads t ++ [(hid, g)]).
  { change (DZ.zt_heads (snd (DZ.zt_new_head t g))) with (DL.hd_update (DZ.zt_heads t) hid g).
    exact (LNH.hd_update_fresh _ _ _ NIH). }
  assert (VV : forall e, In e (DZ.zt_ibufs t) ->
                 ZR.view_ranges HA' (snd (DZ.zt_new_head t g)) e = ZR.view_ranges HA t e).
  { intros [k b] Hk. assert (NE : k <> hid) by (intros E; subst k; exact (NIB (in_map fst _ _ Hk))).
    pose proof (proj1 (Forall_forall _ _) VR (k, b) Hk) as VRk. unfold ZR.view_rep in VRk. cbv zeta in VRk.
    destruct VRk as (O1 & O2 & O3).
    unfold ZR.view_ranges. cbv zeta. rewrite EH, (LNH.hd_lookup_snoc_other _ _ _ _ NE).
    rewrite (obuf_range_agree _ _ _ _ _ _ O1 (KA k NE 1 ltac:(lia))), (obuf_range_agree _ _ _ _ _ _ O2 (KA k NE 2 ltac:(lia))),
      (obuf_range_agree _ _ _ _ _ _ O3 (KA k NE 3 ltac:(lia))).
    reflexivity. }
  assert (AGK : forall k, In k (map fst (DZ.zt_heads t)) -> LNH.keys_agree HA HA' k).
  { intros k Hk. assert (NE : k <> hid) by (intros E; subst k; exact (NIH Hk)).
    apply in_map_iff in Hk. destruct Hk as ([k' g0] & Ek & He). cbn [fst] in Ek. subst k'.
    pose proof (proj1 (Forall_forall _ _) HRs (k, g0) He) as (Kp & _).
    unfold LNH.keys_agree. split; [| split; [| split]].
    - apply AGR; [ exact NE
                 | intros E; pose proof (hkey_neg hid 1 H0 ltac:(lia)); lia
                 | intros E; pose proof (hkey_neg hid 2 H0 ltac:(lia)); lia
                 | intros E; pose proof (hkey_neg hid 3 H0 ltac:(lia)); lia ].
    - apply AGR; [ pose proof (hkey_neg k 1 Kp ltac:(lia)); lia
                 | intros E; exact (NE (hkey_inj k hid 1 1 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 1 2 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 1 3 ltac:(lia) ltac:(lia) E)) ].
    - apply AGR; [ pose proof (hkey_neg k 2 Kp ltac:(lia)); lia
                 | intros E; exact (NE (hkey_inj k hid 2 1 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 2 2 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 2 3 ltac:(lia) ltac:(lia) E)) ].
    - apply AGR; [ pose proof (hkey_neg k 3 Kp ltac:(lia)); lia
                 | intros E; exact (NE (hkey_inj k hid 3 1 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 3 2 ltac:(lia) ltac:(lia) E))
                 | intros E; exact (NE (hkey_inj k hid 3 3 ltac:(lia) ltac:(lia) E)) ]. }
  unfold ZR.trep_ranges.
  change (DZ.zt_ibufs (snd (DZ.zt_new_head t g))) with (DZ.zt_ibufs t).
  rewrite (flat_map_ext_in _ _ _ VV), EH, flat_map_app, (LNH.flat_map_head_ranges_agree HA HA' (DZ.zt_heads t) AGK).
  rewrite (LNH.sc_win_blk_app pre LA0 L4). cbn [flat_map]. rewrite app_nil_r, !app_assoc. reflexivity.
Qed.

 
Theorem HDNEW_T_inst : HN.HDNEW_T ZR.trep ZR.tfp ZTF.hfp.
Proof.
  unfold HN.HDNEW_T. intros rc m t LA0 pre HA g hb eb nb cb pe pn pc TR INH HBS HC FIT BE BN BC DE DN DC
    HID0 NIH NIB RRH RRE RRN RRC N2H N2E N2N N2C N3E N3N N3C.
  cbv zeta.
  change (fst (DZ.zt_new_head t g)) with (DZ.zt_next_hid t) in *.
  set (hid := DZ.zt_next_hid t) in *.
  pose proof (@ATOP_hi rc) as AH.
  pose proof TR as (IR & WR & HRs & ND & HK & RA & VL & VR & NDV).
  destruct WR as (L4 & _).
  assert (HAH : HA hid = None).
  { destruct (HA hid) as [z|] eqn:E; [exfalso; apply NIH; exact (HK hid z HID0 E)| reflexivity]. }
  set (HA' := ha_new HA hid (blk_addr hb + 16) g pe pn pc).
  assert (HA'0 : HA' hid = Some (blk_addr hb + 16)) by (unfold HA', ha_new; cbv beta; rewrite Z.eqb_refl; reflexivity).
  assert (KE : forall l, gzh_extra g = Some l -> HA' (ZR.hkey hid 1) = Some pe).
  { intros l E. unfold HA', ha_new. cbv beta.
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 1) hid)) by (unfold ZR.hkey; clear - HID0; lia).
    rewrite Z.eqb_refl, E. reflexivity. }
  assert (KN : forall l, gzh_name g = Some l -> HA' (ZR.hkey hid 2) = Some pn).
  { intros l E. unfold HA', ha_new. cbv beta.
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 2) hid)) by (unfold ZR.hkey; clear - HID0; lia).
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 2) (ZR.hkey hid 1))) by (unfold ZR.hkey; clear; lia).
    rewrite Z.eqb_refl, E. reflexivity. }
  assert (KC : forall l, gzh_comment g = Some l -> HA' (ZR.hkey hid 3) = Some pc).
  { intros l E. unfold HA', ha_new. cbv beta.
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 3) hid)) by (unfold ZR.hkey; clear - HID0; lia).
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 3) (ZR.hkey hid 1))) by (unfold ZR.hkey; clear; lia).
    rewrite (proj2 (Z.eqb_neq (ZR.hkey hid 3) (ZR.hkey hid 2))) by (unfold ZR.hkey; clear; lia).
    rewrite Z.eqb_refl, E. reflexivity. }
  assert (AGR : forall k, k <> hid -> k <> ZR.hkey hid 1 -> k <> ZR.hkey hid 2 -> k <> ZR.hkey hid 3 -> HA' k = HA k).
  { intros k N0 N1 N2 N3. unfold HA', ha_new. cbv beta.
    rewrite (proj2 (Z.eqb_neq k hid) N0), (proj2 (Z.eqb_neq k _) N1), (proj2 (Z.eqb_neq k _) N2), (proj2 (Z.eqb_neq k _) N3).
    reflexivity. }
   
  assert (HR' : ZR.head_rep m (pre ++ LA0) HA' (hid, g)).
  { destruct RRH as (R1 & R2 & R3 & R4 & R5).
    unfold ZR.head_rep. split; [exact HID0|]. split; [| split; [| split]].
    - exists (blk_addr hb + 16). split; [exact HA'0|]. split.
      + exists hb. split; [apply in_pre_pay_arena; assumption|]. change (Z.of_N SIZEOF_gz_header) with 80.
        split; [reflexivity| clear - HBS; lia].
      + unfold ZR.gzh_cells. split; [clear - R1; lia|]. split; [clear - R2; Z.div_mod_to_equations; lia|].
        split; [clear - R4 AH HBS; lia|].
        exists pe, pn, pc.
        split; [exact (obuf_ptr_of _ _ _ _ _ _ _ BE KE)|]. split; [exact (obuf_ptr_of _ _ _ _ _ _ _ BN KN)|].
        split; [exact (obuf_ptr_of _ _ _ _ _ _ _ BC KC)|].
        unfold HR2.hdr_cellsO in HC. destruct HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13).
        repeat (split; [assumption|]). exact FIT.
    - exact (obuf_cells_new m pre LA0 HA' _ _ _ _ L4 BE RRE KE).
    - exact (obuf_cells_new m pre LA0 HA' _ _ _ _ L4 BN RRN KN).
    - exact (obuf_cells_new m pre LA0 HA' _ _ _ _ L4 BC RRC KC). }
   
  assert (HRG : ZR.head_ranges HA' (hid, g) =
                [(blk_addr hb + 16, 80)] ++ ZR.obuf_range HA' (ZR.hkey hid 1) (gzh_extra g)
                  ++ ZR.obuf_range HA' (ZR.hkey hid 2) (gzh_name g) ++ ZR.obuf_range HA' (ZR.hkey hid 3) (gzh_comment g)).
  { unfold ZR.head_ranges. cbv beta iota. rewrite HA'0. reflexivity. }
  assert (RE : forall r, In r (ZR.obuf_range HA' (ZR.hkey hid 1) (gzh_extra g)) ->
                 gzh_extra g <> None /\ In eb pre /\ blk_addr eb + 16 <= fst r /\ fst r + snd r <= blk_addr eb + blk_size eb)
    by (intros r Hr; exact (obuf_range_in_new _ _ _ _ _ _ _ _ BE KE Hr)).
  assert (RNm : forall r, In r (ZR.obuf_range HA' (ZR.hkey hid 2) (gzh_name g)) ->
                 gzh_name g <> None /\ In nb pre /\ blk_addr nb + 16 <= fst r /\ fst r + snd r <= blk_addr nb + blk_size nb)
    by (intros r Hr; exact (obuf_range_in_new _ _ _ _ _ _ _ _ BN KN Hr)).
  assert (RC : forall r, In r (ZR.obuf_range HA' (ZR.hkey hid 3) (gzh_comment g)) ->
                 gzh_comment g <> None /\ In cb pre /\ blk_addr cb + 16 <= fst r /\ fst r + snd r <= blk_addr cb + blk_size cb)
    by (intros r Hr; exact (obuf_range_in_new _ _ _ _ _ _ _ _ BC KC Hr)).
  assert (RN : ZR.ranges_apart (ZR.head_ranges HA' (hid, g))).
  { rewrite HRG.
    apply LNH.ranges_apart_app; [apply ranges_apart_le1; cbn [length]; lia| |].
    - apply LNH.ranges_apart_app; [apply ranges_apart_le1; apply obuf_range_le1| |].
      + apply LNH.ranges_apart_app; [apply ranges_apart_le1; apply obuf_range_le1| apply ranges_apart_le1; apply obuf_range_le1|].
        intros a b Ha Hb. destruct (RNm a Ha) as (NNn & _ & A1 & A2). destruct (RC b Hb) as (NNc & _ & B1 & B2).
        destruct (proj2 (proj2 (N3C NNc)) NNn) as [X|X]; clear - X A1 A2 B1 B2; lia.
      + intros a b Ha Hb. destruct (RE a Ha) as (NNe & _ & A1 & A2). apply in_app_or in Hb. destruct Hb as [Hb|Hb].
        * destruct (RNm b Hb) as (NNn & _ & B1 & B2).
          destruct (proj2 (N3N NNn) NNe) as [X|X]; clear - X A1 A2 B1 B2; lia.
        * destruct (RC b Hb) as (NNc & _ & B1 & B2).
          destruct (proj1 (proj2 (N3C NNc)) NNe) as [X|X]; clear - X A1 A2 B1 B2; lia.
    - intros a b Ha Hb. destruct Ha as [<-|[]]. cbn [fst snd].
      apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| apply in_app_or in Hb; destruct Hb as [Hb|Hb]].
      + destruct (RE b Hb) as (NNe & _ & B1 & B2). destruct (N3E NNe) as [X|X]; clear - X HBS B1 B2; lia.
      + destruct (RNm b Hb) as (NNn & _ & B1 & B2). destruct (proj1 (N3N NNn)) as [X|X]; clear - X HBS B1 B2; lia.
      + destruct (RC b Hb) as (NNc & _ & B1 & B2). destruct (proj1 (N3C NNc)) as [X|X]; clear - X HBS B1 B2; lia. }
   
  assert (RIB : forall r, In r (ZR.head_ranges HA' (hid, g)) ->
                  exists bn, blk_addr bn + 16 <= fst r /\ fst r + snd r <= blk_addr bn + blk_size bn
                             /\ forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr bn \/ blk_addr bn + blk_size bn <= blk_addr b).
  { rewrite HRG. intros r Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr].
    - destruct Hr as [<-|[]]. exists hb. cbn [fst snd]. split; [lia|]. split; [clear - HBS; lia| exact N2H].
    - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [| apply in_app_or in Hr; destruct Hr as [Hr|Hr]].
      + destruct (RE r Hr) as (NN & _ & B1 & B2). exists eb. split; [exact B1| split; [exact B2| exact (N2E NN)]].
      + destruct (RNm r Hr) as (NN & _ & B1 & B2). exists nb. split; [exact B1| split; [exact B2| exact (N2N NN)]].
      + destruct (RC r Hr) as (NN & _ & B1 & B2). exists cb. split; [exact B1| split; [exact B2| exact (N2C NN)]]. }
  pose proof (trep_ranges_grow m t g pre LA0 HA HA' TR HID0 NIH NIB HAH AGR) as TRG.
  assert (RANGES : ZR.ranges_apart (ZR.trep_ranges (snd (DZ.zt_new_head t g)) (pre ++ LA0) HA')).
  { rewrite TRG. apply LNH.ranges_apart_app; [exact RA| exact RN|].
    intros a b Ha Hb. destruct (LNH.trep_ranges_in m t LA0 HA a TR Ha) as (bo & Ibo & A1 & A2).
    destruct (RIB b Hb) as (bn & B1 & B2 & APn). destruct (APn bo Ibo) as [X|X]; clear - X A1 A2 B1 B2; lia. }
  assert (TRN : ZR.trep m (snd (DZ.zt_new_head t g)) (pre ++ LA0) HA').
  { exact (ZLP.trep_new_head_ok m m t LA0 (pre ++ LA0) HA HA' g pre TR HID0 NIH NIB eq_refl AGR HR' RANGES (fun a _ => eq_refl)). }
  assert (EH : DZ.zt_heads (snd (DZ.zt_new_head t g)) = DZ.zt_heads t ++ [(hid, g)]).
  { change (DZ.zt_heads (snd (DZ.zt_new_head t g))) with (DL.hd_update (DZ.zt_heads t) hid g).
    exact (LNH.hd_update_fresh _ _ _ NIH). }
  exists HA'.
  split; [| split; [exact HA'0| split; [exact TRN| split; [| split]]]].
  -  
    intros a h Ha Hs. rewrite (AGR a); [exact Hs| | | |].
    + intros E. subst a. rewrite HAH in Hs. discriminate.
    + pose proof (hkey_neg hid 1 HID0 ltac:(lia)). lia.
    + pose proof (hkey_neg hid 2 HID0 ltac:(lia)). lia.
    + pose proof (hkey_neg hid 3 HID0 ltac:(lia)). lia.
  -  
    intros a [Hi|(r & Hr & Ha)]; [left; left; exact Hi|].
    rewrite TRG in Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [left; right; exists r; split; assumption|].
    right. exists g. split; [rewrite EH; apply in_or_app; right; left; reflexivity|]. exists r. split; assumption.
  -  
    intros a (g' & Hg' & r & Hr & Ha). rewrite EH in Hg'. apply in_app_or in Hg'.
    destruct Hg' as [Hg'|[Eg'|[]]]; [exfalso; exact (NIH (in_map fst _ _ Hg'))|]. injection Eg' as <-.
    rewrite HRG in Hr. apply in_app_or in Hr. destruct Hr as [Hr|Hr].
    + destruct Hr as [<-|[]]. left. cbn [fst snd] in Ha. lia.
    + apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [| apply in_app_or in Hr; destruct Hr as [Hr|Hr]].
      * destruct (RE r Hr) as (NN & _ & B1 & B2). right; left. split; [exact NN| lia].
      * destruct (RNm r Hr) as (NN & _ & B1 & B2). right; right; left. split; [exact NN| lia].
      * destruct (RC r Hr) as (NN & _ & B1 & B2). right; right; right. split; [exact NN| lia].
  -  
    intros m' FR. exact (ZRL.trep_frame_ok m m' _ _ _ TRN FR).
Qed.

 
 
Lemma pin_C3 : forall t g, In (DZ.zt_next_hid t) (map fst (DZ.zt_heads t)) ->
  ~ ~ In (fst (DZ.zt_new_head t g)) (map fst (DZ.zt_heads t)).
Proof. intros t g H N. exact (N H). Qed.

 
Lemma pin_C4 : forall (LA0 : list block) hb, In hb LA0 -> 0 < blk_size hb ->
  ~ (forall b, In b LA0 -> blk_addr b + blk_size b <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr b).
Proof. intros LA0 hb Hin Hs H. destruct (H hb Hin); lia. Qed.

 
Lemma pin_C5 : forall (HA HA' : Z -> option Z) hid pe q, 0 < hid -> HA (ZR.hkey hid 1) = Some q ->
  HA' (ZR.hkey hid 1) = Some pe -> q <> pe ->
  ~ (forall a h, HA a = Some h -> HA' a = Some h) /\ ZR.hkey hid 1 < 0.
Proof.
  intros HA HA' hid pe q H0 Hq Hp NE. split; [| exact (hkey_neg hid 1 H0 ltac:(lia))].
  intros X. specialize (X _ _ Hq). rewrite Hp in X. injection X as X. exact (NE (eq_sym X)).
Qed.

 
Lemma pin_C6 {rc : runConstT} : forall hb, blk_addr hb mod 16 <> 0 -> ~ RMI.rblock_range (blk_addr hb) (blk_size hb).
Proof. intros hb H (R1 & R2 & _). exact (H R2). Qed.

 
Lemma pin_C7 : forall (LA0 : list block) hb b, In b LA0 -> blk_addr hb < blk_addr b + 16 < blk_addr hb + blk_size hb ->
  16 <= blk_size b ->    
  ~ (forall b', In b' LA0 -> blk_addr b' + blk_size b' <= blk_addr hb \/ blk_addr hb + blk_size hb <= blk_addr b').
Proof. intros LA0 hb b Hb Hin Hs H. destruct (H b Hb); lia. Qed.
