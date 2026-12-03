(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step CellBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Rod6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition ivls (F : franges) : list (Z * Z) := map (fun p => (fst p, fst p + snd p)) F.

Lemma outside_ivls : forall F x, outside (ivls F) x -> ~ in_franges F x.
Proof.
  induction F as [|[a n] F IH]; cbn; intros x Ho Hin; [exact Hin|].
  destruct Ho as [H1 H2]. destruct Hin as [Hin|Hin]; [lia | exact (IH x H2 Hin)].
Qed.

Lemma munch_of_agree : forall F m m', agree_out F m m' -> munch (ivls F) m m'.
Proof. intros F m m' H x Ho. apply H. apply outside_ivls. exact Ho. Qed.

 
Definition offimg_fr (F : franges) : Prop := forall x, in_franges F x -> AddrAUS.img_hi <= x.

Lemma offimg_nin : forall F x, offimg_fr F -> x < AddrAUS.img_hi -> ~ in_franges F x.
Proof. intros F x H Hx Hin. specialize (H x Hin). lia. Qed.

Lemma mem_inv_off : forall F m m', Mem.mem_inv s6a_segs m -> agree_out F m m' -> offimg_fr F -> Mem.mem_inv s6a_segs m'.
Proof.
  intros F m m' MI AG HF a b Hab.
  destruct (Z_lt_le_dec (bv_unsigned a) AddrAUS.img_hi) as [L|L].
  - rewrite (AG a (offimg_nin F _ HF L)) in Hab. exact (MI a b Hab).
  - unfold s6a_segs. apply DAUSImg.ref_ro_addr_false. right. exact L.
Qed.

Lemma rod_off : forall F m m', rod6a_clear m -> agree_out F m m' -> offimg_fr F -> rod6a_clear m'.
Proof.
  intros F m m' R AG HF x Hx. unfold ROD6a_LO, ROD6a_HI in Hx.
  assert (NF : ~ in_franges F (bv_unsigned x)) by (apply offimg_nin; [exact HF | lia]).
  rewrite (AG x NF). apply R. unfold ROD6a_LO, ROD6a_HI. exact Hx.
Qed.

Lemma rt_cellsA_off : forall F m m', rt_cellsA m -> agree_out F m m' -> offimg_fr F -> rt_cellsA m'.
Proof.
  intros F m m' ((S1 & S2) & UA & UG & (C1 & C2 & C3 & C4) & (L1 & L2)) AG HF.
  assert (NI : forall x, x < AddrAUS.img_hi -> ~ in_franges F x) by (intros x Hx; exact (offimg_nin F x HF Hx)).
  assert (DJ : forall a w, a + Z.of_nat w <= AddrAUS.img_hi -> disj_franges F a (Z.of_nat w))
    by (intros a w Haw x Hx; apply NI; lia).
  split; [split|split; [|split; [|split; [split; [|split; [|split] ]|split] ] ] ].
  - eapply ShadowKitA.rw_cells_agree; [exact S1 | exact AG | intros x Hx; apply NI; cbn in Hx; unfold A_SHGOT in Hx; lia].
  - eapply ShadowKitA.rw_cells_agree; [exact S2 | exact AG | intros x Hx; apply NI; cbn in Hx; unfold A_SHVAR in Hx; lia].
  - eapply ShadowKitA.rw_cells_agree; [exact UA | exact AG | intros x Hx; apply NI; cbn in Hx; unfold A_UAR in Hx; lia].
  - eapply ShadowKitA.rw_cells_agree; [exact UG | exact AG | intros x Hx; apply NI; cbn in Hx; unfold A_UARGOT in Hx; lia].
  - eapply cell_agree_out; [exact AG | apply DJ; cbn; lia | lia | cbn; lia | exact C1].
  - eapply cell_agree_out; [exact AG | apply DJ; cbn; lia | lia | cbn; lia | exact C2].
  - eapply cell_agree_out; [exact AG | apply DJ; cbn; lia | lia | cbn; lia | exact C3].
  - eapply cell_agree_out; [exact AG | apply DJ; cbn; lia | lia | cbn; lia | exact C4].
  - eapply ShadowKitA.rw_cells_agree; [exact L1 | exact AG | intros x Hx; apply NI; cbn in Hx; lia].
  - eapply ShadowKitA.rw_cells_agree; [exact L2 | exact AG | intros x Hx; apply NI; cbn in Hx; lia].
Qed.

 
Lemma wr_at_grow : forall m m' A n, Mem.wr_at s6a_segs m A n -> AddrAUS.img_hi <= A ->
  (forall x, m x <> None -> m' x <> None) -> Mem.wr_at s6a_segs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) HA G. split; [exact H0|]. split; [exact H1|].
  intros i Hi. specialize (H i Hi). unfold s6a_segs in *.
  rewrite DAUSImg.ref_wview_overlay in * by (rewrite Mem.wa_unsigned by lia; lia).
  apply G. exact H.
Qed.

Lemma wr_at_mapped : forall m A n, Mem.wr_at s6a_segs m A n -> AddrAUS.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + n -> m x <> None.
Proof.
  intros m A n (H0 & H1 & H) HA x Hx. specialize (H (bv_unsigned x - A) ltac:(lia)).
  replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in H by lia.
  unfold s6a_segs, Mem.wa in H. change (Z_to_bv 64 (bv_unsigned x)) with (zw (bv_unsigned x)) in H.
  rewrite zw_u, DAUSImg.ref_wview_overlay in H by lia. exact H.
Qed.

 
Definition lbkeep (LB : list ABase.ablock) (x : Z) : Prop :=
  ABase.in_block LB x \/ exists a', ABase.in_fake LB a' /\ x = shadow_of a'.
Definition lb_ablk (LB : list ABase.ablock) : Prop :=
  forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b).

Local Ltac wfacts :=
  pose proof (@ATOP_range rc) as HAT; unfold ATOP_MIN, ATOP_MAX in HAT;
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, shadow_of, SHB in *;
  rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *.

Lemma in_fake_block : forall LB a, ABase.in_fake LB a -> ABase.in_block LB a.
Proof. intros LB a (c & A & n & Hin & H). exists (ABase.mkABlock (ABase.ABFake c) A n). split; [exact Hin|]. cbn. exact H. Qed.

 
Lemma not_lbkeep_hi : forall LB x, lb_ablk LB -> ATOP <= x -> ~ lbkeep LB x.
Proof.
  intros LB x LK Hx [(b & Hb & H1)|(a' & Ha & ->)].
  - specialize (LK b Hb). wfacts. lia.
  - apply in_fake_block in Ha. destruct Ha as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_shadow_hi : forall LB a, lb_ablk LB -> ATOP + 8 <= a < 2 ^ 47 -> ~ lbkeep LB (shadow_of a).
Proof.
  intros LB a LK Ha [(b & Hb & H1)|(a' & Ha' & E)].
  - specialize (LK b Hb). wfacts. Z.to_euclidean_division_equations. lia.
  - apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_win : forall LB lo hi x, lb_ablk LB -> ABase.ablk lo hi -> lo <= x < hi -> ~ ABase.in_block LB x ->
  ~ lbkeep LB x.
Proof.
  intros LB lo hi x LK HW Hx NB [K|(a' & Ha' & ->)]; [exact (NB K)|].
  apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
  Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_win_shadow : forall LB F n x, lb_ablk LB -> ABase.ablk F (F + n) -> F mod 8 = 0 -> 0 <= n ->
  (forall a, F <= a < F + n -> ~ ABase.in_block LB a) ->
  shadow_of F <= x < shadow_of F + n / 8 -> ~ lbkeep LB x.
Proof.
  intros LB F n x LK HW F8 Hn NB Hx [(b & Hb & H1)|(a' & Ha' & ->)].
  - specialize (LK b Hb). wfacts. Z.to_euclidean_division_equations. lia.
  - apply (NB a'); [| apply in_fake_block; exact Ha'].
    apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma fk_out_agree : forall W LB F m m', agree_out F m m' ->
  (forall x, 0 <= x < 2 ^ 64 -> in_franges F x -> ~ in_franges W x -> ~ lbkeep LB x) -> FrameA.fk_keep_out W LB m m'.
Proof.
  intros W LB F m m' AG H a Ha NW K. apply AG. change (Z_to_bv 64 a) with (Mem.wa a). rewrite Mem.wa_unsigned by lia.
  intro Hin. exact (H a Ha Hin NW K).
Qed.

Lemma fk_out_trans : forall W LB m1 m2 m3,
  FrameA.fk_keep_out W LB m1 m2 -> FrameA.fk_keep_out W LB m2 m3 -> FrameA.fk_keep_out W LB m1 m3.
Proof. intros W LB m1 m2 m3 H1 H2 a Ha NW K. rewrite (H2 a Ha NW K). exact (H1 a Ha NW K). Qed.

Lemma fk_out_keep : forall W LB m m', FrameA.fk_keep LB m m' -> FrameA.fk_keep_out W LB m m'.
Proof. intros W LB m m' H a Ha _ K. exact (H a Ha K). Qed.

 
Lemma acr_app : forall CI LB a n, ATOP + 4096 <= a -> a + n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB (ATOP + 4096) a n.
Proof. intros CI LB a n H1 H2. left. left. lia. Qed.

Lemma acr_block : forall CI LB b a n, In b LB -> ABase.ab_addr b <= a -> a + n <= ABase.ab_addr b + ABase.ab_size b ->
  AMalloc_iface.aclient_range CI LB (ATOP + 4096) a n.
Proof. intros CI LB b a n Hb H1 H2. right; left. exists b. split; [exact Hb|]. lia. Qed.

Lemma acr_fake : forall CI LB c F fn a n, In (ABase.mkABlock (ABase.ABFake c) F fn) LB -> F <= a -> a + n <= F + fn ->
  AMalloc_iface.aclient_range CI LB (ATOP + 4096) a n.
Proof. intros CI LB c F fn a n Hb H1 H2. left. right; right. exists c, F, fn. split; [exact Hb|]. lia. Qed.

Lemma acr_fake_shadow : forall CI LB c F fn n, In (ABase.mkABlock (ABase.ABFake c) F fn) LB -> F mod 8 = 0 ->
  0 <= F -> 8 * n <= fn -> AMalloc_iface.aclient_range CI LB (ATOP + 4096) (shadow_of F) n.
Proof.
  intros CI LB c F fn n Hb F8 F0 Hn. right; right. right; right. exists c, F, fn. split; [exact Hb|].
  unfold shadow_of, SHB, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.to_euclidean_division_equations. lia.
Qed.

Lemma acr_app_shadow : forall CI LB a n, ATOP <= a -> a mod 8 = 0 -> a + 8 * n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB (ATOP + 4096) (shadow_of a) n.
Proof.
  intros CI LB a n H1 H8 H2. right; right. left.
  unfold shadow_of, SHB, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma acr_ivls : forall CI LB F, Forall (fun p => AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst p) (snd p)) F ->
  Forall (fun iv => AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) (ivls F).
Proof.
  intros CI LB F H. induction H as [|[a n] F Ha HF IH]; cbn; constructor; [| exact IH].
  cbn in *. replace (a + n - a) with n by lia. exact Ha.
Qed.

 
Lemma cells0_of_filled : forall m P n, filled m P (P + 2 * n) (ms_bb 0) -> 0 <= P -> 0 <= n -> P + 2 * n < 2 ^ 64 ->
  cells s6a_segs m P 2 2 n (fun _ => 0).
Proof.
  intros m P n HF HP Hn HT i Hi. unfold cell.
  assert (BA : Mem.bytes_at s6a_segs m (P + 2 * i) (repeat (ms_bb 0) 2)).
  { split; [lia|]. split; [cbn; lia|]. intros k Hk. cbn in Hk.
    unfold Mem.mrd. rewrite HF by (rewrite Mem.wa_unsigned by lia; lia).
    destruct k as [|[|k]]; [reflexivity | reflexivity | lia]. }
  pose proof (Mem.bytes_at_rdn s6a_segs m (P + 2 * i) _ 0 2 BA ltac:(cbn; lia)) as R.
  change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. unfold Mem.wa in R. change (Z_to_bv 64 (P + 2 * i)) with (zw (P + 2 * i)) in R.
  exact R.
Qed.

 
Lemma flag_cell : forall m F (j0 j1 j2 : word) junk FL,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m F
    [Cells.C8 j0; Cells.C8 j1; Cells.C8 j2; Cells.CB (Z.to_nat (AFake_iface.fk_fsize 2 - 32)) junk;
     Cells.C8 (Z_to_bv 64 FL)] ->
  cell s6a_segs m (F + 248) 8 FL.
Proof.
  intros m F j0 j1 j2 junk FL H. apply CellBridge.cell_ov.
  pose proof (Step.rw_cells_read s6a_segs m F _ 248 (Cells.C8 (Z_to_bv 64 FL)) H eq_refl) as R.
  cbn [Cells.csize Cells.cbytes] in R. rewrite CellBridge.le8_Z_to_bv in R. exact R.
Qed.

 
Lemma it_ret_cases : forall ty lens lo codes tbl nx bits work,
  let r := inflate_table ty lens lo codes tbl nx bits work in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = 1 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = -1.
Proof.
  intros ty lens lo codes tbl nx bits work. cbv zeta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret. rewrite inflate_table_phases. cbv zeta.
  destruct (itm_max _ =? 0); [cbn; left; reflexivity|].
  destruct (itm_reject _ _ _); [cbn; right; right; reflexivity|].
  destruct (it_not_enough _ _); [cbn; right; left; reflexivity|].
  destruct (it_loop _ _ _); cbn; [left | right; left]; reflexivity.
Qed.

End FXG.
