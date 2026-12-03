(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallF.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Ltac sharK :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
  rewrite ?Z2Nat.id in * by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.

 
Lemma sh_cs_FK : forall (FA F x : Z), 17594333495296 + 16384 <= FA -> FA <= 2 ^ 47 ->
  ((AddrAUS.img_hi <= F /\ F + 64 <= 2147446784) \/ 17594333495296 <= F) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (FA - 16384) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (FA - 16384) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (FA - 16384) 16384) ->
  F + 56 <= x < F + 64 -> False.
Proof.
  intros FA F x H1 H2 HF H Hx. unfold shadow_of, SHB, nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  change (2 ^ 3) with 8 in H. rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma sh_geK : forall a, 0 <= a -> 2147450880 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_lowerK : forall a, AddrAUS.img_hi <= a -> 2147450880 + (addr! (AddrAUS.img_hi / 8)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_upK : forall a, 0 <= a -> a + 64 <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a + 8 <= 17594333495296.
Proof. intros a H0 H1. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_fakeK : forall a, 0 <= a -> a + (addr! AFake_iface.FAKESZ) <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a + (addr! (AFake_iface.FAKESZ / 8)) <= 17594333495296.
Proof. intros a H0 H1. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma tab_shK : forall P len x, 0 <= P -> P + len <= AddrAUS.img_hi -> 0 < len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) -> 2147450880 <= x < 2147450880 + (addr! (AddrAUS.img_hi / 8)).
Proof.
  intros P len x H0 H1 H2 H. unfold shadow_of, SHB, nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  change (2 ^ 3) with 8 in H. rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section KeepA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

   
  Lemma ent_fkpA : forall (R0 : bvmap 5 word) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F flagp : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk flagp (flagp + 1) -> flagp + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP -> (flagp + 1 <= F \/ F + 64 <= flagp) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG flagp 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallB.fkpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) RNG flagp.
  Proof using.
    intros R0 L RNG SP lo pv S inp n outp ocap W WN flush TOT0 F flagp AL LS ABK FT FD RF.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    unfold A_infwStmt.INFW_STACK_A in LS.
    unfold InflA_CallB.fkpA, ZcInfWEA.infw_cvZA. cbn [ca_sp ca_NF].
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK.
    split; [lia|]. split; [lia|]. split; [exact FD|]. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia| exact RF].
  Qed.

   
  Lemma ent_keepA : forall (R0 : bvmap 5 word) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (m' : mem)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F flagp : Z) (j0 j1 j2 : word) (jk : list byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F (F + 64) -> F mod 64 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F -> F + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> (pv + 112 <= F \/ F + 64 <= pv) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> (S + 7176 <= F \/ F + 64 <= S) ->
    0 <= ocap -> (0 < ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp ocap /\ (outp + ocap <= F \/ F + 64 <= outp)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 32 jk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz flagp)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F 64 ->
    (forall x : word, bv_unsigned x = flagp -> m' x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m' ->
    forall (M2 : mem) (put0 put1 : Z), 0 <= put0 -> put1 <= ocap ->
      (forall x : word,
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallF.bodyXA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) put0 put1
             (bv_unsigned x) -> M2 x = m' x) ->
      (forall x, m' x <> None -> M2 x <> None) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallB.fkfA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) M2 flagp
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M2.
  Proof using.
    intros R0 L m' SP lo pv S inp n outp ocap W WN flush TOT0 F flagp j0 j1 j2 jk AL HL LS SP47 ABK F64 FKA FF FT
      PVA PVF SAM SF OC0 OPOS FRC SWF FLM CKT M2 put0 put1 P0 P1 HK GR.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in LS.
    set (FA := fa_ofA SP) in *.
    set (FK := ABase.al_fake L) in *.
    unfold AFake_iface.FAKESZ in *.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK, FKA.
    unfold amem_rng, HIGHMEM_LO in PVA, SAM, HL.
     
    assert (OUT : put1 <= put0 \/ (0 < ocap /\ (outp + ocap <= F \/ F + 64 <= outp)
                                   /\ ((0 <= outp /\ outp + ocap <= SHB) \/ (17594333495296 <= outp /\ outp + ocap <= 2 ^ 47)))).
    { destruct (Z_le_gt_dec put1 put0) as [E|E]; [left; exact E| right].
      assert (OP : 0 < ocap) by lia. destruct (OPOS OP) as (A1 & A2). unfold amem_rng, HIGHMEM_LO in A1.
      split; [exact OP|]. split; [exact A2| exact A1]. }
    clear OPOS.
     
    set (BX := [(FA, SP - FA); (F, 24); (F + 32, 4); (shadow_of F, 8); (FA - IA_CSTK, IA_CSTK);
                (shadow_of (FA - IA_CSTK), Z.of_nat (nshz (FA - IA_CSTK) IA_CSTK)); (S, 7176); (pv, 112);
                (outp + put0, put1 - put0)] ++ A_infwEntry.fk_scrA L F).
    assert (AG2 : agree_out BX m' M2).
    { intros x Hx. apply HK. intros HB. apply Hx. unfold InflA_CallF.bodyXA, ZcInfWEA.infw_cvZA in HB.
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP ca_SCR] in HB. fold FA in HB.
      unfold BX. cbn [in_franges app].
      destruct HB as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]].
      - left. lia.
      - right; left. lia.
      - right; right; left. lia.
      - right; right; right; left. lia.
      - do 4 right. left. lia.
      - do 5 right. left. lia.
      - do 6 right. left. lia.
      - do 7 right. left. lia.
      - do 8 right. left. lia.
      - do 9 right. exact H. }
     
    pose proof (IbE3aA.rw_cells_cell8A m' F _ 56%nat flagp FRC eq_refl) as C56. cbn [Z.of_nat] in C56.
    assert (SHM : forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> m' x <> None).
    { intros x Hx. apply (IbE3aA.mapped_of_wr_atA m' (shadow_of F) 8).
      - unfold shw in SWF. replace (Z.of_nat (nshz F 64)) with 8 in SWF; [exact SWF|].
        unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((F + 64 - 1) / 8 - F / 8 + 1) with 8 by (clear - F64; Z.div_mod_to_equations; lia). reflexivity.
      - right. clear - ABK. sharK.
      - lia. }
     
    assert (DC : disj_franges BX (F + 56) 8).
    { intros x Hx Hin. unfold BX in Hin. cbn [in_franges app] in Hin.
      unfold A_infwEntry.fk_scrA, AFake_iface.FAKESZ in Hin. cbn [in_franges] in Hin. fold FK in Hin.
      unfold IA_CSTK in *.
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [clear - ABK Hx H; sharK|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [exact (sh_cs_FK FA F x ltac:(lia) ltac:(lia) ltac:(lia) H ltac:(lia))|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [| destruct Hin].
      pose proof (sh_geK FK ltac:(lia)) as G1. pose proof (sh_fakeK FK ltac:(lia) ltac:(lia)) as G2.
      clear - ABK FKA FF FT Hx H G1 G2. clearbody FK. change ((addr! AFake_iface.FAKESZ) / 8) with (addr! (AFake_iface.FAKESZ / 8)) in *.
      set (sK := shadow_of FK) in *. clearbody sK. lia. }
     
    assert (DT : forall P len, 0 <= P -> P + len <= AddrAUS.img_hi -> 0 < len -> disj_franges BX (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 x Hx Hin. unfold BX in Hin. cbn [in_franges app] in Hin.
      unfold A_infwEntry.fk_scrA, AFake_iface.FAKESZ in Hin. cbn [in_franges] in Hin. fold FK in Hin.
      unfold IA_CSTK in *.
      pose proof (tab_shK P len x H0 H1 H2 Hx) as TB.
      pose proof (sh_lowerK F ltac:(lia)) as LF. pose proof (sh_lowerK (FA - 16384) ltac:(lia)) as LC.
      pose proof (sh_lowerK FK ltac:(lia)) as LK.
      clear - Hin TB LF LC LK ABK FKA FF FT Fa1 LS HL PVA SAM OUT P0 P1.
      clearbody FA FK. unfold SHB in *. change ((addr! AFake_iface.FAKESZ) / 8) with (addr! (AFake_iface.FAKESZ / 8)) in *.
      set (s1 := shadow_of F) in *. set (s2 := shadow_of (FA - 16384)) in *. set (s3 := shadow_of FK) in *.
      set (n2 := Z.of_nat (nshz (FA - 16384) 16384)) in *. clearbody s1 s2 s3 n2.
      repeat (destruct Hin as [H|Hin]; [lia|]).
      destruct Hin. }
    pose proof CKT as (T1 & T2 & T3).
    assert (BT1 : 0 <= AddrAUS.d_crc_table /\ AddrAUS.d_crc_table + 1024 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BT2 : 0 <= AddrAUS.d_crc_braid_table /\ AddrAUS.d_crc_braid_table + 4096 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BT3 : 0 <= AddrAUS.d_x2n_table /\ AddrAUS.d_x2n_table + 128 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    split.
    - unfold InflA_CallB.fkfA, ZcInfWEA.infw_cvZA. cbn [ca_NF].
      split; [intros x Hx; apply GR; exact (SHM x Hx)|].
      split; [| intros x Hx; apply GR; exact (FLM x Hx)].
      apply (cell_agree_out s6a_segs BX m' M2 (F + 56) 8 flagp AG2 DC); [lia | lia | exact C56].
    - split; [| split].
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrAUS.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrAUS.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrAUS.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.
End KeepA.
