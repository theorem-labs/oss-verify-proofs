(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             It6a_22 re-walked onto the both image (ASan + UBSan).
   The both body is + 0x15c .. + 0xcc0, assembled from the both pieces. The registers of the both code: root (bits)
   a4, max a5, min a2, pb's shadow address a3 (ASan: a3, a4, a5, a2); the frame clauses of the both pieces are wider
   (count_phase writes t0, t1 and a0 .. a7), so the kept-register facts are stated over one list. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's whole body (            +0x15c .. +0xab8) against
   ItableModel.inflate_table_phases: the count, max (>= 2: root / min, then the over-subscription check; 1: the
   max = 1 check; 0: the two invalid-code entries), then body_tail. From the model's it_safe (ItCovMain.it_safe_true
   at the statement level): the sort's bounds and the main loop's it_loop_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_19. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_21.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.I6AF Require ItPicA.   (* zlib 1.4: the CODES bound work[sym] < match *)
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac slia := Zify.zify; xlia zchecker.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the model's root on max >= 1 *)
Lemma itm_root_rng : forall bits mx mn, 1 <= bits <= 15 -> 1 <= mn <= mx -> mx <= 15 -> 1 <= itm_root bits mx mn <= 15.
Proof using.
  intros bits mx mn Hb Hm Hx. unfold itm_root.
  destruct (Z.ltb_spec mx bits); cbv beta iota; [destruct (Z.ltb_spec mx mn) | destruct (Z.ltb_spec bits mn)]; slia.
Qed.

(** a complete or incomplete check leaves left >= 0 *)
Lemma ovl_nonneg : forall cnt, ovfail cnt 15 = false -> 0 <= ovl cnt 15.
Proof using. intros cnt H. cbn [ovfail] in H. apply orb_false_iff in H as (_ & H). apply Z.ltb_ge in H. exact H. Qed.

Section Body.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {nx bits : Z} {tbl0 wk0 : arr}.
Hypothesis Hrod : rod6a_clear M0.
Hypothesis HrodW : forall x, ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F s1) x.
Hypothesis Hshlb : shz s6a_segs M0 LBASE_A 62.
Hypothesis Hshle : shz s6a_segs M0 LEXT_A 62.
Hypothesis Hshdb : shz0 s6a_segs M0 DBASE_A 64.
Hypothesis Hshde : shz0 s6a_segs M0 DEXT_A 64.
Hypothesis Hcty : cty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty.
Hypothesis Hnx : 0 <= nx /\ nx + InftreesCoverage.it_room ty <= 1444.
Hypothesis Hlw0 : arr_len wk0 = 288.
Hypothesis Hltb : arr_len tbl0 = 1444.
Hypothesis Hllens : arr_len lens = 320.
Hypothesis Hbits : 1 <= bits <= 15.
Hypothesis Hsafe : it_safe ty lens lo codes tbl0 nx bits wk0 = true.
(* zlib 1.4 (                 ): the call's facts ItCovMain.it_safe_true is proved from, for ItPicA's invariant *)
Hypothesis Hcd : 0 <= codes <= 288.
Hypothesis Hl15 : forall s, 0 <= s < codes -> 0 <= arr_get lens (lo + s) <= 15.
Hypothesis HtyC : ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7).
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation CNT := (itm_count lens lo codes).
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac keepk Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

Lemma cty_rng : 0 <= cty < 4.
Proof using Hcty Hnx Hsafe HtyC. rewrite Hcty. destruct ty; cbn; slia. Qed.
Lemma room_rng : 0 <= nx /\ nx + 2 <= 1444.
Proof using Hcty Hnx Hsafe HtyC. pose proof Hnx as H. unfold InftreesCoverage.it_room in H. destruct ty; unfold ENOUGH_LENS, ENOUGH_DISTS in H; slia. Qed.

(** the model's reject at the check's exits *)
Lemma reject_ge2 : forall mx, 2 <= mx ->
  itm_reject ty mx (it_left_check CNT) = ovfail CNT 15 || negb (ovl CNT 15 =? 0).
Proof using.
  intros mx Hm. unfold itm_reject. rewrite it_left_check_rec, ovl_left_rec.
  destruct (ovfail CNT 15) eqn:E; [reflexivity|]. cbn [orb].
  pose proof (ovl_nonneg _ E). replace (mx =? 1) with false by (symmetry; apply Z.eqb_neq; slia). rewrite orb_true_r, andb_true_r.
  destruct (Z.eqb_spec (ovl CNT 15) 0), (Z.ltb_spec 0 (ovl CNT 15)); cbn; slia.
Qed.
Lemma reject_eq1 :
  itm_reject ty 1 (it_left_check CNT) = ovfail CNT 15 || (negb (ovl CNT 15 =? 0) && (cty =? 0)).
Proof using Hcty Hnx Hsafe HtyC.
  unfold itm_reject. rewrite it_left_check_rec, ovl_left_rec.
  destruct (ovfail CNT 15) eqn:E; [reflexivity|]. cbn [orb].
  pose proof (ovl_nonneg _ E). rewrite Hcty. cbn [Z.eqb negb orb]. rewrite orb_false_r.
  replace (codetype_eqb ty CODES) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty =? 0) by (destruct ty; reflexivity).
  destruct (Z.eqb_spec (ovl CNT 15) 0), (Z.ltb_spec 0 (ovl CNT 15)); cbn; slia.
Qed.

Lemma body_run : forall regs m,
  KC regs -> IM m (itm_count_k lens lo 0) wk0 tbl0 NXT bits (SV0 S F) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word) m' s6a_rom)
   /\ BPOST (M0:=M0) (S:=S) (pb:=pb) (F:=F) (s1:=s1) (spb:=spb) (inflate_table ty lens lo codes tbl0 nx bits wk0) (getr regs 8) (getr regs 18) (getr regs 26)
             (getr regs 3) (getr regs 4) R m'.
Proof using B FPI Hbits Hcd Hcty Hl15 Hllens Hltb Hlw0 Hnx Hrod HrodW Hsafe Hshdb Hshde Hshlb Hshle HtyC.
  fpi_facts FPI.
  intros regs m HK HM.
  assert (HSV0 : SVin (SV0 S F)) by (apply SVin_b; reflexivity).
  pose proof HK as HK'. destruct HK' as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
  destruct (count_phase B m wk0 tbl0 NXT bits (SV0 S F) regs HK HM HSV0) as (R1 & m1 & Hms1 & HK1 & HM1 & Hfr1).
  rewrite <- itm_count_eq in HM1.
  destruct (blk_MX B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R1 HK1 HM1 Hbits) as (R2 & Hms2 & HK2 & A14 & A13 & A15 & Hfr2).
  assert (Hk2 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R2 k = getr regs k).
  { intros k Hk. rewrite (Hfr2 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hfr1. exact Hk. }
  destruct (find_max_rec_spec CNT 16 15 ltac:(slia) ltac:(slia)) as (HM0 & HMnz & HMz). cbv zeta in HM0, HMnz, HMz.
  set (M := find_max_rec CNT 16 15) in *.
  assert (EMX : M = itm_max CNT) by (unfold M; symmetry; apply itm_max_rec).
  rewrite inflate_table_phases. cbv zeta. rewrite itm_max_rec. fold M.
  pose proof Hsafe as Hs. unfold it_safe in Hs. cbv zeta in Hs. rewrite Hlw0, Hllens, Hltb, itm_max_rec in Hs. fold M in Hs.
  apply andb_prop in Hs as (_ & Hs).
  pose proof HM1 as HM1'. destruct HM1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
  destruct (Z.leb_spec 2 M) as [E2|E2].
  - (* max >= 2 *)
    replace (M =? 0) with false in Hs |- * by (symmetry; apply Z.eqb_neq; slia).
    rewrite itm_min_rec in Hs |- * by slia.
    set (mn := find_min_rec CNT M 16 1) in *.
    destruct (find_min_rec_spec CNT M 16 1 ltac:(slia) ltac:(slia)) as (HN0 & _ & _). cbv zeta in HN0. fold mn in HN0.
    destruct (rootmin_phase B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R2 M HK2 HM1 Hbits ltac:(slia) A14 (A15 E2))
      as (R3 & Hms3 & HK3 & B15 & B14 & B12 & B11 & Hfr3).
    fold mn in B14, B12.
    destruct (blk_OV B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R3 HK3 HM1 cty_rng B11) as (R4 & Hms4 & HK4 & Hneg & Hfr4).
    rewrite (reject_ge2 M E2) in Hs |- *.
    destruct (ovfail CNT 15 || negb (ovl CNT 15 =? 0)) eqn:Erj.
    + (* over-subscribed or incomplete: -1 *)
      exists R4, m1. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
      split; [exact (Hneg eq_refl)|]. split; [exists CNT, (SV0 S F); split; [apply IM_up; exact HM1 | exact HSV0]|].
      assert (Hk4 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R4 k = getr regs k).
      { intros k Hk. rewrite (Hfr4 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)).
        rewrite (Hfr3 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk2. eapply reg_in_sub; [| exact Hk]; reflexivity. }
      split; [rewrite (Hk4 8%bv) by reflexivity; reflexivity|]. split; [rewrite (Hk4 18%bv) by reflexivity; reflexivity|].
      split; [rewrite (Hk4 26%bv) by reflexivity; reflexivity|]. split; [keepk Hk4 K27|]. split; [keepk Hk4 K2|].
      split; [rewrite (Hk4 3%bv) by reflexivity; reflexivity | rewrite (Hk4 4%bv) by reflexivity; reflexivity].
    + (* complete: the tail *)
      rewrite ?Erj in Hs. cbv beta iota in Hs. apply andb_prop in Hs as (Hsort & Hs).
      assert (EMN : mn = itm_min CNT (itm_max CNT)) by (rewrite <- EMX; unfold mn; symmetry; apply itm_min_rec; slia).
      assert (HMX1 : 1 <= itm_max CNT) by (rewrite <- EMX; slia).
      assert (HRJ : itm_reject ty (itm_max CNT) (it_left_check CNT) = false)
        by (rewrite <- EMX, (reject_ge2 M E2); exact Erj).
      destruct (body_tail B Hrod HrodW Hshlb Hshle Hshdb Hshde Hcty Hnx Hlw0 R4 m1 M mn
                  (ItPicA.PIcA ty lens lo codes nx bits) HK4 HM1
                  ltac:(keepk Hfr4 B14) ltac:(keepk Hfr4 B15) ltac:(keepk Hfr4 B12)
                  ltac:(rewrite (Hfr4 13%bv), (Hfr3 13%bv) by reflexivity; exact A13) ltac:(slia)
                  ltac:(apply itm_root_rng; slia) Hsort
                  ltac:(intros Hne; rewrite Hne in Hs; apply andb_prop in Hs as (_ & Hl); exact Hl)
                  (ItPicA.pica_w ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ)
                  (ItPicA.pica_step_eq ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ M mn EMX EMN)
                  (ItPicA.pica_init_eq ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ M mn EMX EMN))
        as (R5 & m5 & Hms5 & HP5).
      exists R5, m5. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
      assert (Hk4 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R4 k = getr regs k).
      { intros k Hk. rewrite (Hfr4 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)).
        rewrite (Hfr3 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk2. eapply reg_in_sub; [| exact Hk]; reflexivity. }
      rewrite (Hk4 8%bv), (Hk4 18%bv), (Hk4 26%bv), (Hk4 3%bv), (Hk4 4%bv) in HP5 by reflexivity. exact HP5.
  - (* max <= 1: +0xc14 *)
    destruct (blk_C14 B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R2 HK2 HM1 A14 Hbits) as (R3 & Hms3 & HK3 & Hc1 & Hfr3).
    replace (2 <=? M) with false in Hms2 by (symmetry; apply Z.leb_gt; slia).
    assert (Hk3 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R3 k = getr regs k).
    { intros k Hk. rewrite (Hfr3 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk2.
      eapply reg_in_sub; [| exact Hk]; reflexivity. }
    destruct (Z.eqb_spec (arr_get CNT 1) 0) as [E1|E1].
    + (* max = 0 *)
      assert (EM : M = 0).
      { destruct HMnz as [HMnz|HMnz]; [exact HMnz|]. destruct (Z.eq_dec M 0) as [|Hne]; [assumption|].
        exfalso. apply HMnz. replace M with 1 by slia. exact E1. }
      rewrite EM. cbn [Z.eqb].
      destruct (blk_M0 B m1 CNT wk0 tbl0 bits nx R3 HK3 ltac:(rewrite (Hfr3 13%bv) by reflexivity; exact A13) HM1
                  (proj1 room_rng) (proj2 room_rng))
        as (R4 & m4 & Hms4 & HM4 & HK4 & A10 & Hfr4).
      exists R4, m4. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
      split; [exact A10|]. split; [exists CNT, (SV0 S F); split; [apply IM_up; exact HM4 | exact HSV0]|].
      assert (Hk4 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R4 k = getr regs k).
      { intros k Hk. rewrite (Hfr4 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk3. exact Hk. }
      split; [rewrite (Hk4 8%bv) by reflexivity; reflexivity|]. split; [rewrite (Hk4 18%bv) by reflexivity; reflexivity|].
      split; [rewrite (Hk4 26%bv) by reflexivity; reflexivity|]. split; [keepk Hk4 K27|]. split; [keepk Hk4 K2|].
      split; [rewrite (Hk4 3%bv) by reflexivity; reflexivity | rewrite (Hk4 4%bv) by reflexivity; reflexivity].
    + (* max = 1 *)
      assert (EM : M = 1) by (destruct (Z.eq_dec M 0) as [E0|E0]; [rewrite E0 in HMz; specialize (HMz 1 ltac:(slia)); congruence | slia]).
      destruct (Hc1 E1) as (C14 & C15 & C12 & C11).
      rewrite EM in Hs |- *. cbn [Z.eqb] in Hs |- *.
      rewrite itm_min_rec in Hs |- * by slia.
      assert (Emn : find_min_rec CNT 1 16 1 = 1).
      { destruct (find_min_rec_spec CNT 1 16 1 ltac:(slia) ltac:(slia)) as (N0 & _ & _). cbv zeta in N0. slia. }
      rewrite Emn in Hs |- *.
      assert (Ert : itm_root bits 1 1 = 1) by (unfold itm_root; destruct (Z.ltb_spec 1 bits); cbn; destruct (Z.ltb_spec bits 1); slia).
      assert (Hz : forall l, 2 <= l <= 15 -> arr_get CNT l = 0) by (intros l Hl; apply HMz; slia).
      pose proof (Bc 1 ltac:(slia)) as B1.
      destruct (blk_OV1 B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R3 HK3 HM1 cty_rng C11 ltac:(slia) Hz)
        as (R4 & Hms4 & HK4 & Hneg & Hfr4).
      assert (Hk4 : forall k, reg_in k [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R4 k = getr regs k).
      { intros k Hk. rewrite (Hfr4 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk3.
        eapply reg_in_sub; [| exact Hk]; reflexivity. }
      rewrite reject_eq1 in Hs |- *.
      destruct (ovfail CNT 15 || (negb (ovl CNT 15 =? 0) && (cty =? 0))) eqn:Erj.
      * (* over-subscribed, or incomplete CODES: -1 *)
        exists R4, m1. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
        split; [exact (Hneg eq_refl)|]. split; [exists CNT, (SV0 S F); split; [apply IM_up; exact HM1 | exact HSV0]|].
        split; [rewrite (Hk4 8%bv) by reflexivity; reflexivity|]. split; [rewrite (Hk4 18%bv) by reflexivity; reflexivity|].
        split; [rewrite (Hk4 26%bv) by reflexivity; reflexivity|]. split; [keepk Hk4 K27|]. split; [keepk Hk4 K2|].
      split; [rewrite (Hk4 3%bv) by reflexivity; reflexivity | rewrite (Hk4 4%bv) by reflexivity; reflexivity].
      * (* the tail at max = min = root = 1 *)
        rewrite ?Erj in Hs. cbv beta iota in Hs. apply andb_prop in Hs as (Hsort & Hs).
        pose proof (eq_trans (eq_sym EM) EMX) as EMX1.
        assert (EMN1 : 1 = itm_min CNT (itm_max CNT)).
        { rewrite <- EMX1. rewrite itm_min_rec by slia. symmetry. exact Emn. }
        assert (HMX1 : 1 <= itm_max CNT) by (rewrite <- EMX1; slia).
        assert (HRJ : itm_reject ty (itm_max CNT) (it_left_check CNT) = false)
          by (rewrite <- EMX1, reject_eq1; exact Erj).
        destruct (body_tail B Hrod HrodW Hshlb Hshle Hshdb Hshde Hcty Hnx Hlw0 R4 m1 1 1
                    (ItPicA.PIcA ty lens lo codes nx bits) HK4 HM1
                    ltac:(rewrite Ert; keepk Hfr4 C14) ltac:(keepk Hfr4 C15) ltac:(keepk Hfr4 C12)
                    ltac:(rewrite (Hfr4 13%bv), (Hfr3 13%bv) by reflexivity; exact A13) ltac:(slia)
                    ltac:(rewrite Ert; slia) Hsort
                    ltac:(intros Hne; rewrite Hne in Hs; apply andb_prop in Hs as (_ & Hl); exact Hl)
                    (ItPicA.pica_w ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ)
                    (ItPicA.pica_step_eq ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ 1 1 EMX1 EMN1)
                    (ItPicA.pica_init_eq ty lens lo codes nx bits tbl0 wk0 Hcd Hl15 HtyC Hbits Hlw0 HMX1 HRJ 1 1 EMX1 EMN1))
          as (R5 & m5 & Hms5 & HP5).
        exists R5, m5. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
          eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
        rewrite (Hk4 8%bv), (Hk4 18%bv), (Hk4 26%bv), (Hk4 3%bv), (Hk4 4%bv) in HP5 by reflexivity. exact HP5.
Qed.
End Body.
End FXG.
