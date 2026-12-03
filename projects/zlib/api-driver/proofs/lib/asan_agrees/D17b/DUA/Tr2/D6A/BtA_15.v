(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 2c5eb2d2cc68250a0800bb6771ba04c5 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 15: gen_bitlen's first loop composed
   (parts 12-14) against GenBitlenModel's GB1 / gen_bitlen_loop1, as U's BuildTree6u_7d g_trip / g_loop. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
(* r2: the trees tables' shadow range is stated with shadow_of (           's BtA_2 form), which lia cannot read:
   BtTac6a.bt_acc_hook word for word, with the closed shadow_of terms computed before each bound's lia *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac bt_acc_hook_sh :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; bt_div_lia0] end
      | _ => match goal with H : rng RNG _ _ |- _ =>
               eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia] end
      end
  end.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_sh.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation LOC3 := (BtA_3.LOC3 S sa t).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation xbits := (GenBitlenModel.xbits t).
Local Abbreviation GBASE := (BtA_12.GBASE S sa t).
Local Abbreviation GLR := (BtA_12.GLR S sa t).
Local Abbreviation GLL := (BtA_12.GLL S sa t).
Local Abbreviation GLB := (BtA_12.GLB S sa t).
Local Abbreviation GLX := (BtA_12.GLX S sa t).

Lemma ml_rangeA : 7 <= ML <= 15.
Proof. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.

Lemma base_rangeA : 0 <= BASE < 300 /\ BASE < E.
Proof. pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia. Qed.

Section G1.
Variables (FC HP : arr) (HL HM : Z) (DP : arr) (MC : Z) (Fv FBa mc : Z).
Local Abbreviation W4 DL BC OL SL := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HHM : 1 <= HM <= 571.
Hypothesis LHP : arr_len HP = 573.
Hypothesis PQH : forall h, HM < h < 573 -> 0 <= arr_get HP h < tsize t.

(* the loop's invariant: the state, and the ranges the blocks take *)
Definition GI (m1 m : word -> option byte) (DL BC : arr) (OL SL : Z) : Prop :=
  CI m1 m (W4 DL BC OL SL)
  /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) /\ arr_len DL = tsize t
  /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) /\ arr_len BC = 16
  /\ 0 <= OL < 2 ^ 64 /\ 0 <= SL < 2 ^ 64.

(* the image's shadow the body reads: the extra bits table's, the static tree's *)
Definition GIMG (m : word -> option byte) : Prop :=
  shz s6a_segs m (EXP R6a t) (4 * (E - BASE))
  /\ (STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t)).

Lemma gimg_keep : forall m1 m X, CI m1 m X -> GIMG m1 -> GIMG m.
Proof using F mem0 mem S p PBL ds ra sp sa t RNG HH MC Hmc.
  intros m1 m X (_ & _ & HAG & _) (H1 & H2).
  pose proof HAS as HAS'.
  assert (Hb : forall P len, 0 < len -> 0 <= P -> P + len <= 2147450880 ->
            disj_franges GB (shadow_of P) (Z.of_nat (nshz P len))).
  { intros P len Hl H0' H1'. unfold BtA_1.GB. apply shadow_rng_apart; [exact HAS' | | exact Hl].
    unfold amem_rng, SHB. lia. }
  assert (HX : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= AddrA.d_extra_blbits + 0x4c)
    by (clear - t; destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia).
  pose proof base_rangeA as Hbase.
  split.
  - apply (shz_agree s6a_segs GB m1 m (EXP R6a t) (4 * (E - BASE)) ltac:(lia) ltac:(lia) HAG); [|exact H1].
    apply Hb; lia.
  - intros Cs. pose proof (BtA_2.STP_rodA t Cs) as (Hs1 & Hs2 & _).
    assert (Hsl : 1 <= BtA_2.slenA t) by (clear - t; unfold BtA_2.slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG); [| exact (H2 Cs)].
    apply Hb; lia.
Qed.

Definition CLOBG : list reg := [5; 7; 10; 11; 12; 13; 15; 17; 28; 29; 30]%bv.

(* one iteration: the head, the body when n <= max_code, the latch *)
Lemma g_tripA : forall regs m1 m DL BC OL SL h ovf,
  GI m1 m DL BC OL SL -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa mc -> GIMG m1 -> rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  HM + 1 <= h <= 572 -> 0 <= ovf <= h - (HM + 1) ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GLR regs MC FBa h ovf ->
  exists R m' DL' BC' OL' SL' ovf',
    GenBitlenModel.GB1 t MC (W4 DL BC OL SL) h ovf = (W4 DL' BC' OL' SL', ovf')
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x10a4)) : word) m s6a_rom)
              (mkst R (if h =? 572 then (if ovf' =? 0 then ((waddr! (AddrA.f_build_tree + 0x1624)) : word)
                                         else ((waddr! (AddrA.f_build_tree + 0x1268)) : word))
                       else ((waddr! (AddrA.f_build_tree + 0x10a4)) : word)) m' s6a_rom)
    /\ GI m1 m' DL' BC' OL' SL' /\ GLR R MC FBa (h + 1) ovf' /\ ovf <= ovf' <= ovf + 1
    /\ (forall r : reg, reg_in r CLOBG = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL BC OL SL h ovf HG HZ HLG HIM HRT Hh Hovf Rd HR0.
  pose proof HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL).
  pose proof (gimg_keep m1 m _ HC HIM) as (HXS & HSTS).
  pose proof ml_rangeA as Hml. pose proof (PQH h ltac:(lia)) as Rn.
  pose proof elems_range as He. pose proof tsize_elems as Hte. pose proof Htt as Htt'.
  destruct (BtA_12.gA F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC FBa h ovf
              HC HZ LHP ltac:(lia) ltac:(lia) Rn Rd RDL LDL HR0) as (R1 & m2 & Hms1 & HC1 & HR1 & Hfr1).
  set (n := arr_get HP h) in *. set (ld := arr_get DL (arr_get DL n)) in *.
  pose proof (RDL (arr_get DL n) Rd) as Rld. fold ld in Rld.
  set (bits := if ML <=? ld then ML else ld + 1) in *.
  assert (Hbits : 1 <= bits <= ML) by (subst bits; destruct (Z.leb_spec ML ld); lia).
  pose proof (GenBitlenModel.GB1_flat t MC ds FC DL HP HL HM DP BC OL SL h ovf) as EF. cbv zeta in EF.
  fold n in EF. fold ld in EF.
  replace (ML <? ld + 1) with (ML <=? ld) in EF
    by (destruct (Z.leb_spec ML ld), (Z.ltb_spec ML (ld + 1)); try reflexivity; lia).
  fold bits in EF.
  assert (GDL : (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL n (wrap16 bits)) i < 65536)
                /\ arr_len (arr_set DL n (wrap16 bits)) = tsize t).
  { split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct GDL as (RDL1 & LDL1).
  pose proof (gimg_keep m1 m2 _ HC1 HIM) as (HXS2 & HSTS2).
  destruct (Z.ltb_spec MC n) as [Cl|Cl].
  - destruct (BtA_14.gL F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m2 MC FBa h ovf ld
                ltac:(lia) ltac:(lia) ltac:(lia) HR1) as (R2 & Hms2 & HR2 & Hfr2).
    exists R2, m2, (arr_set DL n (wrap16 bits)), BC, OL, SL, (if ML <=? ld then ovf + 1 else ovf).
    split; [exact EF|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [split; [exact HC1|]; split; [exact RDL1|]; split; [exact LDL1|]; split; [exact RBC|];
            split; [exact LBC|]; split; [exact ROL | exact RSL]|].
    split; [exact HR2|]. split; [destruct (ML <=? ld); lia|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - destruct (BtA_13.gB1 F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m2 FC (arr_set DL n (wrap16 bits)) HP HL HM DP
                BC OL SL MC FBa h ovf ld n bits HC1 HZ ltac:(lia) Hbits RBC LBC HXS2 HRT HR1)
      as (R2 & m3 & Hms2 & HC2 & HR2 & Hfr2).
    pose proof (gimg_keep m1 m3 _ HC2 HIM) as (HXS3 & HSTS3).
    destruct (BtA_14.gB2 F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m3 FC (arr_set DL n (wrap16 bits)) HP HL HM DP
                (arr_set BC bits (wrap16 (arr_get BC bits + 1))) OL SL MC Fv FBa mc h ovf ld n bits HC2 HZ HLG
                ltac:(lia) ltac:(lia) Hbits ROL RSL RFC LFC HSTS3 HRT HR2)
      as (R3 & m4 & Hms3 & HC3 & HR3 & Hfr3).
    destruct (BtA_14.gL F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m4 MC FBa h ovf ld
                ltac:(lia) ltac:(lia) ltac:(lia) HR3) as (R4 & Hms4 & HR4 & Hfr4).
    eexists R4, m4, _, _, _, _, _. split; [exact EF|].
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    split.
    { split; [exact HC3|]. split; [exact RDL1|]. split; [exact LDL1|].
      split; [| split; [rewrite arr_len_set; exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|]]].
      - intros i Hi. rewrite arr_get_set.
        destruct (_ && _); [pose proof (wrap16_range (arr_get BC bits + 1)); lia | apply RBC; exact Hi].
      - destruct (stree_has t); [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | exact RSL]. }
    split; [exact HR4|]. split; [destruct (ML <=? ld); lia|].
    intros r Hr. rewrite (Hfr4 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

(* the loop, from the head at h to its exit (+0x1624 when no overflow, +0x1268 otherwise) *)
Lemma g_loopA : forall f h regs m1 m DL BC OL SL ovf,
  573 - h <= Z.of_nat f ->
  GI m1 m DL BC OL SL -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa mc -> GIMG m1 -> rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  HM + 1 <= h <= 572 -> 0 <= ovf <= h - (HM + 1) ->
  gb1_ok t MC f (W4 DL BC OL SL) h ovf ->
  GLR regs MC FBa h ovf ->
  exists R m' DL' BC' OL' SL' ovf',
    gen_bitlen_loop1 f (W4 DL BC OL SL) t MC BASE ML h ovf = (W4 DL' BC' OL' SL', ovf')
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x10a4)) : word) m s6a_rom)
              (mkst R (if ovf' =? 0 then ((waddr! (AddrA.f_build_tree + 0x1624)) : word)
                       else ((waddr! (AddrA.f_build_tree + 0x1268)) : word)) m' s6a_rom)
    /\ GI m1 m' DL' BC' OL' SL' /\ GLR R MC FBa 573 ovf' /\ ovf <= ovf' <= ovf + (573 - h)
    /\ (forall r : reg, reg_in r CLOBG = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros h regs m1 m DL BC OL SL ovf Hf HG HZ HLG HIM HRT Hh Hovf HOK HR0; [lia|].
  rewrite GenBitlenModel.GL1_step. cbn [GenBitlenModel.gb1_ok] in HOK.
  replace (h <? HEAP_SIZE) with true in *
    by (symmetry; apply Z.ltb_lt; unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia).
  destruct HOK as [Rd HOK]. rewrite bt_Dad, bt_heap_get in Rd.
  destruct (g_tripA regs m1 m DL BC OL SL h ovf HG HZ HLG HIM HRT Hh Hovf Rd HR0)
    as (R1 & m2 & DL1 & BC1 & OL1 & SL1 & ovf1 & E1 & Hms1 & HG1 & HR1 & Ho1 & Hfr1).
  rewrite E1 in HOK |- *.
  destruct (Z.eqb_spec h 572) as [Ch|Ch].
  - rewrite GenBitlenModel.GL1_done by (unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia).
    exists R1, m2, DL1, BC1, OL1, SL1, ovf1. split; [reflexivity|]. split; [exact Hms1|].
    split; [exact HG1|]. subst h. split; [exact HR1|]. split; [lia | exact Hfr1].
  - destruct (IH (h + 1) R1 m1 m2 DL1 BC1 OL1 SL1 ovf1 ltac:(lia) HG1 HZ HLG HIM HRT ltac:(lia) ltac:(lia) HOK HR1)
      as (R2 & m3 & DL2 & BC2 & OL2 & SL2 & ovf2 & E2 & Hms2 & HG2 & HR2 & Ho2 & Hfr2).
    exists R2, m3, DL2, BC2, OL2, SL2, ovf2. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HG2|]. split; [exact HR2|].
    split; [lia|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End G1.
End Walk.
End FXG.
