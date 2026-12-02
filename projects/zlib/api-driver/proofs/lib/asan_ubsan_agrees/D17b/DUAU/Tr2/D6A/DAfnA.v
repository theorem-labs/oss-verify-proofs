(* AU port of the 11-15 text D17b/Both/D6A/DAfnA.v (md5         ): module paths and names by the port rules; image
   literals by AddrAU name (    rules RX1 x1). Proof using pins: 5. *)
(* RETARGET     (                               ,                         ): RX1 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate            (ASan deflate(), census row 16;           item 2): AFN, the exit narrowing FR 336 -> 0 (zlib 1.4, mmap-port             was 352) that
   DeflChainA takes as a Hypothesis and DeflTopA.dparts_at as its last conjunct: at deflate()'s exit, AF at
   FR = DEFL_FR6a gives AF at FR = 0. The frame's shadow (of [sp - 336, sp)) is zero in the call's memory (the caller's
   kit at FR = 0, a premise of DeflTopA.deflate_run6agF_of); it lies in the shadow gap and apart from the fake region,
   and the run writes only ZRFo and the fake frame (DeflFinA.DI_finA), so it is still zero at exit. Template:        's
   DSlA6a_36 (fin_postL's HZ0 / HZM, af_unwidenL) and DSlA6a_35.NG_zrfoL. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflFinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Afn.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (K : Z) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation SP := (sp - DEFL_FR6a).
Local Abbreviation OLB := (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)).
(* three of DeflTopA.deflate_run6agF_of's premises: the caller's kit (FR = 0), the fake frame apart from the regions,
   and the frame inside the window *)
Hypothesis HA00 : DKHA ROM mem S p zp ds flush ra sp K 0.
Hypothesis HFKA : DeflApiF6a.fakeA S p zp ds sp K L LB.
Hypothesis KFR : DEFL_FR6a < K.

(* DeflCallFbF6a's disj_appB / fake_disj_shB, restated here at fakeA (that file's global Zify flag stays out of this
   file's closure) *)
Lemma disj_appN : forall F G a n, disj_franges F a n -> disj_franges G a n -> disj_franges (F ++ G) a n.
Proof using .
  intros F G a n D1 D2 x Hx Hin. apply in_franges_appA in Hin as [Hin|Hin]; [exact (D1 x Hx Hin) | exact (D2 x Hx Hin)].
Qed.

Lemma fake_disj_shN : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using HFKA.
  intros P len HP Hl HT Hap y Hy Hin. pose proof HFKA as (FA & F8 & FI & _).
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hy. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin. unfold shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 HP Hl HT Hap. Z.div_mod_to_equations. lia.
Qed.

(* ZRFo lies in LowMem / HighMem (DSlA6a_35.NG_zrfoL's text at the caller's kit) *)
Lemma NG_zrfoN : forall olen, 0 <= olen <= OLB ->
  forall x, in_franges (ZRFo K S sp p zp ds olen) x -> x < SHB \/ HIGHMEM_LO <= x.
Proof using HA00.
  intros olen Hol x Hx.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA00) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA00) as HHI.
  unfold ZRFo in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx HHI | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
    | clear - Hx A7 Hol]; lia.
Qed.

(** * The frame's shadow given back (DSlA6a_36.af_unwidenL's text at FR = DEFL_FR6a) *)
Lemma af_unwidenN : forall (m : word -> option byte),
  AF6a S p zp ds sp K DEFL_FR6a m -> shz0 s6a_segs m (sp - DEFL_FR6a) DEFL_FR6a -> AF6a S p zp ds sp K 0 m.
Proof using HA00 KFR.
  intros m (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15) HZ.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA00) as (Hs16 & HK16 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA00) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof KFR as HF1. unfold DEFL_FR6a in *.
  assert (H1 : (sp - K) mod 8 = 0) by (clear - Hs16 HK16; Z.div_mod_to_equations; lia).
  assert (H2 : (sp - 256) mod 8 = 0) by (clear - Hs16; Z.div_mod_to_equations; lia).
  unfold AF6a. do 8 (split; [assumption|]). split.
  - unfold StackA.stk_shz0 in *.
    replace (sp - 256 - (K - 256)) with (sp - K) in A9 by lia.
    replace (sp - 0 - (K - 0)) with (sp - K) by lia. replace (K - 0) with ((K - 256) + 256) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | exact H1 | replace (sp - K + (K - 256)) with (sp - 256) by lia; exact H2
                                | lia | exact A9 | replace (sp - K + (K - 256)) with (sp - 256) by lia; exact HZ].
  - repeat (split; [assumption|]). assumption.
Qed.

(** * AFN: DeflChainA's Hypothesis, in its own form (ANC = anchorA at the call's memory) *)
Lemma afn_okA : forall m0 m1 M X, anchorA ROM mem S p zp ds flush ra sp K L m0 ->
  agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) mem m1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM m0 S p zp ds sp K DEFL_FR6a m1 M X -> AF6a S p zp ds sp K DEFL_FR6a M ->
  AF6a S p zp ds sp K 0 M.
Proof using HA00 HFKA KFR.
  intros m0 m1 M X Han Hag HDI HAF.
  pose proof Han as (Ham & _ & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA00) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof KFR as HF1. unfold DEFL_FR6a in HF1.
  (* the memory DI is relative to (the anchor's) against m1: the frame and the fake frame *)
  assert (Hag0 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m0 m1).
  { intros x Hx. pose proof (Ham x ltac:(intro H; apply Hx; cbn [in_franges]; right; exact H)) as E1.
    pose proof (Hag x Hx) as E2. congruence. }
  destruct (DI_finA ROM m0 S p zp ds sp K DEFL_FR6a ((SP, DEFL_FR6a) :: FrameA.fake_out L) (FrameA.fake_out L)
              m1 M X ltac:(unfold DEFL_FR6a; lia) HDI Hag0)
    as (_ & HagO & _).
  { intros x Hx. apply in_franges_appA. cbn [in_franges] in Hx. destruct Hx as [Hx|Hx]; [left | right; exact Hx].
    unfold ZRFo. cbn [in_franges]. left. unfold DEFL_FR6a in Hx. lia. }
  (* the call's memory against the exit's: outside ZRFo and the fake frame *)
  assert (HagM : agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X)))) ++ FrameA.fake_out L)
                   mem M).
  { intros x Hx. pose proof (Ham x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E1.
    pose proof (HagO x Hx) as E2. congruence. }
  (* the output length at exit within the caller's output region (DI's CST) *)
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & _).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  assert (Hol' : 0 <= Z.of_nat (length (cs_out_rev (ds_strm X))) <= OLB) by (clear - Eout Hao Hol; lia).
  (* the frame's shadow: zero at entry (the caller's AF), apart from ZRFo (the shadow gap) and from the fake region *)
  pose proof HFKA as (_ & _ & _ & FR9 & _). unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  apply Forall_cons_iff in FR9 as [FA0 _]. cbn [fst snd] in FA0.
  assert (HZ0 : shz0 s6a_segs mem (sp - DEFL_FR6a) DEFL_FR6a).
  { pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA00) as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _).
    unfold StackA.stk_shz0 in A9.
    eapply DeflKitA6a.shz0_sub; [exact A9 | ..]; clear - HHI HF1; unfold DEFL_FR6a; lia. }
  assert (HZM : shz0 s6a_segs M (sp - DEFL_FR6a) DEFL_FR6a).
  { eapply ShadowE1.shz0_agree; [exact HagM | | exact HZ0].
    apply disj_appN.
    - apply nogap_apart_shadow; [exact (NG_zrfoN _ Hol') | ..]; clear - HHI HF1; unfold DEFL_FR6a; lia.
    - apply (fake_disj_shN (sp - DEFL_FR6a) DEFL_FR6a);
        [clear - HHI HF1; unfold DEFL_FR6a; lia | unfold DEFL_FR6a; lia | clear - HHI; unfold DEFL_FR6a; lia
        | clear - FA0 HF1; unfold DEFL_FR6a; destruct FA0; [left | right]; lia]. }
  exact (af_unwidenN M HAF HZM).
Qed.

End Afn.
End FXG.
