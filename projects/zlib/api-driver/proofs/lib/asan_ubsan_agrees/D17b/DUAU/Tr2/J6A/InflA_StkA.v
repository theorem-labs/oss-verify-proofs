(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                  (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(* inflate() on ASan, G6 (g-residue,           ): LMEMA across a callee that uses its own window [CSP - 8k, CSP) of
   the callees' 16 KiB stack and gives back that window's zero shadow (adler32: 160 bytes, crc32: 144, as the AUB21
   contracts state them): J6BA/IbStk6a's 4 KiB split / join for any 8-byte multiple, and ia_rd_CS: every range LMEMA
   reads is apart from the callees' stack and its shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma stkk_split : forall (m : word -> option byte) (sp k : Z), sp mod 8 = 0 -> 16384 <= sp -> 0 < k < 2048 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m sp 16384 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sp - 16384) (8 * (2048 - k)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m sp (8 * k).
Proof.
  intros m sp k Hm Hsp Hk H. unfold StackA.stk_shz0 in *.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  pose proof (shz0_split m (sp - 16384) (2048 - k) k Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as E.
  replace (8 * (2048 - k + k)) with 16384 in E by lia.
  replace (sp - 16384 + 8 * (2048 - k)) with (sp - 8 * k) in E by lia.
  exact (proj1 E H).
Qed.

Lemma stkk_join : forall (m m' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (sp k : Z), sp mod 8 = 0 -> 16384 <= sp ->
  0 < k < 2048 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 16384)) (2048 - k) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m sp 16384 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp (8 * k) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp 16384.
Proof.
  intros m m' F sp k Hm Hsp Hk HA D H16 Hk8. unfold StackA.stk_shz0 in *.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  pose proof (shz0_split m' (sp - 16384) (2048 - k) k Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as E.
  replace (8 * (2048 - k + k)) with 16384 in E by lia.
  replace (sp - 16384 + 8 * (2048 - k)) with (sp - 8 * k) in E by lia.
  apply (proj2 E). split; [|exact Hk8].
  pose proof (proj1 (stkk_split m sp k Hm Hsp Hk H16)) as L.
  eapply ShadowE1.shz0_agree; [exact HA | | exact L].
  rewrite (nshz_al (sp - 16384) (2048 - k) Hm0 ltac:(lia) ltac:(lia)). rewrite Z2Nat.id by lia. exact D.
Qed.

Lemma stkk_out_sub : forall (sp k x : Z), sp mod 8 = 0 -> 16384 <= sp -> 0 < k < 2048 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp (8 * k)) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp 16384) x.
Proof.
  intros sp k x Hm Hsp Hk H. unfold StackA.stk_out in *.
  assert (Hm0 : (sp - 16384) mod 8 = 0).
  { replace (sp - 16384) with (sp + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  assert (Hmk : (sp - 8 * k) mod 8 = 0).
  { replace (sp - 8 * k) with (sp + (- k) * 8) by lia. rewrite Z.mod_add by lia. exact Hm. }
  pose proof (shadow_of_al (sp - 16384) (2048 - k) Hm0 ltac:(lia) ltac:(lia)) as E1.
  replace (sp - 16384 + 8 * (2048 - k)) with (sp - 8 * k) in E1 by lia.
  rewrite (nshz_al (sp - 8 * k) k Hmk ltac:(lia) ltac:(lia)) in H.
  pose proof (nshz_al (sp - 16384) 2048 Hm0 ltac:(lia) ltac:(lia)) as E3. replace (8 * 2048) with 16384 in E3 by lia.
  rewrite E1 in H. rewrite E3. rewrite Z2Nat.id in H by lia. change (Z.of_nat (Z.to_nat 2048)) with 2048.
  cbn [in_franges] in *. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Stk.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  (** every range LMEMA reads is apart from the callees' stack and its shadow *)
  Lemma ia_rd_CS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) a n.
  Proof.
    intros C a n H x Hx Hin.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_CShi v C) as CHi. pose proof (ia_nfr8 v C) as N8.
    pose proof (ia_d_fC v C) as DFC. pose proof (ia_sh_CN v C) as SCN.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
    unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold IA_SAVE, IA_NFR, IA_CSTK, HIGHMEM_LO in *.
    assert (SHo : forall y, 0 <= y -> 2147450880 <= shadow_of y).
    { intros y Hy. unfold shadow_of, SHB. pose proof (Z.shiftr_nonneg y 3) as K. lia. }
    unfold ia_rd in H. destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - pose proof (SHo (CSP - 16384) ltac:(lia)). lia.
    - (* the frame *)
      pose proof (no_shadow_inS FA (sp - FA) (CSP - 16384) 16384 x Am_F Am_C ltac:(lia)) as K.
      unfold ia_frd in H. lia.
    - destruct (ia_d_sZ v C x ltac:(lia)) as (N1 & _).
      pose proof (no_shadow_inS ZP 112 (CSP - 16384) 16384 x Am_Z Am_C ltac:(lia) ltac:(lia)) as K.
      unfold IA_CSTK in N1. lia.
    - destruct (ia_d_sS v C x ltac:(lia)) as (N1 & _).
      pose proof (no_shadow_inS S 7176 (CSP - 16384) 16384 x Am_S Am_C ltac:(lia) ltac:(lia)) as K.
      unfold IA_CSTK in N1. lia.
    - destruct (ia_d_sI v C x ltac:(lia)) as (N1 & _).
      pose proof (no_shadow_inS I0 NI (CSP - 16384) 16384 x Am_I Am_C ltac:(lia) ltac:(lia)) as K.
      unfold IA_CSTK in N1. lia.
    - destruct (ia_d_sP v C x ltac:(lia)) as (N1 & _).
      pose proof (no_shadow_inS P0 NO (CSP - 16384) 16384 x (Am_P ltac:(lia)) Am_C ltac:(lia) ltac:(lia)) as K.
      unfold IA_CSTK in N1. lia.
    - destruct (ia_d_sW v C x ltac:(lia)) as (N1 & _).
      pose proof (no_shadow_inS WB WN (CSP - 16384) 16384 x (Am_W ltac:(lia)) Am_C ltac:(lia) ltac:(lia)) as K.
      unfold IA_CSTK in N1. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      pose proof (ia_shz_am v C P len HinP HL) as AmP.
      pose proof (no_shadow_inS (CSP - 16384) 16384 P len x Am_C AmP HL) as K.
      pose proof (ia_sh_Cx v C P len) as SX. unfold IA_CSTK in SX.
      assert (HP : (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                   \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                   \/ (P, len) = (IA_ORDER, 38)).
      { unfold ia_shz_rngs in HinP. cbn [In] in HinP.
        destruct HinP as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; rewrite <- E;
          repeat (first [left; reflexivity | right]); try reflexivity. }
      specialize (SX HP). lia.
    - destruct H as [-> ->].
      pose proof (no_shadow_inS (CSP - 16384) 16384 NF 64 x Am_C Am_N ltac:(lia)) as K. rewrite N8 in K.
      unfold IA_CSTK in SCN. lia.
  Qed.

  (** a callee in its own window [CSP - 8k, CSP) keeps LMEMA *)
  Lemma lmemA_stk : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M M' : word -> option byte) (k : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 < k < 2048 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP (8 * k)) M M' ->
    (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP (8 * k) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M'.
  Proof.
    intros w M M' k C HM Hk HA HG Hinv Hk8 Hput.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & _).
    unfold IA_CSTK, HIGHMEM_LO in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (HA' : agree_out (StackA.stk_out CSP IA_CSTK) M M').
    { apply (agree_out_weaken _ _ _ _ HA). intros x Hx. unfold IA_CSTK. exact (stkk_out_sub CSP k x Hm8 ltac:(lia) Hk Hx). }
    apply (lmemA_agree v w M M' _ C HM HA' HG Hinv (ia_rd_CS C)); [| exact Hput].
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk). unfold IA_CSTK in *.
    apply (stkk_join M M' _ CSP k Hm8 ltac:(lia) Hk HA); [| exact Stk | exact Hk8].
    assert (Hmk : (CSP - 8 * k) mod 8 = 0).
    { replace (CSP - 8 * k) with (CSP + (- k) * 8) by lia. rewrite Z.mod_add by lia. exact Hm8. }
    assert (Hm0 : (CSP - 16384) mod 8 = 0).
    { replace (CSP - 16384) with (CSP + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact Hm8. }
    pose proof (shadow_of_al (CSP - 16384) (2048 - k) Hm0 ltac:(lia) ltac:(lia)) as E1.
    replace (CSP - 16384 + 8 * (2048 - k)) with (CSP - 8 * k) in E1 by lia.
    intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin.
    rewrite (nshz_al (CSP - 8 * k) k Hmk ltac:(lia) ltac:(lia)), Z2Nat.id in Hin by lia.
    rewrite E1 in Hin.
    pose proof (no_shadow_inS (CSP - 16384) 16384 (CSP - 16384) 16384 y Am_C Am_C ltac:(lia)) as K.
    pose proof (nshz_al (CSP - 16384) 2048 Hm0 ltac:(lia) ltac:(lia)) as E3. replace (8 * 2048) with 16384 in E3 by lia.
    rewrite E3 in K. change (Z.of_nat (Z.to_nat 2048)) with 2048 in K. lia.
  Qed.
End Stk.
End FXG.
