                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                 
                                                                                                                      
                                                                                                                 
                                                                                                           
                                                                                                                      
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Head.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                                    
                                                                                                                   
                                 
                                                                                                                
                                                                                                                 
                                                                                        
  Lemma ia_rd_tmp : forall o, 0 <= o ->
    (o + 8 <= 24 \/ (232 <= o /\ o + 8 <= 240) \/ (320 <= o /\ o + 8 <= 328) \/ (512 <= o /\ o + 8 <= 520)
     \/ (544 <= o /\ o + 8 <= 560)) ->
    (forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(FA + o, 8)] a n)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(FA + o, 8)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)).
  Proof using C.
    intros o Ho0 Ho.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & _).
    assert (Hin_f : forall x, FA + o <= x < FA + o + 8 -> FA <= x < FA + (sp - FA)) by (intros x Hx; lia).
    split.
    - intros a n Hr x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct Hr as [Hr|[Hr|[Hr|[Hr|[Hr|[Hr|[Hr|[Hr|Hr]]]]]]]].
      + lia.
      + unfold ia_frd in Hr. lia.
      + pose proof (ia_d_sZ v C x ltac:(lia)) as (_ & N & _). lia.
      + pose proof (ia_d_sS v C x ltac:(lia)) as (_ & N & _). lia.
      + pose proof (ia_d_sI v C x ltac:(lia)) as (_ & N & _). lia.
      + pose proof (ia_d_sP v C x ltac:(lia)) as (_ & N & _). lia.
      + pose proof (ia_d_sW v C x ltac:(lia)) as (_ & N & _). lia.
      + destruct Hr as (P & len & HP & Hl & -> & ->).
        assert (AmP : amem_rng P len).
        { unfold ia_shz_rngs in HP. cbn [In] in HP.
          repeat (destruct HP as [HP|HP]; [injection HP as <- <-; first [assumption | apply Am_P; exact Hl | apply Am_W; exact Hl]|]).          contradiction. }
        exact (no_shadow_in FA (sp - FA) P len x Am_F AmP Hl (Hin_f x ltac:(lia)) Hx).
      + destruct Hr as (-> & ->).
        assert (E : Z.of_nat (nshz NF IA_NFR) = 8).
        { unfold nshz, IA_NFR. rewrite !Z.shiftr_div_pow2 by lia.
          replace (NF + 64 - 1) with (NF + 63) by lia.
          assert (E1 : (NF + 63) / 2 ^ 3 = NF / 2 ^ 3 + 7) by (change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          rewrite E1. replace (NF / 2 ^ 3 + 7 - NF / 2 ^ 3 + 1) with 8 by lia. reflexivity. }
        exact (no_shadow_in FA (sp - FA) NF IA_NFR x Am_F Am_N ltac:(unfold IA_NFR; lia) (Hin_f x ltac:(lia))
                 ltac:(rewrite E; exact Hx)).
    - intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_in FA (sp - FA) (CSP - IA_CSTK) IA_CSTK x Am_F Am_C ltac:(unfold IA_CSTK; lia)
               (Hin_f x ltac:(lia)) Hx).
  Qed.

                                                                                                                     
  Lemma ia_rd_tmp2 : forall o1 o2, 0 <= o1 -> 0 <= o2 ->
    (o1 + 8 <= 24 \/ (232 <= o1 /\ o1 + 8 <= 240) \/ (320 <= o1 /\ o1 + 8 <= 328) \/ (512 <= o1 /\ o1 + 8 <= 520)
     \/ (544 <= o1 /\ o1 + 8 <= 560)) ->
    (o2 + 8 <= 24 \/ (232 <= o2 /\ o2 + 8 <= 240) \/ (320 <= o2 /\ o2 + 8 <= 328) \/ (512 <= o2 /\ o2 + 8 <= 520)
     \/ (544 <= o2 /\ o2 + 8 <= 560)) ->
    (forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(FA + o1, 8); (FA + o2, 8)] a n)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(FA + o1, 8); (FA + o2, 8)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)).
  Proof using C.
    intros o1 o2 P1 P2 T1 T2.
    destruct (ia_rd_tmp o1 P1 T1) as (D1 & S1). destruct (ia_rd_tmp o2 P2 T2) as (D2 & S2).
    split.
    - intros a n Hr x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (D1 a n Hr x Hx). cbn [in_franges]. left; exact Hin.
      + apply (D2 a n Hr x Hx). cbn [in_franges]. left; exact Hin.
    - intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (S1 x Hx). cbn [in_franges]. left; exact Hin.
      + apply (S2 x Hx). cbn [in_franges]. left; exact Hin.
  Qed.

                                                                                                    
  Lemma ia_head_entry : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NI ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)))) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v w R' M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) M M'.
  Proof using C.
    intros RNG w R M FP HM HX HF H17 H23 H5 Hmd Hput Hnx.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cm.
    cbn [iset_head is_mode] in Cm.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
                                                                                                                 
                                                              
    assert (C464 : cell s6a_segs M (FA + 440) 8 (- HEAD))
      by (apply (Fsl 440 (-16180)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C504 : cell s6a_segs M (FA + 504) 8 (shadow_of (S + 8)))
      by (apply (Fsl 504 (shadow_of (S + 8))); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C528 : cell s6a_segs M (FA + 528) 8 (S + 56))
      by (apply (Fsl 528 (S + 56)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C520 : cell s6a_segs M (FA + 520) 8 (S + 108))
      by (apply (Fsl 520 (S + 108)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (Rf : rng RNG FA 544).
    { apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]. }
    assert (Rs : rng RNG S 7176) by (apply (fa_obj _ _ FP); cbn; tauto).
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    destruct (ia_disp RNG (is_mode (w_s w)) R M FA S ltac:(unfold ia_tmode; lia) (la_rod _ _ _ HM)
                F9 F15 ltac:(lia) Fa2 ltac:(lia) ltac:(lia) ltac:(lia) C504 ZS Cm C464 C528 C520
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs Rsh (fa_img _ _ FP))
      as (R' & MS & R'26 & R'10 & R'29 & FR).
                                                            
    set (M' := wbytes M (zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))).
    destruct (ia_rd_tmp 512 ltac:(lia) ltac:(lia)) as (DJ & DJs).
    assert (HA : agree_out [(FA + 512, 8)] M M').
    { unfold M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M'; apply wbytes_grows; exact Hx).
    assert (HM' : LMEMA v w M').
    { apply (lmemA_agree v w M M' [(FA + 512, 8)] C HM HA HG); [| exact DJ | | exact Hput].
      - unfold M'. apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
        intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply (la_map_f _ _ _ HM). lia.
      - exact (stk_shz0_agree s6a_segs _ M M' CSP IA_CSTK HA DJs Stk). }
    exists R', M'. split; [exact MS|].
    split.
    - split; [exact HM'|]. split; [exact HX|].
      split.
      + split.
        * unfold LFIXA. rewrite !FR by reflexivity. exact HF.
        * split; [|split; [exact R'26 | exact R'10]].
          unfold LVARSA. cbv zeta.
          rewrite !FR by reflexivity. split; [exact H17|]. split; [exact H23 | exact H5].
      + split.
        * unfold M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; lia.
        * exact R'29.
    - split; [lia|]. split; [exact HG|].
      intros x X1 _ _ _ _ _ _ _. unfold M'.
      rewrite wbytes_inside; [reflexivity | lia | rewrite length_Z_to_le_bytes; lia |].
      rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.
  Lemma ia_head_entryN : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NI ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)))) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v w R' M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) M M'.
  Proof using C.
    intros RNG w R M FP HM HX HF H17 H23 H5 Hmd Hput Hnx.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cm.
    cbn [iset_head is_mode] in Cm.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
                                                                                                                 
                                                              
    assert (C464 : cell s6a_segs M (FA + 440) 8 (- HEAD))
      by (apply (Fsl 440 (-16180)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C504 : cell s6a_segs M (FA + 504) 8 (shadow_of (S + 8)))
      by (apply (Fsl 504 (shadow_of (S + 8))); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C528 : cell s6a_segs M (FA + 528) 8 (S + 56))
      by (apply (Fsl 528 (S + 56)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C520 : cell s6a_segs M (FA + 520) 8 (S + 108))
      by (apply (Fsl 520 (S + 108)); unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (Rf : rng RNG FA 544).
    { apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]. }
    assert (Rs : rng RNG S 7176) by (apply (fa_obj _ _ FP); cbn; tauto).
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    destruct (ia_disp RNG (is_mode (w_s w)) R M FA S ltac:(unfold ia_tmode; lia) (la_rod _ _ _ HM)
                F9 F15 ltac:(lia) Fa2 ltac:(lia) ltac:(lia) ltac:(lia) C504 ZS Cm C464 C528 C520
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs Rsh (fa_img _ _ FP))
      as (R' & MS & R'26 & R'10 & R'29 & FR).
                                                            
    set (M' := wbytes M (zw (FA + 512)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))).
    destruct (ia_rd_tmp 512 ltac:(lia) ltac:(lia)) as (DJ & DJs).
    assert (HA : agree_out [(FA + 512, 8)] M M').
    { unfold M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M'; apply wbytes_grows; exact Hx).
    assert (HM' : LMEMA v w M').
    { apply (lmemA_agree v w M M' [(FA + 512, 8)] C HM HA HG); [| exact DJ | | exact Hput].
      - unfold M'. apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
        intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply (la_map_f _ _ _ HM). lia.
      - exact (stk_shz0_agree s6a_segs _ M M' CSP IA_CSTK HA DJs Stk). }
    exists R', M'. split; [exact MS|].
    split.
    - split; [exact HM'|]. split; [exact HX|].
      split.
      + split.
        * unfold LFIXA. rewrite !FR by reflexivity. exact HF.
        * split; [|split; [exact R'26 | exact R'10]].
          unfold LVARSA. cbv zeta.
          rewrite !FR by reflexivity. split; [exact H17|]. split; [exact H23 | exact H5].
      + split.
        * unfold M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; lia.
        * exact R'29.
    - split; [lia|]. split; [exact HG|].
      intros x X1 _ _ _ _ _ _. unfold M'.
      rewrite wbytes_inside; [reflexivity | lia | rewrite length_Z_to_le_bytes; lia |].
      rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.
End Head.
End FXG.
