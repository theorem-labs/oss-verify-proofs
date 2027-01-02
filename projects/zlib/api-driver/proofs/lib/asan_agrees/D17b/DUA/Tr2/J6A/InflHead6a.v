(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflHead6a.v (md5                                 ): LN. paths to the top level, AddrA values by name; no input pad (the driver's ia_shz_rngs holds the input as (I0, NI), so the padded range's helper is dropped) *)
(* inflate() on ASan, G0 (g-residue,           ): from the dispatch head to the next arm. An arm whose run breaks back
   to the head (+0x46c) with LMEMA, LXA, LFIXA and the locals in registers ends at the new mode's arm with ENTRYA
   (ia_head_entry): InflDisp6a.ia_disp, then LMEMA across the frame-504 store (InflMem6a.lmemA_agree). Also
   ia_rd_tmp: a store to one of the frame's temporaries (0, 8, 16, 240, 504 .. 528) misses every range LMEMA reads. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Head.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** a store into one of the frame's temporaries misses every range LMEMA reads, and the callees' stack's shadow *)
  (* zlib 1.4 (                 ): the 1.4 temporaries are 0, 112 (COPY's spill of left), 488 / 504 (the dispatch's
     two shifts) and 512 / 520 *)
  Lemma ia_rd_tmp : forall o, 0 <= o ->
    (o + 8 <= 8 \/ (112 <= o /\ o + 8 <= 120) \/ (488 <= o /\ o + 8 <= 496) \/ (504 <= o /\ o + 8 <= 528)) ->
    (forall a n, ia_rd v a n -> disj_franges [(FA + o, 8)] a n)
    /\ disj_franges [(FA + o, 8)] (shadow_of (CSP - IA_CSTK)) (Z.of_nat (nshz (CSP - IA_CSTK) IA_CSTK)).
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

  (* zlib 1.4 (                 ): the dispatch stores two temporaries (504, then 488); ia_rd_tmp for both at once *)
  Lemma ia_rd_tmp2 : forall o1 o2, 0 <= o1 -> 0 <= o2 ->
    (o1 + 8 <= 8 \/ (112 <= o1 /\ o1 + 8 <= 120) \/ (488 <= o1 /\ o1 + 8 <= 496) \/ (504 <= o1 /\ o1 + 8 <= 528)) ->
    (o2 + 8 <= 8 \/ (112 <= o2 /\ o2 + 8 <= 120) \/ (488 <= o2 /\ o2 + 8 <= 496) \/ (504 <= o2 /\ o2 + 8 <= 528)) ->
    (forall a n, ia_rd v a n -> disj_franges [(FA + o1, 8); (FA + o2, 8)] a n)
    /\ disj_franges [(FA + o1, 8); (FA + o2, 8)] (shadow_of (CSP - IA_CSTK)) (Z.of_nat (nshz (CSP - IA_CSTK) IA_CSTK)).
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

  (** from the head with the walk state's memory and registers to the new mode's arm, with ENTRYA *)
  Lemma ia_head_entry : forall (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    IAFP v RNG -> LMEMA v w M -> LXA v w -> LFIXA v R ->
    getr R 27 = zw (ir_have (w_r w)) -> getr R 20 = zw (ir_hold (w_r w)) -> getr R 19 = zw (ir_bits (w_r w)) ->
    getr R 29 = zw (ir_left (w_r w)) ->
    HEAD <= is_mode (w_s w) <= MEM -> 0 <= ir_put (w_r w) <= NO -> 0 <= ir_next (w_r w) <= NI ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom)
                    (mkst R' (zw (pca_arm (is_mode (w_s w)))) M' s6a_rom)
      /\ ENTRYA v w R' M' /\ MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w)) M M'.
  Proof using C.
    intros RNG w R M FP HM HX HF H24 H26 H19 H30 Hmd Hput Hnx.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Csh.
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cm.
    cbn [iset_head is_mode] in Cm.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    assert (C464 : cell s6a_segs M (FA + 440) 8 (- HEAD)) by (apply (Fsl 440 (-16180)); unfold ia_fslots; cbn [In]; tauto).
    assert (Rf : rng RNG FA 512).
    { apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]. }
    assert (Rs : rng RNG S 7176) by (apply (fa_obj _ _ FP); cbn; tauto).
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    destruct (ia_disp RNG (is_mode (w_s w)) R M FA S (I0 + ir_next (w_r w)) ltac:(unfold ia_tmode; lia) (la_rod _ _ _ HM)
                F9 F7 F22 F31 F28 ltac:(lia) Fa2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Csh Cm C464
                (la_nextc _ _ _ HM) ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia)
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs Rsh (fa_img _ _ FP))
      as (R' & MS & R'21 & R'27 & R'1 & FR).
    (* zlib 1.4: the dispatch stores frame 504 and then frame 488 *)
    set (M1 := wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3))).
    set (M' := wbytes M1 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))).
    destruct (ia_rd_tmp2 504 488 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DJ & DJs).
    assert (HA : agree_out [(FA + 504, 8); (FA + 488, 8)] M M').
    { unfold M', M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
        intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia.
      - intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M', M1; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (HM' : LMEMA v w M').
    { apply (lmemA_agree v w M M' [(FA + 504, 8); (FA + 488, 8)] C HM HA HG); [| exact DJ | | exact Hput].
      - unfold M', M1. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
        + apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
          intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply (la_map_f _ _ _ HM). lia.
        + intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply wbytes_grows. apply (la_map_f _ _ _ HM). lia.
      - exact (stk_shz0_agree s6a_segs _ M M' CSP IA_CSTK HA DJs Stk). }
    exists R', M'. split; [exact MS|].
    split.
    - split; [exact HM'|]. split; [exact HX|].
      split.
      + split.
        * unfold LFIXA. rewrite !FR by reflexivity. exact HF.
        * split; [|split; [exact R'27 | exact R'1]].
          unfold LVARSA. cbv zeta. split; [exact R'21|].
          rewrite !FR by reflexivity. split; [exact H24|]. split; [exact H26|]. split; [exact H19 | exact H30].
      + split.
        * unfold M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; lia.
        * unfold M', M1. rewrite Z.shiftr_div_pow2 by lia.
          apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - split; [lia|]. split; [exact HG|].
      intros x X1 _ _ _ _ _ _ _. unfold M', M1.
      rewrite wbytes_inside; [| lia | rewrite length_Z_to_le_bytes; lia |].
      + rewrite wbytes_inside; [reflexivity | lia | rewrite length_Z_to_le_bytes; lia |].
        rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.
  Lemma ia_head_entryN : forall (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    IAFP v RNG -> LMEMA v w M -> LXA v w -> LFIXA v R ->
    getr R 27 = zw (ir_have (w_r w)) -> getr R 20 = zw (ir_hold (w_r w)) -> getr R 19 = zw (ir_bits (w_r w)) ->
    getr R 29 = zw (ir_left (w_r w)) ->
    HEAD <= is_mode (w_s w) <= MEM -> 0 <= ir_put (w_r w) <= NO -> 0 <= ir_next (w_r w) <= NI ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom)
                    (mkst R' (zw (pca_arm (is_mode (w_s w)))) M' s6a_rom)
      /\ ENTRYA v w R' M' /\ MFRAMEAN v (ir_put (w_r w)) (ir_put (w_r w)) M M'.
  Proof using C.
    intros RNG w R M FP HM HX HF H24 H26 H19 H30 Hmd Hput Hnx.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Csh.
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cm.
    cbn [iset_head is_mode] in Cm.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    assert (C464 : cell s6a_segs M (FA + 440) 8 (- HEAD)) by (apply (Fsl 440 (-16180)); unfold ia_fslots; cbn [In]; tauto).
    assert (Rf : rng RNG FA 512).
    { apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]. }
    assert (Rs : rng RNG S 7176) by (apply (fa_obj _ _ FP); cbn; tauto).
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    destruct (ia_disp RNG (is_mode (w_s w)) R M FA S (I0 + ir_next (w_r w)) ltac:(unfold ia_tmode; lia) (la_rod _ _ _ HM)
                F9 F7 F22 F31 F28 ltac:(lia) Fa2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Csh Cm C464
                (la_nextc _ _ _ HM) ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia)
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs Rsh (fa_img _ _ FP))
      as (R' & MS & R'21 & R'27 & R'1 & FR).
    (* zlib 1.4: the dispatch stores frame 504 and then frame 488 *)
    set (M1 := wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3))).
    set (M' := wbytes M1 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))).
    destruct (ia_rd_tmp2 504 488 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DJ & DJs).
    assert (HA : agree_out [(FA + 504, 8); (FA + 488, 8)] M M').
    { unfold M', M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
        intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia.
      - intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M', M1; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (HM' : LMEMA v w M').
    { apply (lmemA_agree v w M M' [(FA + 504, 8); (FA + 488, 8)] C HM HA HG); [| exact DJ | | exact Hput].
      - unfold M', M1. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
        + apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
          intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply (la_map_f _ _ _ HM). lia.
        + intros x Hx. rewrite length_Z_to_le_bytes in Hx. apply wbytes_grows. apply (la_map_f _ _ _ HM). lia.
      - exact (stk_shz0_agree s6a_segs _ M M' CSP IA_CSTK HA DJs Stk). }
    exists R', M'. split; [exact MS|].
    split.
    - split; [exact HM'|]. split; [exact HX|].
      split.
      + split.
        * unfold LFIXA. rewrite !FR by reflexivity. exact HF.
        * split; [|split; [exact R'27 | exact R'1]].
          unfold LVARSA. cbv zeta. split; [exact R'21|].
          rewrite !FR by reflexivity. split; [exact H24|]. split; [exact H26|]. split; [exact H19 | exact H30].
      + split.
        * unfold M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; lia.
        * unfold M', M1. rewrite Z.shiftr_div_pow2 by lia.
          apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - split; [lia|]. split; [exact HG|].
      intros x X1 _ _ _ _ _ _. unfold M', M1.
      rewrite wbytes_inside; [| lia | rewrite length_Z_to_le_bytes; lia |].
      + rewrite wbytes_inside; [reflexivity | lia | rewrite length_Z_to_le_bytes; lia |].
        rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.
End Head.
End FXG.
