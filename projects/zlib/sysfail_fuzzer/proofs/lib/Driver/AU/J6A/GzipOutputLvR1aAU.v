(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLenF4aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputFrameFootprintAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section LvR1.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

   
  Definition cTA (c : icall) (r : iregs) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))))
                    (wrap64 (ic_total_out c + (ir_out r - ir_left r))).
  Lemma cTA_fields : forall c r,
    ic_next_in (cTA c r) = ic_next_in c /\ ic_avail_in (cTA c r) = ic_avail_in c
    /\ ic_next_out (cTA c r) = ic_next_out c /\ ic_avail_out (cTA c r) = ic_avail_out c
    /\ ic_input (cTA c r) = ic_input c /\ ic_outbuf (cTA c r) = ic_outbuf c /\ ic_adler (cTA c r) = ic_adler c
    /\ ic_msg (cTA c r) = ic_msg c /\ ic_data_type (cTA c r) = ic_data_type c
    /\ ic_total_in (cTA c r) = wrap64 (ic_total_in c + wrap32 (NI - 4 - ir_have r))
    /\ ic_total_out (cTA c r) = wrap64 (ic_total_out c + (ir_out r - ir_left r)).
  Proof using. intros c r. destruct c. repeat split; reflexivity. Qed.

   
  Lemma ia_rd_z_Z : ictxA v -> forall a n, ia_rd_z v a n -> disj_franges [(ZP, 112)] a n.
  Proof using.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_z in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS ZP 112 P len x Am_Z (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

   
  Lemma lmemA_zw : forall (w : iw) (c' : icall) (M M' : word -> option byte),
    ictxA v -> LMEMA v w M -> (forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> M' x = M x) ->
    (forall x : word, M x <> None -> M' x <> None) -> 0 <= ir_put (w_r w) <= NO ->
    ic_input c' = ic_input (w_c w) -> ic_outbuf c' = ic_outbuf (w_c w) -> izsA v M' c' ->
    LMEMA v (wset_c w c') M'.
  Proof using.
    intros w c' M M' C HM HO HG Hput Ei Eo Hzs.
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_am v C) as (Am_C & _ & _ & Am_Z & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    assert (HA : agree_out [(ZP, 112)] M M').
    { intros x Hx. apply HO. intros Hin. apply Hx. cbn [in_franges]. lia. }
    apply (lmemA_zagree v w c' M M' _ C HM HA HG); [| exact (ia_rd_z_Z C) | | exact Hput | exact Ei | exact Eo | exact Hzs].
    - apply (mem_inv_agree _ M M' HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_Z _ _ _ HM). lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

   
  

  Lemma lv_T1A : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (rt : Z) (R : bvmap 5 word)
                        (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rt)) M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LREGA_leave v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) R ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next r <= NI -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold r < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits r < 64 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_in c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_out c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_total s < 2 ^ 64 ->
    exists R2 M2,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv1a.lv1_A) M2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) r) (cTA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rt)) M2
      

      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R2 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 16) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R2 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R2 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R2 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 28)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 15; 20]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R2 q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(ZP, 112); (S, 7176)] M M2 /\ (forall x, M x <> None -> M2 x <> None).
  Proof using.
    intros RNG s c r rt R M C FP HM HR Hput Hnx Hhv Hlf Hout Hhd Hbt Htin Htout Htot.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    

    destruct HR as (LF & LV & H26).
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G27 & G24 & G3 & G4 & G1).
    destruct LV as (G17 & G23 & G5). cbn [w_r] in G17, G23, G5.
    pose proof (la_fr _ _ _ HM) as (Fsv & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    

    unshelve epose proof (ia_lv1r M R FA ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r)
                (NI - 4) RNG
                G9 G18 G21 G17 G23 G5 _ _ _ _ _ _
                _ Hhd Hbt _ _ _ DZS AmF Am_Z Am_S ZZ ZS
                _ C464 _ _ _ _ C496 _ C536
                _ _ _ _ _ _ _
                (la_map_Z _ _ _ HM) (la_map_S _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as K_r1.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    1: lazymatch goal with |- cell _ _ _ _ _ => fs Fsl | |- _ => first [ (clear DZF DSF DNF DNZ DNS; lia) | lia ] end.
    destruct K_r1 as (R1 & MS1 & B12 & B14r & B15 & B13 & Fr1).
     
    pose proof (lmemA_restore v s c (irset_ret r rt) M C HM Hput Hnx ltac:(cbn [ir_have irset_ret]; lia)
                  ltac:(cbn [ir_left irset_ret]; lia)) as HM1.
    change (LMEMA v (mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) (irset_ret r rt))
                  (lv_memR M ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r)))
      in HM1.
    set (M1 := lv_memR M ZP S (P0 + ir_put r) (ir_left r) (I0 + ir_next r) (ir_have r) (ir_hold r) (ir_bits r))
      in *.
     
    pose proof (la_fr _ _ _ HM1) as (_ & Fsl1).
    pose proof (la_outc _ _ _ HM1) as C424. cbn [w_r] in C424.
    pose proof (la_leftc _ _ _ HM1) as C496t. cbn [w_r] in C496t.
    pose proof (la_zs _ _ _ HM1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    pose proof (isl_total _ _ _ _ _ _ _ (la_sc _ _ _ HM1)) as CT40.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR_fields c r) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
    destruct (ia_lv1t M1 R1 FA ZP S (ir_left r) (ir_have r) (ir_out r) (NI - 4) (ic_total_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r))
                (ic_total_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r)) (is_total s) RNG
                ltac:(rewrite (Fr1 9%bv eq_refl); exact G9) ltac:(rewrite (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr1 21%bv eq_refl); exact G21) ltac:(rewrite (Fr1 17%bv eq_refl); exact G17)
                B12 B15 B14r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(rewrite X7; lia) ltac:(rewrite X8; lia) Htot
                ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S
                (proj1 (proj2 (la_sh _ _ _ HM1))) (proj1 (la_sh _ _ _ HM1))
                C496t C424 ltac:(fs Fsl1) Y16 Y40 CT40
                (la_map_Z _ _ _ HM1) (la_map_S _ _ _ HM1) Rf Rz Rs Rzsh Rsh)
      as (R2 & MS2 & B14 & B20 & B11 & Fr2).
     
    set (T1 := ic_total_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) + (NI - 4 - ir_have r) mod 2 ^ 32) in *.
    set (T2 := ic_total_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) + (ir_out r - ir_left r)) in *.
    set (M1z := wbytes (wbytes M1 (zw (ZP + 16)) (Z_to_le_bytes 8 T1)) (zw (ZP + 40)) (Z_to_le_bytes 8 T2)).
    pose proof (cTA_fields (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    assert (HZ : izsA v M1z (cTA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r)).
    { unfold izsA. rewrite E1, E2, E3, E4, E7, E9, E10, E11. subst M1z.
      change (8 * Z.of_nat 8) with 64.
      split; [cwo; cwo; exact Y0|]. split; [cwo; cwo; exact Y8|].
      split; [cwo; apply cell_write_same_eqA; [lia | change (8 * Z.of_nat 8) with 64; subst T1;
                rewrite wrap64_mod, wrap32_mod, Z.mod_mod by lia; reflexivity | lia | cbn; lia]|].
      split; [cwo; cwo; exact Y24|]. split; [cwo; cwo; exact Y32|].
      split; [apply cell_write_same_eqA; [lia | change (8 * Z.of_nat 8) with 64; subst T2;
                rewrite wrap64_mod, Z.mod_mod by lia; reflexivity | lia | cbn; lia]|].
      split; [exists ma; split; [cwo; cwo; exact Ym | exact Yok]|]. split; [cwo; cwo; exact Y56|]. split; [cwo; cwo; exact Y64|].
      split; [cwo; cwo; exact Y72|]. split; [cwo; cwo; exact Y80|]. split; [cwo; cwo; exact Y96 | cwo; cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> M1z x = M1 x).
    { intros x Hx. subst M1z.
      rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia).
      rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
    pose proof (lmemA_zw (mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) (irset_ret r rt)) (cTA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r) M1 M1z C HM1 HO
                  ltac:(intros x Hx; subst M1z; apply wbytes_grows; apply wbytes_grows; exact Hx) ltac:(cbn [w_r irset_ret ir_put]; lia)
                  ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K1.
    cbn [wset_c w_s w_r] in K1.
    pose proof (lmemA_upd_total v (mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) (cTA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r) (irset_ret r rt)) M1z
                  (wrap64 (is_total s + (ir_out r - ir_left r))) C K1 ltac:(cbn [w_r irset_ret ir_put]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    replace (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r))))
      with (Z_to_le_bytes 8 (is_total s + (ir_out r - ir_left r))) in K2
      by (rewrite wrap64_mod; symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.Z_to_le_bytes_mod; lia).
    exists R2, (lv_memT M1 ZP S T1 T2 (is_total s + (ir_out r - ir_left r))).
    split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [unfold lv_memT; exact K2|].
    split; [exact B14|]. split; [exact B20|]. split; [exact B11|].
    split; [rewrite (Fr2 13%bv eq_refl); exact B13|].
    split; [intros q Hq; rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)); apply Fr1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
    split.
    { subst M1. unfold lv_memT, lv_memR.
      repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                       | rewrite length_Z_to_le_bytes'; intros y Hy; cbn [in_franges]; cbn in Hy; lia]).
      apply agree_out_refl. }
    intros x Hx. subst M1. unfold lv_memT, lv_memR. repeat apply wbytes_grows. exact Hx.
  Qed.
End LvR1.
End FXG.
