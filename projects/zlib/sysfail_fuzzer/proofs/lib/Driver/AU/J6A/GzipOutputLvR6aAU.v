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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv4a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputFrameFootprintAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR1aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR3aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR5aAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
#[local] Transparent UPDATE_CHECK_bytes.

 
Lemma sh_img_below : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAUS.img_hi ->
  shadow_of P + Z.of_nat (nshz P len) <= HIGHMEM_LO /\ shadow_of P + Z.of_nat (nshz P len) <= shadow_of HIGHMEM_LO.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB, HIGHMEM_LO.
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma ck_tabs_agree : forall (M M' : word -> option byte) (F : franges) (ZP S CSP : Z),
  amem_rng ZP 112 -> amem_rng S 7176 -> HIGHMEM_LO <= CSP - IA_CSTK ->
  (forall x, in_franges F x -> in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x) ->
  agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
Proof using.
  intros M M' F ZP S CSP AmZ AmS CHi HF HA (T1 & T2 & T3).
  assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAUS.img_hi ->
              disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
  { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
    pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
    assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
    assert (Mono : shadow_of HIGHMEM_LO <= shadow_of (CSP - IA_CSTK)).
    { unfold shadow_of, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. apply Z.add_le_mono_r.
      apply Z.div_le_mono; lia. }
    unfold stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - lia.
    - lia.
    - exact (no_shadow_inS ZP 112 P len y AmZ AmP H1 Hin Hy).
    - exact (no_shadow_inS S 7176 P len y AmS AmP H1 Hin Hy). }
  split; [|split].
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAUS.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAUS.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAUS.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
Qed.

Section LvR6.
  Variable v : icvA.
  Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)). Local Abbreviation flush := (ca_flush v).
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.

   
  Definition cLA (s : inflate_state) (c : icall) (r : iregs) : icall :=
    icset_data_type (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s r then cTA v c r else icset_adler (cTA v c r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA s c r))
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s c r)).

  

  Definition lv_pre_frame : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 28; 29; 30; 31]%bv.

  Local Ltac frw Fr := first [exact Fr | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].

  

  Lemma lv_preA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (rt : Z) (R : bvmap 5 word)
                         (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rt)) M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LREGA_leave v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 M ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next r <= NI -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold r < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits r < 64 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_in c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_out c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_total s < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s < 8 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_flags s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_last s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s < 2 ^ 31 ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c) i < 256) ->
    exists R4 M4,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv4a.lv4_D) M4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r) (cLA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) r)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rt)) M4
      

      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 72) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q lv_pre_frame = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R4 q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M4 /\ (forall x, M x <> None -> M4 x <> None).
  Proof using ADLER CRC.
    intros RNG s c r rt R M C FP HM HR TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout Htot Hw Hfl Hck Hla Hmd Hob.
    

    pose proof HR as (LF & LV & H26).
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G27 & G24 & G3 & G4 & G1).
    destruct LV as (G17 & G23 & G5). cbn [w_r] in G17, G23, G5.
    destruct (lv_T1A v RNG s c r rt R M C FP HM HR Hput Hnx Hhv Hlo Hout Hhd Hbt Htin Htout Htot)
      as (R1 & M1 & MS1 & HM1 & B14 & B20 & B11 & B13 & Fr1 & AG1 & GR1).
    set (s1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s r) in *. set (c1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c r) in *.
    set (s2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sT s1 r) in *. set (c2 := cTA v c1 r) in *.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CShi v C) as CHi.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    assert (Sub : forall x, in_franges [(ZP, 112); (S, 7176)] x ->
                            in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x).
    { intros x Hx. unfold stk_out. cbn [app in_franges] in Hx |- *. right; right; exact Hx. }
    assert (TABS1 : ck_tabs_shz0 M1) by exact (ck_tabs_agree M M1 _ ZP S CSP Am_Z Am_S CHi Sub AG1 TABS).
     
    assert (H2 : exists R2 M2,
        mstepsF s6a_segs RNG (mkst R1 (zw lv1_A) M1 s6a_rom) (mkst R2 (zw lv2_K) M2 s6a_rom)
        /\ LMEMA v (mkW (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r then s2 else iset_check s2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA s2 c2 r))
                         (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r then c2 else icset_adler c2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA s2 c2 r)) (irset_ret r rt)) M2
        /\ getr R2 1 = zw FK /\ getr R2 17 = zw (ir_have r)
        /\ (forall q, reg_in q lv2_frameA = false -> getr R2 q = getr R1 q)
        /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M1 M2 /\ (forall x, M1 x <> None -> M2 x <> None)).
    {  
      assert (Hob2 : forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c2) i < 256) by exact Hob.
       
      assert (G1' : getr R1 1 = zw FK) by (rewrite (Fr1 1%bv eq_refl); exact G1).
      assert (G9' : getr R1 9 = zw FA) by (rewrite (Fr1 9%bv eq_refl); exact G9).
      assert (G21' : getr R1 21 = zw SHB) by (rewrite (Fr1 21%bv eq_refl); exact G21).
      assert (G17' : getr R1 17 = zw (ir_have r)) by (rewrite (Fr1 17%bv eq_refl); exact G17).
      assert (G2' : getr R1 2 = zw CSP) by (rewrite (Fr1 2%bv eq_refl); exact G2).
       
      assert (NUc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r = true \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r = false)
        by (destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r); [left | right]; reflexivity).
      destruct NUc as [NU2|NU2].
      - exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw
                 ltac:(intros E; change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r = false) in E; rewrite NU2 in E; discriminate E)
                 Hck Hob2 Hhv G9' G21' B14 B13 G17' B20 B11 G2' G1').
      - destruct (Z.eq_dec (is_flags s) 0) as [F0|Fn].
        + exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw (fun _ => F0) Hck Hob2
                   Hhv G9' G21' B14 B13 G17' B20 B11 G2' G1').
        + assert (W4 : Z.land (is_wrap s2) 4 <> 0 /\ ir_out r <> ir_left r).
          { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd in NU2. apply orb_false_iff in NU2. destruct NU2 as (N1 & N2).
            apply Z.eqb_neq in N1. apply Z.eqb_neq in N2. split; [exact N2 | lia]. }
          rewrite NU2.
          exact (lv_T2A_crc v CRC RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 TABS1 Hput Hlo Hn Hout Hw Fn Hfl Hck
                   (proj1 W4) (proj2 W4) Hob2 Hhv G9' G21' B14 B13 G17' B20 B11 G2'). }
    destruct H2 as (R2 & M2 & MS2 & HM2 & D1 & D17 & Fr2 & AG2 & GR2).
     
    assert (Es : (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r then s2 else iset_check s2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA s2 c2 r)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL; reflexivity).
    assert (Ec : icset_data_type (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s2 r then c2 else icset_adler c2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA s2 c2 r))
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r)) = cLA s1 c1 r)
      by (unfold cLA; reflexivity).
    rewrite Es in HM2.
    assert (Ebm : is_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r) = ir_bits r /\ is_last (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r) = is_last s
                  /\ is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r) = is_mode s).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd s1 r); (split; [|split]); reflexivity. }
    destruct Ebm as (Eb & El & Em).
     
    destruct (lv_T4A v RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL s1 c1 r) _ (irset_ret r rt) R2 M2 C FP HM2 Hput ltac:(rewrite Eb; lia)
                ltac:(rewrite El; lia) ltac:(rewrite Em; lia)
                ltac:(rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9)
                ltac:(rewrite (Fr2 18%bv eq_refl), (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G21))
      as (R4 & bs & MS4 & Ebs & HM4 & B10 & B12 & B19 & Fr4).
    rewrite Ec in HM4.
    exists R4, (wbytes M2 (zw (ZP + 88)) bs).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS4]|].
    split; [exact HM4|].
    split; [exact B10|]. split; [rewrite B12, Em; reflexivity|].
    split; [rewrite (Fr4 20%bv eq_refl), (Fr2 20%bv eq_refl); exact B20|].
    split; [exact B19|].
    split; [rewrite (Fr4 17%bv eq_refl); exact D17|].
    split; [rewrite (Fr4 1%bv eq_refl); exact D1|].
    split.
    { intros q Hq. rewrite (Fr4 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split.
    { apply (agree_out_trans _ M M2).
      - apply (agree_out_trans _ M M1); [| exact AG2].
        exact (agree_out_weaken _ _ _ _ AG1 Sub).
      - subst bs.
        apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
        rewrite length_Z_to_le_bytes'. intros y Hy. unfold stk_out. cbn [app in_franges].
        right; right; left. lia. }
    intros x Hx. apply wbytes_grows, GR2, GR1, Hx.
  Qed.
End LvR6.
End FXG.
