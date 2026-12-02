(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputG1LibAA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflArmLib6 InflNeed6 InflA_Type2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputHeadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFrameFootprintA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTablesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputG1LibAA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflG1TdA7.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6A Require Import IvA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCursorA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma disp_TYPE : forall flush w, is_mode (w_s w) = TYPE -> dispatch ivar_16 flush w = arm_TYPE ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma disp_TYPEDO : forall flush w, is_mode (w_s w) = TYPEDO -> dispatch ivar_16 flush w = arm_TYPEDO ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ity_A_eq : pca_arm TYPE = ity_A. Proof. reflexivity. Qed.
Lemma itd_D_eq : pca_arm TYPEDO = itd_D. Proof. reflexivity. Qed.

 
Lemma t2_eq : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2 ^ 1) mod 2 ^ 2.
Proof.
  intros h Hh. rewrite <- !Z.land_ones by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
  rewrite Z.shiftr_land. reflexivity.
Qed.

Section P23.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation flush := (ca_flush v).

   
  Lemma disp_anyG : forall (pc0 : Z) (w0 w' : iw) (M0 : word -> option byte) R M R1 M1,
    mstepsF s6a_segs RNG (mkst R (zw pc0) M s6a_rom) (mkst R1 (zw pca_disp) M1 s6a_rom) ->
    LMEMA v w' M1 -> LXA v w' -> LFIXA v R1 ->
    getr R1 27 = zw (ir_have (w_r w')) -> getr R1 20 = zw (ir_hold (w_r w')) -> getr R1 19 = zw (ir_bits (w_r w')) ->
    getr R1 29 = zw (ir_left (w_r w')) ->
    HEAD <= is_mode (w_s w') <= MEM -> 0 <= ir_put (w_r w') <= NO -> 0 <= ir_next (w_r w') <= NI ->
    same_blocksA (w_s w0) (w_s w') -> ir_put (w_r w') = ir_put (w_r w0) ->
    MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 M1 ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw pc0) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt w') R' M' pc'.
  Proof using C FP.
    intros pc0 w0 w' M0 R M R1 M1 MS1 HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx SB Ep MF1.
    destruct (ia_head_entry v C RNG w' R1 M1 FP HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA]. split; [reflexivity|]. split; [exact HE2|]. split; [exact SB|].
    rewrite Ep. eapply MFRAMEA_trans; [exact MF1 | rewrite <- Ep; exact MF2].
  Qed.

   
  Lemma LXA_td : forall s c r s' r', LXA v (mkW s c r) -> (is_mode s = TYPE \/ is_mode s = TYPEDO) ->
    is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> is_havedict s' = is_havedict s ->
    live_modeA (is_mode s') -> bk_okA (is_mode s') (is_back s') -> is_mode s' <> FLAGS ->
    ir_in r' = ir_in r -> ir_ret r' = ir_ret r -> LXA v (mkW s' c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Hl Hb Nf Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r s' c r' HX); try assumption.
    - destruct Hm as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, HEAD; discriminate.
    - destruct Hm as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, BAD; discriminate.
    - rewrite Er. exact X6.
  Qed.

  Local Ltac sbt SB0 :=
    eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
    cbn [w_s iset_mode iset_last InflateArms.fixedtables iset_lencode iset_lenbits iset_distcode iset_distbits
         is_self_blk is_window_blk is_wbits];
    repeat split; reflexivity.
  Local Ltac mfw :=
    first [ apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
          | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
          | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].
   
  Local Ltac mfw_cs :=
    unfold IA_CSTK in *;
    apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; left; unfold IA_CSTK in *; lia].

  

  Lemma lmemA_csp8 : forall (w : iw) (M : word -> option byte) (x : Z),
    LMEMA v w M -> 0 <= ir_put (w_r w) <= NO -> LMEMA v w (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros w M x HM Hput.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & _).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    set (M' := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 x)).
    assert (HA8 : agree_out [(CSP - 8, 8)] M M').
    { subst M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hy. lia. }
    assert (HA : agree_out (StackA.stk_out CSP (8 * 1)) M M').
    { apply (agree_out_weaken _ _ _ _ HA8). intros y Hy. cbn [in_franges] in Hy.
      unfold StackA.stk_out. cbn [in_franges]. left. lia. }
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (StkT : StackA.stk_shz0 s6a_segs M' CSP IA_CSTK).
    { eapply stk_shz0_agree; [exact HA8 | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS (CSP - IA_CSTK) IA_CSTK (CSP - IA_CSTK) IA_CSTK y Am_C Am_C
               ltac:(unfold IA_CSTK; lia) ltac:(unfold IA_CSTK; lia) Hy). }
    apply (lmemA_stk v w M M' 1 C HM ltac:(lia) HA (fun y Hy => wbytes_grows _ _ _ y Hy)); [| | exact Hput].
    - subst M'. apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_cs _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. unfold IA_CSTK. lia.
    - exact (proj2 (stkk_split M' CSP 1 Hm8 H16 ltac:(lia) StkT)).
  Qed.

   
  Lemma itd_tail : forall (w0 : iw) (M0 : word -> option byte) s c r1 n0 R M,
    LMEMA v (mkW s c (irset_next r1 n0)) M -> LXA v (mkW s c r1) -> RGA v (mkW s c r1) ->
    (is_mode s = TYPE \/ is_mode s = TYPEDO) -> 3 <= ir_bits r1 ->
    LFIXA v R -> getr R 26 = zw (I0 + ir_next r1) -> getr R 27 = zw (ir_have r1) -> getr R 20 = zw (ir_hold r1) ->
    getr R 19 = zw (ir_bits r1) -> getr R 29 = zw (ir_left r1) ->
    getr R 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) -> getr R 14 = zw (S + 12) -> getr R 15 = zw S ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> ir_put r1 = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw itd_J) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (InflA_Type2.InflA_Type.typedo_B flush (mkW s c r1)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r1 n0 R M HM HX RG Hmd B3 HF G21 G24 G26 G19 G30 H11 H14 H15 SB0 MF0 Ep0.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_flush v C) as Cfl.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (la_map_Z _ _ _ HM) as MZm. unfold mapped in MZm.
    pose proof (la_map_f _ _ _ HM) as MFm. unfold mapped in MFm.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
    pose proof (ia_fs v _ _ 184 _ HM ltac:(unfold ia_fslots; ia_inl)) as C192.
    pose proof (ia_fs v _ _ 176 _ HM ltac:(unfold ia_fslots; ia_inl)) as C176.
    pose proof (ia_fs v _ _ 192 _ HM ltac:(unfold ia_fslots; ia_inl)) as C160.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 232 _ HM ltac:(unfold ia_fslots; ia_inl)) as C232.
    pose proof (la_retc _ _ _ HM) as C296r. cbn [w_r ir_ret irset_next] in C296r.
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r1 mod 2 ^ 64)).
    { eapply cell_mod; [exact C296r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof HX as (_ & _ & _ & _ & _ & Xret & _). cbn [w_r] in Xret.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    rewrite Ep0 in MF0.
    set (t := ir_hold r1 mod 2 ^ 3 / 2 ^ 1).
    assert (Ht : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = t) by (unfold t; symmetry; apply t2_eq; lia).
    assert (Tr : 0 <= t < 4).
    { rewrite <- Ht. pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 1) (2 ^ 2) ltac:(lia)). lia. }
    unfold InflA_Type2.InflA_Type.typedo_B. cbv zeta. cbn [w_s w_c w_r]. rewrite Ht.
    set (lv := ir_hold r1 mod 2 ^ 1).
    set (r2 := InflA_Type2.InflA_Type.r_drop3 r1).
    pose proof (lmemA_upd_last v (mkW s c (irset_next r1 n0)) M lv C HM Hput) as K1. cbn [wset_s wset_r wset_c w_s w_r w_c] in K1.
    pose proof (lmemA_next v _ r2 _ C K1 eq_refl eq_refl eq_refl Hput) as K2. cbn [wset_s wset_r wset_c w_s w_r w_c] in K2.
    set (ML := wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 lv)) (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r2)))
      in K2.
    assert (MFL : MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 ML).
    { unfold ML. eapply MFRAMEA_trans; [exact MF0 |]. eapply MFRAMEA_trans; [| mfw]; mfw. }
    assert (Pr2 : ir_put r2 = ir_put r1 /\ ir_next r2 = ir_next r1 /\ ir_have r2 = ir_have r1 /\ ir_left r2 = ir_left r1)
      by (unfold r2; repeat split; reflexivity).
    destruct Pr2 as (Pp & Pn & Ph & Pl).
    assert (Ep2 : ir_put (w_r (mkW s c r2)) = ir_put (w_r w0)) by (cbn; exact Ep0).
    assert (HX2 : forall s', is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s ->
                             is_havedict s' = is_havedict s -> live_modeA (is_mode s') ->
                             bk_okA (is_mode s') (is_back s') -> is_mode s' <> FLAGS -> LXA v (mkW s' c r2))
      by (intros s' E1 E2 E3 E4 Hl Hb Nf; exact (LXA_td s c r1 s' r2 HX Hmd E1 E2 E3 E4 Hl Hb Nf eq_refl eq_refl)).
    assert (G26r : zw (ir_hold r1 / 2 ^ 3) = zw (ir_hold r2)) by reflexivity.
    assert (G19r : zw (ir_bits r1 - 3) = zw (ir_bits r2)) by reflexivity.
     
    pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C344.
    destruct (Z.eq_dec t 0) as [T0|T0].
    {  
      rewrite (proj2 (Z.eqb_eq _ _) T0).
      destruct (itd_st M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) F9 F25 F7 F22' G21 G19 G26 HFA HFAa
                  HS HSa HZ ltac:(lia) ltac:(lia) Hh64 DS DZS DZF AmS AmZ AmF Zs C344
                  ltac:(intros y Hy; apply MFm; lia) ltac:(intros y Hy; apply MSm; lia) RNG FpF FpS FpSs
                  H11 H14 B3 T0) as (R1 & MS1 & A19 & A26 & FR1).
      pose proof (lmemA_upd_mode v _ _ STORED C K2 ltac:(cbn; lia)) as K3. cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K3).
      - apply HX2; cbn [iset_mode iset_last is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
        + unfold live_modeA, InflCtx6a.live_modeA, STORED, SYNC. lia.
        + unfold bk_okA, InflCtx6a.bk_okA, STORED, LENEXT, DIST. split; intros E; discriminate E.
        + unfold STORED, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact G24.
      - rewrite A26; exact G26r.
      - rewrite A19; exact G19r.
      - iaA_keepr; exact G30.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, STORED, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. first [lia | match goal with |- ?G => idtac "GPUT" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - exact Ep2.
      - eapply MFRAMEA_trans; [| mfw]; exact MFL. }
    destruct (Z.eq_dec t 1) as [T1|T1].
    { 

      rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_eq _ _) T1).
      pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
      rewrite ShadowSym.shadow_of_div in C448. unfold SHB in C448.
      pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
      pose proof (ia_fs v _ _ 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464.
      pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_FK v C) as HFK.
      pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
      pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
      pose proof (ia_o_S v C) as OS.
      assert (OF : AddrAS.img_hi <= FA) by (unfold IA_SAVE in *; lia).
      assert (HC : HIGHMEM_LO + 16 <= CSP) by (unfold IA_CSTK in *; lia).
      assert (HC2 : CSP <= 2 ^ 47) by lia.
      assert (DCF : CSP <= FA \/ FA + 640 <= CSP - 16)
        by (pose proof (ia_d_fC v C) as DFC; unfold IA_CSTK, IA_SAVE in *; lia).
      assert (DCS : CSP <= S \/ S + 7176 <= CSP - 16).
      { destruct (Z_le_gt_dec CSP S) as [L|L]; [left; exact L|].
        destruct (Z_le_gt_dec (S + 7176) (CSP - 16)) as [L'|L']; [right; exact L'|]. exfalso.
        destruct (ia_d_sS v C (Z.max S (CSP - 16)) ltac:(lia_nd)) as (N1 & _). apply N1. unfold IA_CSTK. lia_nd. }
      pose proof (proj1 (la_rt _ _ _ HM)) as HSB.
      pose proof (la_map_cs _ _ _ HM) as MCs. unfold mapped in MCs.
      assert (WC : forall y : word, CSP - 8 <= bv_unsigned y < CSP -> M y <> None)
        by (intros y Hy; apply MCs; unfold IA_CSTK; lia).
      assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
        by (intros y Hy; apply MFm; lia_nd).
      assert (WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None) by (intros y Hy; apply MSm; lia).
      pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
      assert (FpC : rng RNG (CSP - 16) 16) by (eapply rng_sub; [exact Rcs | unfold IA_CSTK in *; lia | lia]).
      assert (FpI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)) by (eapply rng_sub; [exact Rimg | lia | lia]).
      assert (Hl64 : 0 <= ir_left r1 < 2 ^ 64) by lia_nd.
      pose proof (lmemA_csp8 _ ML itd_FXR K2 ltac:(cbn [wset_s wset_r w_r]; lia_nd)) as K2c.
      pose proof (lmemA_upd_lencode v _ _ CLenfix C K2c ltac:(cbn; lia)) as K3. cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      pose proof (lmemA_upd_lenbits v _ _ 9 C K3 ltac:(cbn; lia)) as K4. cbn [wset_s wset_r wset_c w_s w_r w_c] in K4.
      pose proof (lmemA_upd_distcode v _ _ CDistfix C K4 ltac:(cbn; lia)) as K5. cbn [wset_s wset_r wset_c w_s w_r w_c] in K5.
      pose proof (lmemA_upd_distbits v _ _ 5 C K5 ltac:(cbn; lia)) as K6. cbn [wset_s wset_r wset_c w_s w_r w_c] in K6.
      pose proof (lmemA_upd_mode v _ _ LEN_ C K6 ltac:(cbn; lia)) as K7. cbn [wset_s wset_r wset_c w_s w_r w_c] in K7.
      destruct (Z.eq_dec flush Z_TREES) as [F6|F6].
      - rewrite (proj2 (Z.eqb_eq _ _) F6).
         
        destruct (itd_fxt M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_ret r1 mod 2 ^ 64) flush 0
                    CSP (ir_left r1) FK F9 F25 G21 G19 G26 HFA HS HZ ltac:(lia_nd) ltac:(lia_nd) Hh64
                    ltac:(apply Z.mod_pos_bound; lia_nd) Cfl ltac:(lia_nd) DS DZS DZF AmS AmZ AmF Zs Zz C344 C488 C296 C368
                    C232 C448 C408 C416 C456 C464 C480 HFK Hl64 HC HC2 DCS DCF HSB OS OF WC WF WS RNG FpF FpS FpSs
                    FpZs FpC FpI H11 H15 F2 G30 B3 T1 ltac:(unfold Z_TREES in F6; lia_nd))
          as (R1 & MS1 & A19 & A26 & A27 & A21 & A1 & A30 & A10 & A28 & A31 & A7 & A29 & A2 & FR1).
        assert (A30s : getr R1 30 = zw (shadow_of (S + 8)))
          by (rewrite A30, ShadowSym.shadow_of_div; unfold SHB; reflexivity).
        exists R1. eexists. exists pca_leave. split; [exact MS1|].
        cbn [arm_postA]. split; [reflexivity|].
        split.
        + unfold loop_postA.
          split; [exact (LMEMAN_of v _ _ K7)|].
          split; [apply HX2; cbn [iset_mode iset_last InflateArms.fixedtables iset_lencode iset_lenbits iset_distcode
                                  iset_distbits is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity;
                  [unfold live_modeA, InflCtx6a.live_modeA, LEN_, SYNC; lia | unfold bk_okA, InflCtx6a.bk_okA, LEN_, LENEXT, DIST; split; intros E; discriminate E
                  | unfold LEN_, FLAGS; discriminate]|].
          split; [sbt SB0|].
          unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
          split; [unfold LVARSA; cbv zeta; cbn [w_r];
                  split; [exact A21|]; split; [iaA_keepr; exact G24|]; split; [rewrite A26; exact G26r|];
                  split; [rewrite A19; exact G19r | exact A29]|].
          cbn [w_r]. rewrite A27, zw_mod. reflexivity.
        + cbn [w_r]. rewrite Pp, Ep0. do 5 (eapply MFRAMEA_trans; [| mfw]). eapply MFRAMEA_trans; [| mfw_cs].
          exact MFL.
      - rewrite (proj2 (Z.eqb_neq _ _) F6).
         
        destruct (itd_fx M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) flush CSP (ir_left r1) FK
                    F9 F25 G21 G19 G26 HFA HS HZ ltac:(lia_nd) ltac:(lia_nd) Hh64 Cfl
                    DS DZS DZF AmS AmZ AmF Zs C344 C488 C232 C448 C408 C416 C456 C464 C480 HFK Hl64 HC HC2 DCS DCF
                    HSB OS OF WC WF WS RNG FpF FpS FpSs FpC FpI H11 H15 F2 G30 B3 T1
                    ltac:(unfold Z_TREES in F6; lia_nd))
          as (R1 & MS1 & A19 & A26 & A1 & A30 & A10 & A28 & A31 & A7 & A29 & A2 & FR1).
        assert (A30s : getr R1 30 = zw (shadow_of (S + 8)))
          by (rewrite A30, ShadowSym.shadow_of_div; unfold SHB; reflexivity).
        apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K7).
        + apply HX2; cbn [iset_mode iset_last InflateArms.fixedtables iset_lencode iset_lenbits iset_distcode
                          iset_distbits is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
          * unfold live_modeA, InflCtx6a.live_modeA, LEN_, SYNC. lia.
          * unfold bk_okA, InflCtx6a.bk_okA, LEN_, LENEXT, DIST. split; intros E; discriminate E.
          * unfold LEN_, FLAGS. discriminate.
        + unfold LFIXA; iaA_keepr; repeat split; assumption.
        + iaA_keepr; exact G24.
        + rewrite A26; exact G26r.
        + rewrite A19; exact G19r.
        + exact A29.
        + cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, LEN_, MEM. first [lia_nd | match goal with |- ?G => idtac "GMD" G end; fail].
        + cbn [wset_s wset_r wset_c w_s w_r w_c]. lia_nd.
        + cbn [wset_s wset_r wset_c w_s w_r w_c]. lia_nd.
        + sbt SB0.
        + exact Ep2.
        + do 5 (eapply MFRAMEA_trans; [| mfw]). eapply MFRAMEA_trans; [| mfw_cs]. exact MFL. }
    destruct (Z.eq_dec t 2) as [T2|T2].
    {  
      rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_neq _ _) T1), (proj2 (Z.eqb_eq _ _) T2).
      destruct (itd_tb M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) F9 F25 F7 F22' G21 G19 G26 HFA HFAa
                  HS HSa HZ ltac:(lia) ltac:(lia) Hh64 DS DZS DZF AmS AmZ AmF Zs C344
                  ltac:(intros y Hy; apply MFm; lia) ltac:(intros y Hy; apply MSm; lia) RNG FpF FpS FpSs
                  H11 H14 B3 T2) as (R1 & MS1 & A19 & A26 & FR1).
      pose proof (lmemA_upd_mode v _ _ TABLE C K2 ltac:(cbn; lia)) as K3. cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
      apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K3).
      - apply HX2; cbn [iset_mode iset_last is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
        + unfold live_modeA, InflCtx6a.live_modeA, TABLE, SYNC. lia.
        + unfold bk_okA, InflCtx6a.bk_okA, TABLE, LENEXT, DIST. split; intros E; discriminate E.
        + unfold TABLE, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact G24.
      - rewrite A26; exact G26r.
      - rewrite A19; exact G19r.
      - iaA_keepr; exact G30.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, TABLE, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - exact Ep2.
      - eapply MFRAMEA_trans; [| mfw]; exact MFL. }
     
    assert (T3 : t = 3) by lia.
    rewrite (proj2 (Z.eqb_neq _ _) T0), (proj2 (Z.eqb_neq _ _) T1), (proj2 (Z.eqb_neq _ _) T2).
    destruct (itd_bd M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) F9 F25 F7 F22' G21 G19 G26 HFA HFAa
                HS HSa HZ HZa ltac:(lia) ltac:(lia) Hh64 DS DZS DZF AmS AmZ AmF Zs Zz C344 C224
                ltac:(intros y Hy; apply MFm; lia) ltac:(intros y Hy; apply MSm; lia) ltac:(intros y Hy; apply MZm; lia)
                RNG FpF FpS FpSs FpZ FpZs H11 H14 B3 T3) as (R1 & MS1 & A19 & A26 & FR1).
    assert (OK : MsgA.msgA_ok MSG_invalid_block_type AddrAS.d_inflate____str__6)
      by (right; vm_compute; repeat (first [left; reflexivity | right])).
    pose proof (lmemA_msg v _ _ MSG_invalid_block_type AddrAS.d_inflate____str__6 C K2 ltac:(cbn; lia) OK) as K3.
    cbn [wset_s wset_r wset_c w_s w_r w_c] in K3.
    pose proof (lmemA_upd_mode v _ _ BAD C K3 ltac:(cbn; lia)) as K4. cbn [wset_s wset_r wset_c w_s w_r w_c] in K4.
    apply (disp_anyG itd_J w0 _ M0 R M R1 _ MS1 K4).
    - apply (LXA_hbad v (iset_last s lv) c r2 MSG_invalid_block_type); [| unfold MSG_invalid_block_type; lia].
      apply HX2; cbn [iset_last is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold live_modeA, InflCtx6a.live_modeA, TYPE, TYPEDO, SYNC; lia.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold bk_okA, InflCtx6a.bk_okA, TYPE, TYPEDO, LENEXT, DIST; split; intros E; discriminate E.
      + destruct Hmd as [Hm|Hm]; rewrite Hm; unfold TYPE, TYPEDO, FLAGS; discriminate.
    - unfold LFIXA; iaA_keepr; repeat split; assumption.
    - iaA_keepr; exact G24.
    - rewrite A26; exact G26r.
    - rewrite A19; exact G19r.
    - iaA_keepr; exact G30.
    - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, BAD, MEM. first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
    - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
    - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
    - sbt SB0.
    - exact Ep2.
    - do 2 (eapply MFRAMEA_trans; [| mfw]). exact MFL.
  Qed.

   
  Lemma land_m8 : forall b, 0 <= b < 64 -> Z.land b (-8) = wrap32 (b - Z.land b 7).
  Proof.
    intros b Hb. assert (L7 : Z.land b 7 = b mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    rewrite L7.
    pose proof (Z.mod_pos_bound b (2 ^ 3) ltac:(lia)) as Bm.
    pose proof (Z.div_mod b (2 ^ 3) ltac:(lia)) as Dm.
    pose proof (Z.div_pos b (2 ^ 3) ltac:(lia) ltac:(lia)) as Dp.
    rewrite wrap32_id by lia.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. lia.
  Qed.

   
  Lemma itd_core : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) ->
    (is_mode s = TYPE \/ is_mode s = TYPEDO) -> - 2 ^ 31 <= is_last s < 2 ^ 31 ->
    LFIXA v R -> LVARSA v (mkW s c r) R ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> ir_put r = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_TYPEDO ivar_16 flush (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r n0 R M HM HX RG Hmd HL HF HV SB0 MF0 Ep0.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & Zi & _).
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (la_map_Z _ _ _ HM) as MZm. unfold mapped in MZm.
    pose proof (la_map_f _ _ _ HM) as MFm. unfold mapped in MFm.
    pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C344.
    pose proof (ia_fs v _ _ 120 _ HM ltac:(unfold ia_fslots; ia_inl)) as C184.
    

    pose proof (ia_fs v _ _ 72 _ HM ltac:(unfold ia_fslots; ia_inl)) as C72.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
    pose proof (la_retc _ _ _ HM) as C296r. cbn [w_r ir_ret irset_next] in C296r.
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
    { eapply cell_mod; [exact C296r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    pose proof (isl_last s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C12.
    cbn [is_last iset_head w_s] in C12.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof HX as (_ & _ & _ & _ & _ & Xret & _). cbn [w_r] in Xret.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput : 0 <= ir_put (irset_next r n0) <= NO) by (cbn [ir_put irset_next]; lia).
    destruct (Z.eq_dec (is_last s) 0) as [L0|L0].
    2: {  
      iv16; rewrite (InflA_Type2.InflA_Type.arm_TYPEDO_last flush s c r L0).
      set (r' := irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7)))
                            (wrap32 (ir_bits r - Z.land (ir_bits r) 7))).
      assert (Pp' : ir_put r' = ir_put r) by reflexivity. assert (Pn' : ir_next r' = ir_next r) by reflexivity.
      assert (MS : exists R1, mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom)
                     (mkst R1 (zw ihd_D) (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r)))
                                                 (zw (S + 8)) (Z_to_le_bytes 4 16206)) s6a_rom)
                     /\ getr R1 19 = zw (Z.land (ir_bits r) (-8))
                     /\ getr R1 20 = zw (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))
                     /\ (forall q, reg_in q [11; 12; 14; 19; 20]%bv = false -> getr R1 q = getr R q)).
      { destruct (Z_lt_le_dec 0 (is_last s)) as [Lp|Ln].
        - exact (itd_last M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) (is_last s) F9 F25 F7 F22' V21 V19 V26
                   HFA HFAa HS HSa HZ ltac:(lia) ltac:(lia) Hh64 ltac:(lia) DS DZS DZF AmS AmZ AmF Zs C344 C488
                   C12 ltac:(intros y Hy; apply MFm; lia) ltac:(intros y Hy; apply MSm; lia) RNG FpF FpS FpSs L0).
        - assert (C12n : cell s6a_segs M (S + 12) 4 (is_last s + 2 ^ 32)).
          { eapply cell_mod; [exact C12|]. cbn. rewrite Z.add_mod, Z.mod_same, Z.add_0_r, Z.mod_mod by lia.
            reflexivity. }
          exact (itd_lastn M R FA S ZP (I0 + ir_next r) (ir_hold r) (ir_bits r) 0 (is_last s + 2 ^ 32) F9 F25 F7 F22'
                   V21 V19 V26 HFA HS HZ ltac:(lia) ltac:(lia) Hh64 ltac:(lia) ltac:(lia) DS DZS DZF AmS AmZ
                   AmF Zs C344 C488 C12n ltac:(intros y Hy; apply MFm; lia) ltac:(intros y Hy; apply MSm; lia) RNG FpF
                   FpS FpSs). }
      destruct MS as (R1 & MS1 & A19 & A26 & FR1).
      pose proof (lmemA_next v (mkW s c (irset_next r n0)) r' M C HM eq_refl eq_refl eq_refl Hput) as K1.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K1.
      pose proof (lmemA_upd_mode v _ _ CHECK C K1 ltac:(cbn; lia)) as K2.
      cbn [wset_s wset_r wset_c w_s w_r w_c] in K2.
      rewrite Ep0 in MF0.
      apply (disp_anyG itd_D w0 _ M0 R M R1 _ MS1 K2).
      - apply (LXA_td s c r _ r' HX Hmd); cbn [iset_mode is_wrap is_wbits is_flags is_havedict is_mode is_back];
          try reflexivity.
        + unfold live_modeA, InflCtx6a.live_modeA, CHECK, SYNC. lia.
        + unfold bk_okA, InflCtx6a.bk_okA, CHECK, LENEXT, DIST. split; intros E; discriminate E.
        + unfold CHECK, FLAGS. discriminate.
      - unfold LFIXA; iaA_keepr; repeat split; assumption.
      - iaA_keepr; exact V24.
      - rewrite A26. reflexivity.
      - rewrite A19, land_m8 by lia. reflexivity.
      - iaA_keepr; exact V30.
      - cbn [wset_s wset_r wset_c w_s w_r w_c is_mode iset_mode]. unfold HEAD, CHECK, MEM. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - cbn [wset_s wset_r wset_c w_s w_r w_c]. lia.
      - sbt SB0.
      - cbn. exact Ep0.
      - eapply MFRAMEA_trans; [exact MF0|]. eapply MFRAMEA_trans; [| mfw]; mfw. }
     
    assert (C12z : cell s6a_segs M (S + 12) 4 0) by (rewrite <- L0; exact C12).
    destruct (Z_lt_le_dec (ir_bits r) 3) as [B2|B3].
    - destruct (Z.eq_dec (ir_have r) 0) as [V0|V0].
      +  
        iv16; rewrite (InflA_Type2.InflA_Type.arm_TYPEDO_leave flush s c r (mkW s c r) L0
                   (nb_leave 7 3 (mkW s c r) ltac:(cbn [w_r]; lia) V0)).
        destruct (itd_dry M R FA S ZP (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) 0 F9 F25
                    V19 V24 HFA HFAa HS HSa HZ HZa ltac:(lia) ltac:(apply Z.mod_pos_bound; lia) ltac:(lia)
                    DS DZS DZF AmS AmZ AmF Zs Zz C344 C296 C368 C12z C72 RNG FpF FpS FpSs FpZs eq_refl ltac:(lia) V0)
          as (R1 & MS1 & A27 & FR1).
        exists R1, M, pca_leave. split; [exact MS1|].
        cbn [arm_postA]. split; [reflexivity|].
        split; [| cbn [w_r]; rewrite Ep0 in MF0; rewrite Ep0; exact MF0].
        unfold loop_postA.
        assert (HMN : LMEMAN v (mkW s c r) M) by (exists n0; exact HM).
        split; [exact HMN|]. split; [exact HX|]. split; [exact SB0|].
        unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption|].
        cbn [w_r]. rewrite A27, zw_mod. reflexivity.
      +  
        pose proof (lmemA_in_at v _ M (ir_next r) HM ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
        destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
          as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
        cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
        set (r1 := w_r (pull1 (mkW s c r))) in *.
        assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
        assert (HN : NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)).
        { rewrite <- Ep. unfold NEEDBITS. apply (nb_pull 7 3 (mkW s c r)); cbn [w_r]; [lia | exact V0 | fold r1; lia]. }
        pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    assert (actual_memory : LayoutA.amem_rng (I0+4) (NI-4)) by
      (pose proof (ia_am v C) as (_ & _ & _ & _ & _ & input & _); unfold LayoutA.amem_rng in *; lia).
        destruct (itd_pull M R FA S (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r)
                    (arr_get (ic_input c) (ir_next r)) (I0+4) (NI-4) 0 F9 V21 V19 V24 F25 V26 HFA HS
                    ltac:(lia) ltac:(lia) ltac:(lia) Hbyte eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    (Zi ltac:(lia)) Cb0 AmS Zs C344 C72 C12z RNG FpF FpS FpSs FpI FpIs)
          as (R1 & MS1 & A26 & A19 & A24 & A21 & A11 & A14 & A15 & FR1).
        assert (P0b : 0 < 2 ^ ir_bits r) by (apply Z.pow_pos_nonneg; lia).
        iv16; rewrite (InflA_Type2.InflA_Type.arm_TYPEDO_run flush s c r s c r1 L0 HN ltac:(rewrite Ebits; lia_nd)
                   ltac:(rewrite Ehold, Ebits, Z.pow_add_r by lia;
                         first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; nia) | nia ])).
        pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl eq_refl eq_refl eq_refl)
          as HM1. cbn [wset_s wset_r wset_c w_s w_r w_c] in HM1.
        destruct (itd_tail w0 M0 s c r1 n0 R1 M HM1 (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)
                    RG1 Hmd ltac:(lia) ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(rewrite A21, Enext; f_equal; lia) ltac:(rewrite A24, Ehave; reflexivity)
                    ltac:(rewrite A26, Ehold; reflexivity) ltac:(rewrite A19, Ebits; reflexivity)
                    ltac:(iaA_keepr; exact V30) A11 A14 A15 SB0 MF0 Ep0)
          as (R2 & M2 & pc2 & MS2 & POST).
        exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
    -  
      iv16; rewrite (InflA_Type2.InflA_Type.arm_TYPEDO_run flush s c r s c r L0
                 (needbits_k_done 8 3 (mkW s c r) B3) ltac:(lia) ltac:(lia)).
      destruct (itd_skip M R FA S ZP (ir_bits r) 0 F9 F25 V19 HFA HFAa HS HSa HZ
 ltac:(lia) ltac:(lia) DS DZS DZF AmS AmZ AmF Zs C344 C12z C72 RNG FpF FpS
                  FpSs eq_refl B3) as (R1 & MS1 & A11 & A14 & A15 & FR1).
      destruct (itd_tail w0 M0 s c r n0 R1 M HM HX RG Hmd B3 ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact V21) ltac:(iaA_keepr; exact V24) ltac:(iaA_keepr; exact V26)
                  ltac:(iaA_keepr; exact V19) ltac:(iaA_keepr; exact V30) A11 A14 A15 SB0 MF0 Ep0)
        as (R2 & M2 & pc2 & MS2 & POST).
      exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.

   
  Lemma ity_core : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) -> is_mode s = TYPE ->
    - 2 ^ 31 <= is_last s < 2 ^ 31 -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> ir_put r = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw ity_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_TYPE ivar_16 flush (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r n0 R M HM HX RG Hm HL HF HV SB0 MF0 Ep0.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_flush v C) as Cfl.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 168 _ HM ltac:(unfold ia_fslots; ia_inl)) as C168.
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
    pose proof (la_retc _ _ _ HM) as C296r. cbn [w_r ir_ret irset_next] in C296r.
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
    { eapply cell_mod; [exact C296r | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof HX as (_ & _ & _ & _ & _ & Xret & _). cbn [w_r] in Xret.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)); lia).
    unfold arm_TYPE. cbn [iv_flush_exits ivar_16 andb].
    destruct (Z_le_gt_dec 5 flush) as [F5|Fl4].
    -  
      assert (EB : ((flush =? Z_BLOCK) || (flush =? Z_TREES))%bool = true).
      { unfold Z_BLOCK, Z_TREES. destruct (Z.eq_dec flush 5) as [->|N5]; [reflexivity|].
        rewrite (proj2 (Z.eqb_neq _ _) N5). replace flush with 6 by lia. reflexivity. }
      rewrite EB.
      destruct (ity_lv M R FA S ZP (ir_ret r mod 2 ^ 64) flush F9 F25 HFA
                  HFAa HS HSa HZ HZa ltac:(apply Z.mod_pos_bound; lia) Cfl DS DZS DZF
                  AmS AmZ AmF Zz C296 C368 RNG FpF FpZs F5 C168) as (R1 & MS1 & A27 & FR1).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [aleave arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep0 in MF0; rewrite Ep0; exact MF0].
      unfold loop_postA.
      assert (HMN : LMEMAN v (mkW s c r) M) by (exists n0; exact HM).
      split; [exact HMN|]. split; [exact HX|]. split; [exact SB0|].
      unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption|].
      cbn [w_r]. rewrite A27, zw_mod. reflexivity.
    -  
      assert (EB : ((flush =? Z_BLOCK) || (flush =? Z_TREES))%bool = false).
      { unfold Z_BLOCK, Z_TREES. rewrite (proj2 (Z.eqb_neq flush 5) ltac:(lia)), (proj2 (Z.eqb_neq flush 6) ltac:(lia)).
        reflexivity. }
      rewrite EB.
      assert (C168' : cell s6a_segs M (FA + 168) 8 (flush + (2 ^ 64 - 5))).
      { eapply cell_mod; [exact C168|]. change (8 * Z.of_nat 8) with 64.
        replace (flush + (2 ^ 64 - 5)) with ((flush - 5) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia.
        reflexivity. }
      destruct (ity_go M R FA S ZP flush F9 F25 HFA HS HZ
 Cfl AmS AmZ AmF RNG FpF ltac:(lia) C168') as (R1 & MS1 & FR1).
      destruct (itd_core w0 M0 s c r n0 R1 M HM HX RG (or_introl Hm) HL
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption) SB0 MF0 Ep0)
        as (R2 & M2 & pc2 & MS2 & POST).
      exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.
End P23.

Theorem arm_TYPE_simA_N : GzipOutputCursorA.arm_stmtAN TYPE.
Proof.
  unfold GzipOutputCursorA.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 4 <= ir_next (w_r w)) as N4.    
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_TYPE (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof (GzipOutputG1LibAA.RGA_of_pinvc v _ PI N4) as RG.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  rewrite ity_A_eq.
  exact (ity_core v C RNG FP (mkW s c r) M s c r (ir_next r) R M
           ltac:(destruct r; exact HM) HX RG Hm HL HF HV (sbA_refl s) (mfA_refl v _ M) eq_refl).
Qed.
 


Theorem arm_TYPE_simAT_N : GzipOutputCursorA.arm_stmtATN TYPE.    
Proof. exact (GzipOutputCursorA.arm_stmtATN_of_N TYPE arm_TYPE_simA_N). Qed.
 


Theorem arm_TYPEDO_simA_N : GzipOutputCursorA.arm_stmtAN TYPEDO.
Proof.
  unfold GzipOutputCursorA.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof (NPw : 4 <= ir_next (w_r w)) as N4.    
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_TYPEDO (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof (GzipOutputG1LibAA.RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  assert (HL : - 2 ^ 31 <= is_last s < 2 ^ 31).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & Hl & _). exact Hl. }
  rewrite itd_D_eq.
  exact (itd_core v C RNG FP (mkW s c r) M s c r (ir_next r) R M
           ltac:(destruct r; exact HM) HX RG (or_intror Hm) HL HF HV (sbA_refl s) (mfA_refl v _ M) eq_refl).
Qed.
 


Theorem arm_TYPEDO_simAT_N : GzipOutputCursorA.arm_stmtATN TYPEDO.    
Proof. exact (GzipOutputCursorA.arm_stmtATN_of_N TYPEDO arm_TYPEDO_simA_N). Qed.
 

End FXG.
