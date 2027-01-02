(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3b: my world's pad-only cells4_rdn_bytes -> J6S's InflMem.cells_rdn_bytes (input cells from I0) (1) *)
(*                    driver world, the N-forms back: 2 `proj1 NPw` (the driver's NPA is the bound itself); 2 theorem(s) renamed _N with the lead's statements given back: copy_armA, copyu_armA *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (3 next, 0 index) *)
(*                    driver (unpadded) world, second mechanical pass: 2 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CpA2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): COPY on the walk relation, part 2: the call case and the
   arms. With copy = min(length, have, left) > 0, InflA_Cp1a.icp_pre to __asan_memcpy(put, next, copy) (the footprint
   contract J6BA/IbMcF6a.asan_memcpy_run6aM, a Section hypothesis as in g-residue's IbA_Sto9a; IAFP r11's fa_wsh_in /
   fa_wsh_out give its shadow windows), then icp_post and the dispatch head (ia_head_entryN). The memory relation
   along the way: lmemA_next / lmemA_tmp for the frame stores before the call, lmemA_rgen for the copied bytes past
   put, lmemA_stk for __asan_memcpy's stack, then lmemA_next, lmemA_rgen for put / the output's blit (frame 448), and
   lmemA_upd_length after the call.
   - copy_coreA: COPY's core from +0x1200 with LMEMAN (STORED's code falls in);
   - copy_armA_N / copyu_armA_N (COPY_, +0x11e8: mode := COPY, then the core). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMcF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LitA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_CpA1a.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module CP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Stored.InflA_Copy.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Section CpCall.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** copy > 0: __asan_memcpy, frame 496 / 448, length, the head *)
  Lemma copy_callA : forall s c r R M,
    is_mode s = COPY -> 0 < is_length s <= 65535 -> 0 < ir_have r -> 0 < ir_left r -> RINV NI NO r -> CINV NI NO c ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    let k := Z.min (Z.min (is_length s) (ir_have r)) (ir_left r) in
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ARun tt (mkW (CP.copy_s s k) (CP.copy_c c r k) (CP.copy_r r k))) R' M' pc'
      /\ res_frameN v (mkW s c r) M (@ARun unit tt (mkW (CP.copy_s s k) (CP.copy_c c r k) (CP.copy_r r k))) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL Hh Hl RI CI HMN HX HF HV C504 N4 k.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    pose proof CI as CI0. InflArmLib6.open_cinv CI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (ia_am v C) as (Am_C & Am_F & _ & _ & _ & Am_I & Am_P & _). assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    assert (HNO : 0 < NO) by lia. assert (HNI : 0 < NI) by lia. specialize (Am_P HNO).
    pose proof (ia_o_P v C HNO) as OP.
    assert (HNI4 : 0 < NI) by lia. pose proof (ia_o_I v C HNI4) as OI.   (* r12 (A): the input past its pad *)
    pose proof (ia_d_IP v C) as DIP. unfold sep in DIP.
    assert (P47 : P0 + NO <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (I47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    unfold IA_CSTK in *.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hk : 0 < k /\ k <= is_length s /\ k <= ir_have r /\ k <= ir_left r) by (subst k; lia).
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (la_putc _ _ _ HM) as C448. cbn [w_r ir_put irset_next] in C448.
    (* ---- to __asan_memcpy ---- *)
    (* zlib 1.4 (                 ): next stays in s10 until the return; the memory relation is LMEMA at the stale
       next n0 (rn) through the call, and next goes back to frame 496 after it *)
    set (rn := irset_next r n0) in HM.
    (* lia sees ir_put rn / ir_out rn as atoms: their values *)
    assert (Epn : ir_put rn = ir_put r) by reflexivity.
    assert (Eon : ir_out rn = ir_out r) by reflexivity.
    assert (Ern : ir_ret rn = ir_ret r) by reflexivity.
    destruct (icp_pre M R FA S (I0 + ir_next r) (ir_have r) (ir_left r) (is_length s) (P0 + ir_put r) RNG F9 V21 V24 V30
                F28 F7 F25 FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C504 CL
                C448 ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) ltac:(intros x Hx; apply WW; left; lia)
                ltac:(intros x Hx; apply WW; left; lia) Rf Rs Rsh)
      as (R1 & Ms1 & P1 & P10 & P11 & P12 & P21 & P22 & P27 & Pfr).
    change (Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)) with k in Ms1, P12, P21.
    (* LMEMA at the call: the three temporaries 504 / 112 / 488 written *)
    pose proof (lmemA_tmp v C (mkW s c rn) _ 504 ((S + 108) / 2 ^ 3 + 2147450880) HM ltac:(lia) ltac:(lia) Hput) as K1.
    pose proof (lmemA_tmp v C (mkW s c rn) _ 112 (ir_left r) K1 ltac:(lia) ltac:(lia) Hput) as K2.
    pose proof (lmemA_tmp v C (mkW s c rn) _ 488 k K2 ltac:(lia) ltac:(lia) Hput) as K3.
    change (wbytes (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
                           (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r))) (zw (FA + 488)) (Z_to_le_bytes 8 k))
      with (icp_pre_mem M FA S (ir_left r) k) in K3.
    set (M1 := icp_pre_mem M FA S (ir_left r) k) in *.
    (* ---- __asan_memcpy(put, next, k) ---- *)
    assert (Hn : Z.of_nat (Z.to_nat k) = k) by lia.
    pose proof (la_in _ _ _ K3) as Cin. cbn [w_c] in Cin.
    pose proof (InflMem.cells_rdn_bytes s6a_segs M1 I0 NI (arr_get (ic_input c)) (ir_next r) (Z.to_nat k) Cin ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia)) as Hsrc.
    set (bs := cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat k)) in Hsrc.
    assert (Lbs : Z.of_nat (length bs) = k) by (subst bs; rewrite cbytes_length; exact Hn).
    pose proof (la_sh _ _ _ K3) as (_ & _ & ShI & ShP & _ & _ & _ & _ & _ & Stk).
    pose proof (la_awin _ _ _ K3) as (_ & AwI & AwP).
    pose proof (stkk_split M1 CSP 512 ltac:(clear - CC3; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Stk)
      as (_ & Stk4).
    assert (DPC : P0 + NO <= CSP - 16384 \/ CSP - 16384 + 16384 <= P0).
    { exact (ptw_iv P0 NO (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
               (fun x Hx Hc => proj1 (ia_d_sP v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))). }
    assert (DIC : I0 + NI <= CSP - 16384 \/ CSP - 16384 + 16384 <= I0).
    { exact (ptw_iv I0 NI (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
               (fun x Hx Hc => proj1 (ia_d_sI v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))). }
    assert (RET : ret_ok (zw icp_R)) by (unfold icp_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (AMEMCPY RNG M1 R1 (P0 + ir_put r) (I0 + ir_next r) (Z.to_nat k) bs (zw icp_R) CSP Hsrc)
      as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & HA2 & Hstk2 & HG2 & Hinv2).
    - lia.
    - rewrite Hn. lia.
    - lia.
    - rewrite Hn. lia.
    - rewrite Hn. lia.
    - rewrite Hn. intros x Hx. apply (la_map_P _ _ _ K3). lia.
    - rewrite Hn. intros _.
      split; [exact (shz_sub M1 I0 NI (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                       ltac:(lia) (ShI ltac:(lia)))|].   (* A7 *)
      split; [exact (shz_sub M1 P0 NO (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                       (ShP HNO))|].
      split; [exact (asan_win_sub M1 I0 NI (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia)
                       (AwI ltac:(lia)))|].
      exact (asan_win_sub M1 P0 NO (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia) (AwP HNO)).
    - exact (la_rt _ _ _ K3).
    - exact (la_inv _ _ _ K3).
    - unfold Callee6a.AM_STK, HIGHMEM_LO in *. lia.
    - lia.
    - exact Stk4.
    - intros x Hx. apply (la_map_cs _ _ _ K3). unfold Callee6a.AM_STK, IA_CSTK in *. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. lia.
    - exact RET.
    - exact P1.
    - change (reg_get R1 2) with (getr R1 2). rewrite Pfr by reflexivity. exact F2.
    - exact P10.
    - exact P11.
    - change (reg_get R1 12) with (getr R1 12). rewrite P12, Hn. reflexivity.
    - exact (fa_img _ _ FP).
    - eapply rng_sub; [exact (fa_obj _ _ FP (CSP - IA_CSTK) IA_CSTK
                               ltac:(unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)) | |];
        unfold Callee6a.AM_STK, IA_CSTK; lia.
    - rewrite Hn. eapply rng_sub; [exact (fa_in _ _ FP HNI) | lia | lia].
    - rewrite Hn. eapply rng_sub; [exact (fa_out _ _ FP HNO) | lia | lia].
    - rewrite Hn. intros _. split.
      + pose proof (fa_wsh_in _ _ FP (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia)) as X.
        unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in X. unfold win_sh. exact X.
      + pose proof (fa_wsh_out _ _ FP (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia)) as X.
        unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in X. unfold win_sh. exact X.
    - (* ---- LMEMA across the copy: the bytes past put, then __asan_memcpy's stack ---- *)
      set (Mo := wbytes M1 (zw (P0 + ir_put r)) bs) in *.
      assert (HAo : agree_out [(P0 + ir_put r, k)] M1 Mo).
      { subst Mo. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite Lbs; lia |].
        intros y Hy. rewrite Lbs in Hy. cbn [in_franges]. lia. }
      assert (K4 : LMEMA v (mkW s c rn) Mo).
      { apply (lmemA_rgen v (mkW s c rn) (mkW s c rn) M1 Mo [(P0 + ir_put r, k)] C K3 HAo);
          cbn [w_s w_c w_r].
        - intros x Hx. subst Mo. apply wbytes_grows. exact Hx.
        - subst Mo. apply mem_inv_wbytes; [exact (la_inv _ _ _ K3) | lia | rewrite Lbs; lia |].
          intros y Hy. rewrite Lbs in Hy. apply (la_map_P _ _ _ K3). lia.
        - intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (ia_rd_r_lit v C (x - P0) ltac:(lia) a n H x Hx ltac:(cbn [in_franges]; left; lia)).
        - eapply stk_shz0_agree; [exact HAo | | exact Stk].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (no_shadow_inS P0 NO (CSP - IA_CSTK) IA_CSTK y Am_P Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
        - reflexivity.
        - reflexivity.
        - intros M0 H. exact H.
        - pose proof (la_out _ _ _ K3) as X. cbn [w_r w_c] in X.
          eapply cells_agree_out; [exact HAo | | lia | lia | lia | exact X].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia.
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_putc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_nextc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_outc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_retc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)). }
      assert (K5 : LMEMA v (mkW s c rn) M2).
      { apply (lmemA_stk v (mkW s c rn) Mo M2 512 C K4 ltac:(lia) HA2); [| exact Hinv2 | exact Hstk2 | exact Hput].
        intros x Hx. apply HG2.
        destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r)) as [L1|L1];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r + k)) as [L2|L2]].
        - subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
        - apply (la_map_P _ _ _ K3). lia.
        - subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx. }
      (* ---- back from __asan_memcpy: the post walk ---- *)
      pose proof (la_fr _ _ _ K5) as (_ & FS2).
      pose proof (la_sc _ _ _ K5) as Msc2. cbn [w_s] in Msc2.
      pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M2 S _ _ Msc2) as CL2. cbn [iset_head is_length] in CL2.
      pose proof (la_sh _ _ _ K5) as (ZS2 & _).
      pose proof (la_map_f _ _ _ K5) as MF2. pose proof (la_map_S _ _ _ K5) as MSm2.
      pose proof (ia_FK v C) as HFK.
      assert (AmC4 : amem_rng (CSP - Callee6a.AM_STK) Callee6a.AM_STK)
        by (unfold Callee6a.AM_STK; unfold amem_rng in *; lia).
      pose proof (ia_d_fC v C) as DfC. unfold IA_CSTK in DfC.
      (* a frame byte is off the copy's stack window, its shadow and the output *)
      assert (FKP : forall o (w0 : nat) x, 0 <= o -> o + Z.of_nat w0 <= 512 -> cell s6a_segs Mo (FA + o) w0 x ->
                    cell s6a_segs M2 (FA + o) w0 x).
      { intros o w0 x Ho Hw Hc. eapply cell_agree_out; [exact HA2 | | lia | lia | exact Hc].
        intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin.
        destruct Hin as [Hin|[Hin|[]]].
        - unfold Callee6a.AM_STK in Hin. lia.
        - exact (no_shadow_inS FA (sp - FA) (CSP - Callee6a.AM_STK) Callee6a.AM_STK y Am_F' AmC4
                   ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia) Hin). }
      assert (FKO : forall o (w0 : nat) x, 0 <= o -> o + Z.of_nat w0 <= 512 -> cell s6a_segs M1 (FA + o) w0 x ->
                    cell s6a_segs Mo (FA + o) w0 x).
      { intros o w0 x Ho Hw Hc. eapply cell_agree_out; [exact HAo | | lia | lia | exact Hc].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)). }
      assert (C504k : cell s6a_segs M2 (FA + 488) 8 k).
      { apply FKP; [lia | zg |]. apply FKO; [lia | zg |]. subst M1. unfold icp_pre_mem.
        apply cell_write_same; [lia | zg]. }
      assert (C240 : cell s6a_segs M2 (FA + 112) 8 (ir_left r)).
      { apply FKP; [lia | zg |]. apply FKO; [lia | zg |]. subst M1. unfold icp_pre_mem.
        apply cell_write_other; [apply cell_write_same; [lia | zg] | lia | zg | lia
                                | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg]. }
      (* 1.4: frame 504 still holds the length's shadow address (the pre walk's first store) *)
      assert (C504s : cell s6a_segs M2 (FA + 504) 8 ((S + 108) / 2 ^ 3 + 2147450880)).
      { apply FKP; [lia | zg |]. apply FKO; [lia | zg |]. subst M1. unfold icp_pre_mem.
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        apply cell_write_same; [lia | zg]. }
      destruct (icp_post M2 R2 FA S FK (I0 + ir_next r) (ir_have r) (ir_left r) (is_length s) (P0 + ir_put r) k RNG
                  ltac:(rewrite FR2 by reflexivity; rewrite Pfr by reflexivity; exact F9)
                  ltac:(rewrite FR2 by reflexivity; rewrite Pfr by reflexivity; exact V21)
                  ltac:(rewrite FR2 by reflexivity; exact P21)
                  ltac:(rewrite FR2 by reflexivity; rewrite Pfr by reflexivity; exact V24)
                  ltac:(rewrite FR2 by reflexivity; exact P22)
                  ltac:(rewrite FR2 by reflexivity; rewrite Pfr by reflexivity; exact F25)
                  FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF AmF AmS ZS2 C504s C504k ltac:(fsl FS2) CL2 C240 ltac:(fsl FS2)
                  ltac:(fsl FS2) ltac:(rewrite <- shadow_of_div; fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)
                  ltac:(intros x Hx; apply MF2; lia) ltac:(intros x Hx; apply MF2; lia)
                  ltac:(intros x Hx; apply MSm2; lia) Rf Rs Rsh)
        as (R3 & Ms3 & T24 & T30 & T28 & T10 & T7 & T22 & T29 & T31 & T26 & T23 & Tfr).
      (* ---- the model's side: next / have (frame 496), put / left / the output's blit (frame 448), length ---- *)
      set (r1 := irset_have (irset_next r (ir_next r + k)) (ir_have r - k)).
      pose proof (lmemA_next v (mkW s c rn) r1 M2 C K5 eq_refl eq_refl eq_refl Hput) as K6.
      cbn [wset_r] in K6.
      replace (I0 + ir_next r1) with (I0 + ir_next r + k) in K6 by (subst r1; cbn; lia).
      set (M6 := wbytes M2 (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r + k))) in *.
      set (c2 := CP.copy_c c r k).
      set (r2 := irset_left (irset_put r1 (ir_put r + k)) (ir_left r - k)).
      set (M7 := wbytes M6 (zw (FA + 424)) (Z_to_le_bytes 8 (P0 + ir_put r + k))).
      assert (HA7 : agree_out [(FA + 424, 8)] M6 M7).
      { subst M7. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; zg |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges].
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia. }
      (* the copied bytes, still there at M6 *)
      assert (Cbs : forall i, 0 <= i < k ->
                    cell s6a_segs M6 (P0 + ir_put r + 1 * i) 1 (arr_get (ic_input c) (ir_next r + i))).
      { intros i Hi.
        pose proof (memcpy_dst_cells s6a_segs M1 (P0 + ir_put r) bs ltac:(lia) ltac:(rewrite Lbs; lia) i
                      ltac:(rewrite Lbs; lia)) as X.
        assert (EV : bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0)) = arr_get (ic_input c) (ir_next r + i)).
        { subst bs. rewrite (cbytes_nth (arr_get (ic_input c)) (Z.to_nat k) (Z.to_nat i) (ir_next r)) by lia.
          rewrite Z2Nat.id by lia. rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn.
          pose proof (Cinb (ir_next r + i) ltac:(lia)). lia. }
        assert (X' : cell s6a_segs Mo (P0 + ir_put r + 1 * i) 1 (arr_get (ic_input c) (ir_next r + i)))
          by (rewrite <- EV; exact X).
        clear X. rename X' into X.
        subst M6. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                         | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                           pose proof (ia_d_sP v C (P0 + ir_put r + 1 * i) ltac:(lia)) as (_ & D & _);
                                           lia].
        eapply cell_agree_out; [exact HA2 | | lia | zg | exact X].
        intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin.
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        destruct Hin as [Hin|[Hin|[]]].
        - unfold Callee6a.AM_STK in Hin. lia.
        - exact (no_shadow_inS P0 NO (CSP - Callee6a.AM_STK) Callee6a.AM_STK y Am_P AmC4
                   ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia) Hin). }
      pose proof (InflArmLib6.icset_outbuf_facts c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) k))
        as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      assert (K7 : LMEMA v (mkW s c2 r2) M7).
      { apply (lmemA_rgen v (mkW s c r1) (mkW s c2 r2) M6 M7 [(FA + 424, 8)] C K6 HA7); cbn [w_s w_c w_r].
        - intros x Hx. subst M7. apply wbytes_grows. exact Hx.
        - subst M7. apply mem_inv_wbytes; [exact (la_inv _ _ _ K6) | lia | rewrite length_Z_to_le_bytes; zg |].
          intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          apply (la_map_f _ _ _ K6). lia.
        - intros a n H x Hx Hin. cbn [in_franges] in Hin.
          exact (ia_rd_r_lit v C 0 ltac:(lia) a n H x Hx ltac:(cbn [in_franges]; right; exact Hin)).
        - pose proof (la_sh _ _ _ K6) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk6).
          eapply stk_shz0_agree; [exact HA7 | | exact Stk6].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (no_shadow_inS FA (sp - FA) (CSP - IA_CSTK) IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia)
                   ltac:(lia) Hy).
        - reflexivity.
        - subst c2. unfold CP.copy_c. exact E5.
        - intros M0 H. subst c2. unfold CP.copy_c. unfold izsA in *. rewrite E1, E2, E3, E4, E7, E8, E9, E10, E11.
          exact H.
        - subst c2 r2 r1. cbn [ir_put irset_left irset_put irset_have irset_next]. unfold CP.copy_c.
          rewrite E6. intros i Hi. rewrite arr_get_blit.
          destruct (Z_lt_le_dec i (ir_put r)) as [Hlo|Hge].
          + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 k) && arr_inb (ic_outbuf c) i) with false
              by (destruct (Z.leb_spec (ir_put r) i); [exfalso; lia | reflexivity]).
            pose proof (la_out _ _ _ K6 i ltac:(cbn; lia)) as X.
            cbn [w_c] in X.
            eapply cell_agree_out; [exact HA7 | | lia | zg | exact X].
            intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
            destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
          + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 k) && arr_inb (ic_outbuf c) i) with true.
            2:{ symmetry. unfold arr_inb. rewrite Col. destruct (Z.leb_spec (ir_put r) i); [| exfalso; lia].
                destruct (Z.ltb_spec i (ir_put r + Z.max 0 k)); [| exfalso; lia].
                destruct (Z.leb_spec 0 i); [| exfalso; lia]. destruct (Z.ltb_spec i NO); [reflexivity | exfalso; lia]. }
            pose proof (Cbs (i - ir_put r) ltac:(lia)) as X.
            replace (P0 + ir_put r + 1 * (i - ir_put r)) with (P0 + 1 * i) in X by lia.
            eapply cell_agree_out; [exact HA7 | | lia | zg | exact X].
            intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
            destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - subst M7 r2. cbn [ir_put irset_left irset_put]. replace (P0 + (ir_put r + k)) with (P0 + ir_put r + k) by lia.
          apply cell_write_same; [lia | zg].
        - subst M7. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_nextc _ _ _ K6).
        - subst M7. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_outc _ _ _ K6).
        - subst M7. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_retc _ _ _ K6). }
      pose proof (lmemA_upd_length v (mkW s c2 r2) M7 (is_length s - k) C K7
                    ltac:(subst r2 r1; cbn; lia)) as K8.
      cbn [wset_s w_s w_c w_r] in K8.
      change (wbytes M7 (zw (S + 108)) (Z_to_le_bytes 4 (is_length s - k)))
        with (icp_post_mem M2 FA S (I0 + ir_next r) (is_length s) (P0 + ir_put r) k) in K8.
      assert (EW : mkW (CP.copy_s s k) c2 (CP.copy_r r k) = mkW (iset_length s (is_length s - k)) c2 r2).
      { rewrite (CP.copy_s_small s k) by lia. rewrite (CP.copy_r_small r k) by lia. subst c2 r2 r1.
        destruct r; reflexivity. }
      rewrite EW.
      set (s2 := iset_length s (is_length s - k)) in *.
      pose proof (proj1 (LXA_U v _) HX) as HXu.
      pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
      destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
      assert (HX2 : LXA v (mkW s2 c2 r2)).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ _ _ HXu); subst s2 c2 r2 r1;
          cbn [is_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_left irset_put
               irset_have irset_next];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | (unfold CP.copy_c; rewrite E11; exact Xmsg)
                   | unfold COPY, HEAD; discriminate | unfold COPY, BAD; discriminate
                   | unfold InflCtx6.live_mode, COPY, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, COPY, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF3 : LFIXA v R3).
      { unfold LFIXA. repeat split.
        all: first [ exact T7 | exact T28 | exact T29 | exact T31 | exact T10
                   | rewrite T22, <- shadow_of_div; reflexivity
                   | rewrite Tfr, FR2, Pfr by reflexivity; assumption ]. }
      destruct (ia_head_entryN v C RNG (mkW s2 c2 r2) R3 _ FP K8 HX2 HF3
                  ltac:(cbn [w_r]; subst r2 r1; cbn; rewrite T24; reflexivity)
                  ltac:(cbn [w_r]; subst r2 r1; cbn; rewrite Tfr, FR2, Pfr by reflexivity; exact V26)
                  ltac:(cbn [w_r]; subst r2 r1; cbn; rewrite Tfr, FR2, Pfr by reflexivity; exact V19)
                  ltac:(cbn [w_r]; subst r2 r1; cbn; rewrite T30; reflexivity)
                  ltac:(subst s2; cbn [w_s is_mode iset_length]; rewrite Hm; unfold HEAD, COPY, MEM; lia)
                  ltac:(cbn [w_r]; subst r2 r1; cbn; lia) ltac:(cbn [w_r]; subst r2 r1; cbn; lia))
        as (R4 & M4 & Ms4 & HE4 & MF4).
      (* ---- the frame: the stores before the call, the copied bytes, the call's stack, the stores after ---- *)
      assert (MFa : MFRAMEAN v (ir_put r) (ir_put r) M M1).
      { subst M1. unfold icp_pre_mem.
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
                         (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r)))); [| mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))); mfw. }
      assert (MFb : MFRAMEAN v (ir_put r) (ir_put r + k) M1 Mo).
      { split; [lia|]. split; [intros x Hx; subst Mo; apply wbytes_grows; exact Hx|].
        intros x _ _ _ _ _ _ Ho. subst Mo. apply wbytes_inside; [lia | rewrite Lbs; lia | rewrite Lbs; lia]. }
      assert (MFc : MFRAMEAN v (ir_put r + k) (ir_put r + k) Mo M2).
      { split; [lia|]. split.
        - intros x Hx. apply HG2.
          destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r)) as [L1|L1];
            [| destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r + k)) as [L2|L2]].
          + subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
          + apply (la_map_P _ _ _ K3). lia.
          + subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
        - intros x _ _ N3 N4x _ _ _. apply HA2. unfold StackA.stk_out. cbn [in_franges].
          unfold Callee6a.AM_STK, IA_CSTK in *.
          intros [Hin|[Hin|[]]]; [lia|]. apply N4x.
          unfold shadow_of, SHB, nshz in Hin |- *. rewrite !Z.shiftr_div_pow2 in Hin |- * by lia.
          (*                speed edit (proof only): the side goals of this rewrite clear the context first (was 13.8-18.4 s u) *)
          change (2 ^ 3) with 8 in Hin |- *. rewrite !Z2Nat.id in Hin |- * by (clear - Hin CC1 CC3 CHi; Z.div_mod_to_equations; lia).
          clear - Hin CC1 CC3 CHi. Z.div_mod_to_equations. lia. }
      assert (MFd : MFRAMEAN v (ir_put r + k) (ir_put r + k) M2
                      (icp_post_mem M2 FA S (I0 + ir_next r) (is_length s) (P0 + ir_put r) k)).
      { unfold icp_post_mem.
        apply (MFRAMEAN_trans v _ (ir_put r + k) _ _
                 (wbytes (wbytes M2 (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r + k))) (zw (FA + 424))
                         (Z_to_le_bytes 8 (P0 + ir_put r + k)))); [| mfw].
        apply (MFRAMEAN_trans v _ (ir_put r + k) _ _
                 (wbytes M2 (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r + k)))); mfw. }
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r + k) M M4).
      { eapply MFRAMEAN_trans; [exact MFa|]. eapply MFRAMEAN_trans; [exact MFb|].
        eapply MFRAMEAN_trans; [exact MFc|]. eapply MFRAMEAN_trans; [exact MFd | exact MF4]. }
      exists R4, M4, (pca_arm (is_mode (w_s (mkW s2 c2 r2)))).
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact MS2 |
                eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
      assert (Ep2 : ir_put r2 = ir_put r + k) by (subst r2 r1; reflexivity).
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE4|].
        split; [subst s2; split; [reflexivity | split; reflexivity]|]. rewrite Ep2. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. rewrite Ep2. exact MFN.
  Qed.
  (** COPY's core: from +0x1200 with LMEMAN *)
  Lemma copy_coreA : forall s c r R M,
    is_mode s = COPY -> 0 <= is_length s <= 65535 -> RINV NI NO r -> CINV NI NO c ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_COPY (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_COPY (mkW s c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL RI CI HMN HX HF HV C504 N4.
    rewrite CP.arm_COPY_eq.
    destruct (Z.eq_dec (is_length s) 0) as [L0|L0].
    - rewrite (proj2 (Z.eqb_eq _ _) L0). exact (copy_zeroA v C RNG FP s c r R M Hm L0 RI HMN HX HF HV C504).
    - rewrite (proj2 (Z.eqb_neq _ _) L0). rewrite cmin_min.
      pose proof RI as RI0. InflArmLib6.open_rinv RI0.
      destruct (Z.eqb_spec (Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)) 0) as [K0|K0].
      + exact (copy_leaveA v C RNG FP s c r R M Hm ltac:(lia) ltac:(lia) RI HMN HX HF HV C504).
      + exact (copy_callA s c r R M Hm ltac:(lia) ltac:(lia) ltac:(lia) RI CI HMN HX HF HV C504 N4).
  Qed.

  (** COPY_'s code (+0x11e8, where STORED falls in): mode := COPY, then COPY's core *)
  Lemma copyu_coreA : forall s c r R M,
    is_mode s = COPY_ -> 0 <= is_length s <= 65535 -> RINV NI NO r -> CINV NI NO c ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icp_U) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_COPY (mkW (iset_mode s COPY) c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_COPY (mkW (iset_mode s COPY) c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL RI CI HMN HX HF HV C504 N4.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    destruct (icp_copyu M R FA S RNG F9 F7 H22' F25 FA0 ltac:(lia) DSF AmF AmS ZS C488
                ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh)
      as (R1 & Ms1 & Ufr).
    replace (BAD + -14) with COPY in Ms1 by (unfold COPY, BAD; reflexivity).
    pose proof (lmemA_upd_mode v (mkW s c (irset_next r n0)) _ COPY C HM ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX1 : LXA v (mkW (iset_mode s COPY) c r)).
    { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu);
        cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold COPY_, HEAD; discriminate
                 | unfold COPY_, BAD; discriminate | unfold InflCtx6.live_mode, COPY, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, COPY, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (C504' : cell s6a_segs (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 COPY)) (FA + 488) 8 (Z.shiftr (S + 108) 3)).
    { apply cell_write_other; [exact C504 | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                unfold mhd in *; lia]. }
    destruct (copy_coreA (iset_mode s COPY) c r R1 _ ltac:(destruct s; reflexivity)
                ltac:(destruct s; exact HL) RI CI (ex_intro _ n0 K1) HX1
                ltac:(unfold LFIXA; rewrite !Ufr by reflexivity; exact HF)
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Ufr by reflexivity; exact HV) C504' N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 COPY))) by mfw.
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r) (mkW (iset_mode s COPY) c r) M _ _ R' M' pc' HPOST);
        [split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
    - exact (res_frameN_chain v (mkW s c r) (mkW (iset_mode s COPY) c r) M _ _ M' HFR MFN).
  Qed.
End CpCall.

(** the arms, under __asan_memcpy's contract *)
Section Arms.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.

  Theorem copy_armA_L : arm_stmtA_LN COPY.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP.
    pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (InflArmLib6.arm_for ivar_16 (ca_flush v) COPY) with arm_COPY.
    pose proof HP as HP0. InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C504).
    rewrite <- icp_A_eq.
    exact (copy_coreA v C RNG FP AMEMCPY s c r R M Hm (CP.sinv_copy_length s PS (or_intror Hm)) RI CI
             (LMEMAN_of v _ _ HM) HX HF HV C504 N4).
  Qed.

  Theorem copy_armA_N : InflArmN6a.arm_stmtAN COPY.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN COPY copy_armA_L). Qed.
  (*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
  Theorem copy_armA : InflCtx6a.arm_stmtA COPY.
  Proof. exact (InflArmN6a.arm_stmtA_of_N COPY copy_armA_N). Qed.

  Theorem copyu_armA_L : arm_stmtA_LN COPY_.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP.
    pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (InflArmLib6.arm_for ivar_16 (ca_flush v) COPY_) with arm_COPY_.
    unfold arm_COPY_. rewrite abind_run, InflArmLib6.set_mode_eq.
    pose proof HP as HP0. InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C504).
    rewrite <- icp_U_eq.
    exact (copyu_coreA v C RNG FP AMEMCPY s c r R M Hm (CP.sinv_copy_length s PS (or_introl Hm)) RI CI
             (LMEMAN_of v _ _ HM) HX HF HV C504 N4).
  Qed.

  Theorem copyu_armA_N : InflArmN6a.arm_stmtAN COPY_.   (* HNE-2 A7: the N-form *)
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN COPY_ copyu_armA_L). Qed.
  (*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
  Theorem copyu_armA : InflCtx6a.arm_stmtA COPY_.
  Proof. exact (InflArmN6a.arm_stmtA_of_N COPY_ copyu_armA_N). Qed.
End Arms.
End FXG.
