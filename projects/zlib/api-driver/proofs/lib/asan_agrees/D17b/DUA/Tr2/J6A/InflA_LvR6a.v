(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave up to the updatewindow decision over the relation, the first
   part of                   's twin: lv_preA composes lv_T1A (RESTORE, totals), lv_T2A_adl / lv_T2A_crc (the check)
   and lv_T4A (data_type), from pca_leave to lv4_D, with LMEMA for the model's state after the leave's stores
   (J6U's sL over sR / cR) and cLA (J6U's cL with cTA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_Lv1a InflA_Lv2a InflA_Lv4a InflA_LvR0a InflA_LvR1a InflA_LvR3a InflA_LvR5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* ckA over sT's state is ckA over the state before it only through UPDATE_CHECK_bytes' flags test *)
#[local] Transparent UPDATE_CHECK_bytes.

(* the shadow of an image range lies below HighMem and below HighMem's shadow *)
Lemma sh_img_below : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
  shadow_of P + Z.of_nat (nshz P len) <= HIGHMEM_LO /\ shadow_of P + Z.of_nat (nshz P len) <= shadow_of HIGHMEM_LO.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB, HIGHMEM_LO.
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the crc tables' shadow is kept by a change to client memory and to the callees' stack's shadow *)
Lemma ck_tabs_agree : forall (M M' : word -> option byte) (F : franges) (ZP S CSP : Z),
  amem_rng ZP 112 -> amem_rng S 7176 -> HIGHMEM_LO <= CSP - IA_CSTK ->
  (forall x, in_franges F x -> in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x) ->
  agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
Proof.
  intros M M' F ZP S CSP AmZ AmS CHi HF HA (T1 & T2 & T3).
  assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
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
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
Qed.

Section LvR6.
  Variable v : icvA.
  Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.

  (** J6U's cL with cTA *)
  Definition cLA (s : inflate_state) (c : icall) (r : iregs) : icall :=
    icset_data_type (if Infl6B.noupd s r then cTA v c r else icset_adler (cTA v c r) (Infl6C.ckA s c r))
                    (Infl6B.dtv (Infl6C.sL s c r)).

  (* zlib 1.4 (                 ): lv_T1A's [11; 12; 13; 14; 15; 20], lv2_frameA and lv_T4A's [11 .. 16] *)
  Definition lv_pre_frame : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 28; 29; 30; 31]%bv.

  Local Ltac frw Fr := first [exact Fr | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].

  (* r7: LMEMA's record carries the stale frame-496 next n0 (the loop leaves with LMEMAN), as lv_T1A *)
  Lemma lv_preA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (n0 rt : Z) (R : bvmap 5 word)
                         (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c (irset_ret (irset_next r n0) rt)) M -> LREGA_leave v (mkW s c r) R -> ck_tabs_shz0 M ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI -> 0 <= ir_have r < 2 ^ 31 -> 0 <= ir_left r <= ir_out r ->
    ir_out r - ir_left r <= ir_put r -> ir_out r < 2 ^ 31 -> 0 <= ir_hold r < 2 ^ 64 -> 0 <= ir_bits r < 64 ->
    0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= is_total s < 2 ^ 64 ->
    0 <= is_wrap s < 8 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 -> 0 <= is_check s < 2 ^ 64 ->
    - 2 ^ 31 <= is_last s < 2 ^ 31 -> 0 <= is_mode s < 2 ^ 31 ->
    (forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c) i < 256) ->
    exists R4 M4,
      mstepsF s6a_segs RNG (mkst R (zw pca_leave) M s6a_rom) (mkst R4 (zw lv4_D) M4 s6a_rom)
      /\ LMEMA v (mkW (Infl6C.sL (Infl6B.sR s r) (Infl6B.cR c r) r) (cLA (Infl6B.sR s r) (Infl6B.cR c r) r)
                      (irset_ret (irset_next r n0) rt)) M4
      (* zlib 1.4 (                 ): s4 = out - left from lv_T1A on; no register holds out *)
      /\ getr R4 16 = zw (S + 72) /\ getr R4 12 = zw (is_mode s) /\ getr R4 20 = zw (ir_out r - ir_left r)
      /\ getr R4 29 = zw (ir_left r) /\ getr R4 10 = zw FK
      /\ (forall q, reg_in q lv_pre_frame = false -> getr R4 q = getr R q)
      /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M4 /\ (forall x, M x <> None -> M4 x <> None).
  Proof.
    intros RNG s c r n0 rt R M C FP HM HR TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout Htot Hw Hfl Hck Hla Hmd Hob.
    pose proof HR as (LF & LV & H23).
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G25 & G24 & G1 & G30 & G28 & G3 & G4 & G10).
    destruct LV as (G26 & G27 & G20 & G19 & G29). cbn [w_r] in G26, G27, G20, G19, G29.
    destruct (lv_T1A v RNG s c r n0 rt R M C FP HM HR Hput Hnx Hhv Hlo Hout Hhd Hbt Htin Htout Htot)
      as (R1 & M1 & MS1 & HM1 & B14 & B20 & B11 & Fr1 & AG1 & GR1).
    set (s1 := Infl6B.sR s r) in *. set (c1 := Infl6B.cR c r) in *.
    set (s2 := Infl6B.sT s1 r) in *. set (c2 := cTA v c1 r) in *.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CShi v C) as CHi.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    assert (Sub : forall x, in_franges [(ZP, 112); (S, 7176)] x ->
                            in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x).
    { intros x Hx. unfold stk_out. cbn [app in_franges] in Hx |- *. right; right; exact Hx. }
    assert (TABS1 : ck_tabs_shz0 M1) by exact (ck_tabs_agree M M1 _ ZP S CSP Am_Z Am_S CHi Sub AG1 TABS).
    (* the check: lv_T2A_adl unless the check is computed by crc32 *)
    assert (H2 : exists R2 M2,
        mstepsF s6a_segs RNG (mkst R1 (zw lv1_A) M1 s6a_rom) (mkst R2 (zw lv2_K) M2 s6a_rom)
        /\ LMEMA v (mkW (if Infl6B.noupd s2 r then s2 else iset_check s2 (Infl6C.ckA s2 c2 r))
                         (if Infl6B.noupd s2 r then c2 else icset_adler c2 (Infl6C.ckA s2 c2 r)) (irset_ret (irset_next r n0) rt)) M2
        /\ getr R2 1 = zw (S + 8) /\ getr R2 10 = zw FK /\ getr R2 29 = zw (ir_left r)
        /\ getr R2 30 = zw (shadow_of (S + 8))
        /\ (forall q, reg_in q lv2_frameA = false -> getr R2 q = getr R1 q)
        /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M1 M2 /\ (forall x, M1 x <> None -> M2 x <> None)).
    { (* cTA and cR leave the output buffer alone *)
      assert (Hob2 : forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c2) i < 256) by exact Hob.
      assert (G29' : getr R1 29 = zw (ir_left r)) by (rewrite (Fr1 29%bv eq_refl); exact G29).
      assert (G1' : getr R1 1 = zw (S + 8)) by (rewrite (Fr1 1%bv eq_refl); exact G1).
      assert (G9' : getr R1 9 = zw FA) by (rewrite (Fr1 9%bv eq_refl); exact G9).
      assert (G21' : getr R1 21 = zw SHB) by (rewrite (Fr1 21%bv eq_refl); exact G21).
      assert (G28' : getr R1 28 = zw (S + 28)) by (rewrite (Fr1 28%bv eq_refl); exact G28).
      assert (G2' : getr R1 2 = zw CSP) by (rewrite (Fr1 2%bv eq_refl); exact G2).
      assert (G10' : getr R1 10 = zw FK) by (rewrite (Fr1 10%bv eq_refl); exact G10).
      assert (G30' : getr R1 30 = zw (shadow_of (S + 8))) by (rewrite (Fr1 30%bv eq_refl); exact G30).
      (* split on noupd without rewriting the goal, so lv_T2A_adl's post fits it as it stands *)
      assert (NUc : Infl6B.noupd s2 r = true \/ Infl6B.noupd s2 r = false)
        by (destruct (Infl6B.noupd s2 r); [left | right]; reflexivity).
      destruct NUc as [NU2|NU2].
      - exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret (irset_next r n0) rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw
                 ltac:(intros E; change (Infl6B.noupd s2 r = false) in E; rewrite NU2 in E; discriminate E)
                 Hck Hob2 G9' G21' B14 G28' G29' B20 B11 G2' G1' G10' G30').
      - destruct (Z.eq_dec (is_flags s) 0) as [F0|Fn].
        + exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret (irset_next r n0) rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw (fun _ => F0) Hck Hob2
                   G9' G21' B14 G28' G29' B20 B11 G2' G1' G10' G30').
        + assert (W4 : Z.land (is_wrap s2) 4 <> 0 /\ ir_out r <> ir_left r).
          { unfold Infl6B.noupd in NU2. apply orb_false_iff in NU2. destruct NU2 as (N1 & N2).
            apply Z.eqb_neq in N1. apply Z.eqb_neq in N2. split; [exact N2 | lia]. }
          rewrite NU2.
          exact (lv_T2A_crc v CRC RNG s2 c2 (irset_ret (irset_next r n0) rt) R1 M1 C FP HM1 TABS1 Hput Hlo Hn Hout Hw Fn Hfl Hck
                   (proj1 W4) (proj2 W4) Hob2 G9' G21' B14 G28' G29' B20 B11 G2'). }
    destruct H2 as (R2 & M2 & MS2 & HM2 & D1 & D10 & D29 & D30 & Fr2 & AG2 & GR2).
    (* the post-check state is J6U's sL over (s1, c1), definitionally once the noupd case is fixed *)
    assert (Es : (if Infl6B.noupd s2 r then s2 else iset_check s2 (Infl6C.ckA s2 c2 r)) = Infl6C.sL s1 c1 r)
      by (unfold Infl6C.sL; reflexivity).
    assert (Ec : icset_data_type (if Infl6B.noupd s2 r then c2 else icset_adler c2 (Infl6C.ckA s2 c2 r))
                                 (Infl6B.dtv (Infl6C.sL s1 c1 r)) = cLA s1 c1 r)
      by (unfold cLA; reflexivity).
    rewrite Es in HM2.
    assert (Ebm : is_bits (Infl6C.sL s1 c1 r) = ir_bits r /\ is_last (Infl6C.sL s1 c1 r) = is_last s
                  /\ is_mode (Infl6C.sL s1 c1 r) = is_mode s).
    { unfold Infl6C.sL. destruct (Infl6B.noupd s1 r); (split; [|split]); reflexivity. }
    destruct Ebm as (Eb & El & Em).
    destruct (lv_T4A v RNG (Infl6C.sL s1 c1 r) _ (irset_ret (irset_next r n0) rt) R2 M2 C FP HM2 Hput ltac:(rewrite Eb; lia)
                ltac:(rewrite El; lia) ltac:(rewrite Em; lia)
                ltac:(rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9)
                ltac:(rewrite (Fr2 18%bv eq_refl), (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G21) D30 D1)
      as (R4 & bs & MS4 & Ebs & HM4 & B16 & B12 & Fr4).
    rewrite Ec in HM4.
    exists R4, (wbytes M2 (zw (ZP + 88)) bs).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS4]|].
    split; [exact HM4|].
    split; [exact B16|]. split; [rewrite B12, Em; reflexivity|].
    split; [rewrite (Fr4 20%bv eq_refl), (Fr2 20%bv eq_refl); exact B20|].
    split; [rewrite (Fr4 29%bv eq_refl); exact D29|].
    split; [rewrite (Fr4 10%bv eq_refl); exact D10|].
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
