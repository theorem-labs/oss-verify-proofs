(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR7a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave from its start to updatewindow's call or to the return
   block, over the relation:                   's twin. lv_tailA composes InflA_LvR6a.lv_preA (restore, totals, the
   check, data_type: pca_leave -> lv4_D) with lv_T5A (the updatewindow decision) and, on the skip path, lv_T6A (the
   return code): with the model's leave_need (needvA) true it ends at updatewindow's entry with the call's registers,
   else at lv6_E with s11 = retvA r. The memory is lv_preA's in both. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_Lv1a InflA_Lv4a InflA_Lv5a InflA_Lv6a InflA_LvR0a InflA_LvR1a InflA_LvR3a InflA_LvR4a InflA_LvR5a InflA_LvR6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the registers the skip path may change: lv_preA's and s11 *)
(* zlib 1.4 (                 ): lv_pre_frame, lv_T5A's skip [11; 13] and lv_T6A's [11; 12; 13; 23] *)
Definition lv_skip_frame : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section LvR7.
  Variable v : icvA.
  Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation FK := (ca_FK v).
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.

  (* r7: LMEMA's record carries the stale frame-496 next n0 (the loop leaves with LMEMAN), as lv_preA *)
  Lemma lv_tailA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (n0 rt : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c (irset_ret (irset_next r n0) rt)) M -> LREGA_leave v (mkW s c r) R -> ck_tabs_shz0 M ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI -> 0 <= ir_have r < 2 ^ 31 -> 0 <= ir_left r <= ir_out r ->
    ir_out r - ir_left r <= ir_put r -> ir_out r < 2 ^ 31 -> 0 <= ir_hold r < 2 ^ 64 -> 0 <= ir_bits r < 64 ->
    0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= is_total s < 2 ^ 64 ->
    0 <= is_wrap s < 8 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 -> 0 <= is_check s < 2 ^ 64 ->
    - 2 ^ 31 <= is_last s < 2 ^ 31 -> 0 <= is_mode s < 2 ^ 31 ->
    (forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c) i < 256) ->
    ir_have r <= NI -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 -> 0 <= is_wsize s < 2 ^ 31 ->
    exists M',
      LMEMA v (mkW (Infl6C.sL (Infl6B.sR s r) (Infl6B.cR c r) r) (cLA v (Infl6B.sR s r) (Infl6B.cR c r) r)
                   (irset_ret (irset_next r n0) rt)) M'
      /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M' /\ (forall x, M x <> None -> M' x <> None)
      /\ (needvA v s r = true ->
            exists R', mstepsF s6a_segs RNG (mkst R (zw pca_leave) M s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M' s6a_rom)
              (* zlib 1.4 (                 ): the call's ra is x1; s4 = out - left *)
              /\ getr R' 1 = zw lv5_RU /\ getr R' 10 = zw ZP /\ getr R' 11 = zw (P0 + ir_put r)
              /\ getr R' 12 = zw (ir_out r - ir_left r) /\ getr R' 19 = zw (ir_left r)
              /\ getr R' 16 = zw (S + 72) /\ getr R' 20 = zw (ir_out r - ir_left r) /\ getr R' 29 = zw (ir_left r)
              /\ (forall q, reg_in q lv_pre_frame = false -> getr R' q = getr R q))
      /\ (needvA v s r = false ->
            exists R', mstepsF s6a_segs RNG (mkst R (zw pca_leave) M s6a_rom) (mkst R' (zw lv6_E) M' s6a_rom)
              /\ getr R' 23 = zw (retvA v r) /\ getr R' 10 = zw FK
              /\ (forall q, reg_in q lv_skip_frame = false -> getr R' q = getr R q)).
  Proof.
    intros RNG s c r n0 rt R M C FP HM HR TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout Htot Hw Hfl Hck Hla Hmd Hob
      Hhv4 Hret Hws.
    pose proof HR as (LF & LV & H23). cbn [w_r] in H23.
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G25 & G24 & G1 & G30 & G28 & G3 & G4 & G10).
    destruct LV as (G26 & G27 & G20 & G19 & G29). cbn [w_r] in G26, G27, G20, G19, G29.
    destruct (lv_preA v ADLER CRC RNG s c r n0 rt R M C FP HM HR TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout Htot Hw
                Hfl Hck Hla Hmd Hob)
      as (R4 & M4 & MS4 & HM4 & B16 & B12 & B20 & B29 & B10 & Fr4 & AG4 & GR4).
    set (sl := Infl6C.sL (Infl6B.sR s r) (Infl6B.cR c r) r) in *.
    set (cl := cLA v (Infl6B.sR s r) (Infl6B.cR c r) r) in *.
    (* the check and the totals leave wsize, mode and next_out alone *)
    assert (Ens : needvA v sl r = needvA v s r).
    { unfold sl, Infl6C.sL. destruct (Infl6B.noupd (Infl6B.sR s r) r); reflexivity. }
    assert (Ews : is_wsize sl = is_wsize s /\ is_mode sl = is_mode s).
    { unfold sl, Infl6C.sL. destruct (Infl6B.noupd (Infl6B.sR s r) r); split; reflexivity. }
    assert (Eno : ic_next_out cl = ir_put r).
    { unfold cl, cLA. destruct (Infl6B.noupd (Infl6B.sR s r) r); reflexivity. }
    pose proof (lv_T5A v RNG sl cl (irset_ret (irset_next r n0) rt) R4 M4 C FP HM4 Hput Eno Hlo Hout ltac:(rewrite (proj1 Ews); lia)
                  ltac:(rewrite (proj2 Ews); lia) ltac:(rewrite (Fr4 9%bv eq_refl); exact G9)
                  ltac:(rewrite (Fr4 18%bv eq_refl); exact G18) ltac:(rewrite (Fr4 21%bv eq_refl); exact G21) B16
                  ltac:(rewrite B12, (proj2 Ews); reflexivity) B20 B29)
      as (TU & TS).
    exists M4. split; [exact HM4|]. split; [exact AG4|]. split; [exact GR4|]. split.
    - intros Hn1. rewrite <- Ens in Hn1. destruct (TU Hn1) as (R5 & MS5 & C1 & C10 & C11 & C12 & C19 & Fr5).
      exists R5. split; [eapply mstepsF_trans; [exact MS4 | exact MS5]|].
      split; [exact C1|]. split; [exact C10|]. split; [exact C11|]. split; [exact C12|]. split; [exact C19|].
      split; [rewrite (Fr5 16%bv eq_refl); exact B16|]. split; [rewrite (Fr5 20%bv eq_refl); exact B20|].
      split; [rewrite (Fr5 29%bv eq_refl); exact B29|].
      intros q Hq. rewrite (Fr5 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)). exact (Fr4 q Hq).
    - intros Hn0. rewrite <- Ens in Hn0. destruct (TS Hn0) as (R5 & MS5 & Fr5).
      destruct (lv_T6A v RNG sl cl (irset_next r n0) rt R5 M4 C FP HM4 Hlo Hout ltac:(cbn [irset_next ir_have]; lia) Hret
                  ltac:(rewrite (Fr5 9%bv eq_refl), (Fr4 9%bv eq_refl); exact G9)
                  ltac:(rewrite (Fr5 29%bv eq_refl); exact B29)
                  ltac:(rewrite (Fr5 27%bv eq_refl), (Fr4 27%bv eq_refl); exact G27)
                  ltac:(rewrite (Fr5 23%bv eq_refl), (Fr4 23%bv eq_refl); exact H23))
        as (R6 & MS6 & D23 & Fr6).
      exists R6. split; [eapply mstepsF_trans; [exact MS4|]; eapply mstepsF_trans; [exact MS5 | exact MS6]|].
      split; [exact D23|]. split; [rewrite (Fr6 10%bv eq_refl), (Fr5 10%bv eq_refl); exact B10|].
      intros q Hq. rewrite (Fr6 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Fr5 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      apply Fr4. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.
End LvR7.
End FXG.
