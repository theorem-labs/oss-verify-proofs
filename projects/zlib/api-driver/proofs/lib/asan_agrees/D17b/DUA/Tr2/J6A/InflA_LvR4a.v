(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                                = the r2 ASan edition of         (     )                       
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 17});
                   none. No statement line changed;      speed, proof only: the AmF assert(s) run lia on the cleared context {Am_F or AmFr, Fa1} first. Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's last leg over the relation, after updatewindow or its
   skip (the twins of J6U/Infl6B's lv_ret / lv_R0):
   - lv_T6A: from the skip point lv5_S to the return block lv6_E with s11 = the model's return code (retvA: Z_BUF_ERROR
     when nothing moved or the flush is Z_FINISH and ret is Z_OK, else ret); memory unchanged;
   - lv_T6okA: updatewindow returned 0 at lv5_RU: on to lv5_S, then as lv_T6A;
   - lv_T6fA: updatewindow returned nonzero: state->mode := MEM (LMEMA for iset_mode s MEM), s11 = Z_MEM_ERROR. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbRt6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a InflMemS6a InflA_Lv5a InflA_Lv6a InflA_En1a InflA_LvR0a InflA_LvR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section LvR4.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** J6U's retv over icvA (the input counts the 4-byte pad) *)
  Definition retvA (r : iregs) : Z :=
    if (((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
       && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

  (** the skip point to the return block *)
  Lemma lv_T6A : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (rtw : Z) (R : bvmap 5 word)
                        (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c (irset_ret r rtw)) M ->
    0 <= ir_left r <= ir_out r -> ir_out r < 2 ^ 31 -> 0 <= ir_have r <= NI -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 ->
    (* zlib 1.4 (                 ): out is read from frame 432, not from a register *)
    getr R 9 = zw FA -> getr R 29 = zw (ir_left r) -> getr R 27 = zw (ir_have r) ->
    getr R 23 = zw (ir_ret r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_S) M s6a_rom) (mkst R' (zw lv6_E) M s6a_rom)
      /\ getr R' 23 = zw (retvA r) /\ (forall q, reg_in q [11; 12; 13; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G30 G24 G27.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & _).
    pose proof (ia_sep_facts v C) as (_ & _ & _ & _ & _ & _ & Fa1 & Fa2 & Fa3 & Csp & _).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_outc _ _ _ HM) as C432. cbn [w_r ir_out irset_ret] in C432.
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (G27' : getr R 23 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact G27).
    assert (Ebuf : bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)
                   = ((((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
                      && (ir_ret r =? Z_OK))).
    { (* r8: have may pass NI - 4 (inflate_fast hands primed bytes back into the pad), so in_ wraps *)
      assert (EW : (wrap32 (NI - 4 - ir_have r) =? 0) = (NI - 4 - ir_have r =? 0)).
      { rewrite wrap32_mod.
        destruct (Z.eqb_spec ((NI - 4 - ir_have r) mod 2 ^ 32) 0) as [E|E];
          destruct (Z.eqb_spec (NI - 4 - ir_have r) 0) as [E'|E']; try reflexivity; exfalso;
          [apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity]. }
      unfold bufc, Z_FINISH, Z_OK. rewrite EW.
      destruct (Z.eqb_spec (NI - 4) (ir_have r)); destruct (Z.eqb_spec (NI - 4 - ir_have r) 0); try lia;
      destruct (Z.eqb_spec (ir_out r) (ir_left r)); destruct (Z.eqb_spec (ir_out r - ir_left r) 0); try lia;
      destruct (Z.eqb_spec (ir_ret r mod 2 ^ 64) 0) as [E|E]; destruct (Z.eqb_spec (ir_ret r) 0) as [E'|E'];
      try reflexivity; exfalso;
      first [ apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity ]. }
    destruct (bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)) eqn:B.
    - destruct (ia_lv6_buf M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G30 G24 G27' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) ltac:(fs Fsl) C432 Rf B) as (R' & MS & B27 & Fr).
      exists R'. split; [exact MS|]. split; [|exact Fr].
      rewrite B27. unfold retvA. rewrite <- Ebuf. reflexivity.
    - destruct (ia_lv6_keep M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G30 G24 G27' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) ltac:(fs Fsl) C432 Rf B) as (R' & MS & Fr).
      exists R'. split; [exact MS|]. split; [|intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
      rewrite (Fr 23%bv eq_refl). unfold retvA. rewrite <- Ebuf. exact G27.
  Qed.

  (** updatewindow returned 0: the skip point, then the return block *)
  Lemma lv_T6okA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (rtw : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c (irset_ret r rtw)) M ->
    0 <= ir_left r <= ir_out r -> ir_out r < 2 ^ 31 -> 0 <= ir_have r <= NI -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 ->
    getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 10 = zw 0 -> getr R 19 = zw (ir_left r) ->
    getr R 27 = zw (ir_have r) ->
    getr R 23 = zw (ir_ret r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom) (mkst R' (zw lv6_E) M s6a_rom)
      /\ getr R' 23 = zw (retvA r) /\ getr R' 10 = zw FK
      /\ (forall q, reg_in q [10; 11; 12; 13; 23; 29]%bv = false -> getr R' q = getr R q).
  Proof.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G25 G10 G19 G24 G27.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv6_ok M R FA S FK (ir_left r) 0 RNG G9 G25 G10 G19 ltac:(lia) ltac:(lia) CFK ltac:(lia)
                ltac:(lia) ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                ltac:(rewrite <- shadow_of_div; fs Fsl) (la_map_S _ _ _ HM) Rf Rs Rsh
                eq_refl) as (R1 & MS1 & B10 & B30 & Fr1).
    destruct (lv_T6A RNG s c r rtw R1 M C FP HM Hlo Hout Hhv Hret ltac:(rewrite (Fr1 9%bv eq_refl); exact G9)
                B30 ltac:(rewrite (Fr1 27%bv eq_refl); exact G24)
                ltac:(rewrite (Fr1 23%bv eq_refl); exact G27)) as (R2 & MS2 & B27 & Fr2).
    exists R2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact B27|]. split; [rewrite (Fr2 10%bv eq_refl); exact B10|].
    intros q Hq. rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
    apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

  (** updatewindow returned nonzero: state->mode := MEM, Z_MEM_ERROR *)
  Lemma lv_T6fA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                         (M : word -> option byte) (rv : Z),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> 0 <= ir_left r < 2 ^ 31 ->
    0 <= rv < 2 ^ 64 -> rv <> 0 ->
    getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 10 = zw rv -> getr R 19 = zw (ir_left r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom)
                       (mkst R' (zw lv6_E) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM)) s6a_rom)
      /\ LMEMA v (mkW (iset_mode s MEM) c r) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))
      /\ getr R' 23 = zw Z_MEM_ERROR /\ getr R' 10 = zw FK
      /\ (forall q, reg_in q [10; 11; 12; 13; 23; 29]%bv = false -> getr R' q = getr R q).
  Proof.
    intros RNG s c r R M rv C FP HM Hput Hl Hrv Hrv0 G9 G25 G10 G19.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv6_fail M R FA S FK (ir_left r) rv RNG G9 G25 G10 G19 ltac:(lia) ltac:(lia) CFK Hl Hrv
                ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                ltac:(rewrite <- shadow_of_div; fs Fsl) (la_map_S _ _ _ HM) Rf Rs Rsh Hrv0)
      as (R' & MS & B27 & B10 & Fr).
    exists R'. split; [exact MS|].
    split; [exact (lmemA_upd_mode v (mkW s c r) M MEM C HM ltac:(cbn [w_r]; exact Hput))|].
    split; [rewrite B27; reflexivity|]. split; [exact B10 | exact Fr].
  Qed.
End LvR4.
End FXG.
