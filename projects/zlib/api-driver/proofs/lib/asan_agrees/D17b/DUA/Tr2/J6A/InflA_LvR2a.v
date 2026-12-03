(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                                = the r2 ASan edition of         (     )                       
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 18});
                   none. No statement line changed;      speed, proof only: the AmF assert(s) run lia on the cleared context {Am_F or AmFr, Fa1} first. Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's check stores over the relation, the twin of           's
   lv_T2: after adler32 / crc32 returns A (a0) at lv2_RA, state->check := A and strm->adler := A, then lv2_K, with
   LMEMA for (iset_check s A, icset_adler c A): ia_lv3 (InflA_Lv3a) with lmemA_upd_check and lmemA_zw. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbRt6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a InflMemS6a InflA_Lv2a InflA_Lv3a InflA_En1a InflA_LvR0a InflA_LvR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma icset_adler_fieldsA : forall c m,
  ic_next_in (icset_adler c m) = ic_next_in c /\ ic_avail_in (icset_adler c m) = ic_avail_in c
  /\ ic_next_out (icset_adler c m) = ic_next_out c /\ ic_avail_out (icset_adler c m) = ic_avail_out c
  /\ ic_input (icset_adler c m) = ic_input c /\ ic_outbuf (icset_adler c m) = ic_outbuf c
  /\ ic_total_in (icset_adler c m) = ic_total_in c /\ ic_total_out (icset_adler c m) = ic_total_out c
  /\ ic_msg (icset_adler c m) = ic_msg c /\ ic_data_type (icset_adler c m) = ic_data_type c
  /\ ic_adler (icset_adler c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section LvR2.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** the check's two stores *)
  Lemma lv_T3A : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                        (M : word -> option byte) (A : Z),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    0 <= ir_left r < 2 ^ 31 -> 0 <= ir_out r < 2 ^ 31 ->
    getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 10 = zw A -> getr R 19 = zw (shadow_of (S + 40)) ->
    (* zlib 1.4 (                 ): left saved in s6 (x22) across the call; the return reloads t5 *)
    getr R 22 = zw (ir_left r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv2_RA) M s6a_rom) (mkst R' (zw lv2_K) (lv_memK M ZP S A) s6a_rom)
      /\ LMEMA v (mkW (iset_check s A) (icset_adler c A) r) (lv_memK M ZP S A)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw (ir_left r)
      /\ getr R' 11 = zw A /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof.
    intros RNG s c r R M A C FP HM Hput HA Hl Ho G9 G25 G10 G19 G26.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_outc _ _ _ HM) as C376. cbn [w_r] in C376.
    assert (Rf : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA 512) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia)
      | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv3 M R FA ZP S FK (ir_left r) (ir_out r) A RNG G9 G25 G10 G19 G26 ltac:(lia) ltac:(lia) ltac:(lia)
                CFK Hl Ho HA ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ ZS
                ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(rewrite <- shadow_of_div; fs Fsl)
                (la_map_Z _ _ _ HM) (la_map_S _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as (R' & MS & B10 & B7 & B29 & B11 & B30 & Fr).
    exists R'. split; [exact MS|].
    pose proof (lmemA_upd_check v (mkW s c r) M A C HM ltac:(cbn [w_r]; exact Hput)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    set (MK := wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) in K1.
    pose proof (icset_adler_fieldsA c A) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ K1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZ : izsA v (lv_memK M ZP S A) (icset_adler c A)).
    { unfold izsA, lv_memK. fold MK. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> lv_memK M ZP S A x = MK x).
    { intros x Hx. unfold lv_memK. fold MK. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia).
      reflexivity. }
    pose proof (lmemA_zw v (mkW (iset_check s A) c r) (icset_adler c A) MK (lv_memK M ZP S A) C K1 HO
                  ltac:(intros x Hx; unfold lv_memK; fold MK; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K2.
    cbn [wset_c w_s w_r] in K2.
    split; [exact K2|].
    split; [exact B10|]. split; [exact B7|]. split; [exact B29|]. split; [exact B11|]. split; [exact B30 | exact Fr].
  Qed.
End LvR2.
End FXG.
