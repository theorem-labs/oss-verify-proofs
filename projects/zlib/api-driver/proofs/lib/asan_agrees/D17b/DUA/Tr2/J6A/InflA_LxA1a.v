(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: lenext_armA *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (3 next, 0 index) *)
(*                    driver (unpadded) world, second mechanical pass: 4 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (8) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LxA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): LENEXT on the walk relation, the twin of
   J6U/InflA_Lenext3's lenext_body / lenext_ztail / arm_LENEXT_sim, over InflA_Lx1a's walks and J6U's model kit
   (lx_s / lx_r, arm_LENEXT_run / _zero / _leave, dist_facts_lx / _lz):
   - lx_finA: from the body (+0x1c98, NEEDBITS done): length / back / was / mode stored (lmemA_upd_length / _back /
     _was / _mode), then InflA_DiA4a.dist_coreA (LMEMAN: frame 496 is stale there);
   - lx_nzA: from +0x604 (a3 = extra <> 0): NEEDBITS(extra) with at most two bytes (ilx_step_h / ilx_step_e) or its
     leave (ilx_dry), then lx_finA;
   - lx_ztailA: from +0x3428 (extra = 0): was / mode stored, then dist_coreA;
   - lenext_nzA_ok / lenext_ztailA_ok: InflA_LenXa's two statements (LEN's slow path hands over there);
   - lenext_armA_L / lenext_armA_N: the arm, ilx_entry then lx_nzA or lx_ztailA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Distext3 InflA_Dist3
  InflA_Lenext3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LenS5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DiA4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lx1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.
Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.
Module LX := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Lenext3.InflA_Lenext2.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
(* a cell no store of a chain into the state block touches *)
(*                speed edit (proof only): the last side goal tries the hidden mhd facts oldest first, then plain
   lia (was: lia first, then newest first); the same attempts in another order *)
Local Ltac cwo :=
  lazymatch goal with
  | |- cell _ (wbytes _ _ _) _ _ _ =>
      apply cell_write_other; [cwo | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                              | rewrite length_Z_to_le_bytes;
                                first [ match reverse goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end | lia ] ]
  | |- cell _ _ _ _ _ => assumption
  end.
(* LX's side conditions for a step from LENEXT into DIST *)
Local Ltac lx_side Xret Xmsg :=
  first [ reflexivity | exact Xret | exact Xmsg | unfold LENEXT, HEAD; discriminate
        | unfold LENEXT, BAD; discriminate | unfold InflCtx6.live_mode, DIST, SYNC; discriminate ].

Section LxA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** from the body (NEEDBITS(extra) done, the C locals r1 in a4 / a2 / a5 / s10) into DIST *)
  Lemma lx_finA : forall s c r1 R M,
    is_mode s = LENEXT -> LX.lenext_facts (iaU v) s c -> RINV NI NO r1 -> is_extra s <> 0 ->
    is_extra s <= ir_bits r1 ->
    LMEMAN v (mkW s c r1) M -> LXA v (mkW s c r1) -> LFIXA v R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    getr R 14 = zw (I0 + ir_next r1) -> getr R 12 = zw (ir_have r1) -> getr R 15 = zw (ir_bits r1) ->
    getr R 13 = zw (is_extra s) -> getr R 20 = zw (ir_hold r1) -> getr R 5 = zw (S + 7164) ->
    getr R 29 = zw (ir_left r1) ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ilx_B) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r1) M (arm_DIST ivar_16 (mkW (LX.lx_s s r1) c (LX.lx_r s r1))) R' M' pc'
      /\ res_frameN v (mkW s c r1) M (arm_DIST ivar_16 (mkW (LX.lx_s s r1) c (LX.lx_r s r1))) M'.
  Proof using C FP.
    intros s c r1 R M Hm HD RI E0 Hbx HMN HX HF C504 G14 G12 G15 G13 G26 G5 G30 N4.
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (InflCtx6.cv_NI (iaU v)) with NI in CI. change (InflCtx6.cv_NO (iaU v)) with NO in CI.
    rewrite Z.shiftl_1_l in Hle.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r1 n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    pose proof CI as CI0. InflArmLib6.open_cinv CI0.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ is_extra s) ltac:(lia)) as Hv1.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
    assert (CBK' : cell s6a_segs M (S + 7164) 4 (is_back s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia.
      }
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (C64 : cell s6a_segs M (FA + 64) 8 (S + 7168)) by fsl FS.
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _ & Xbk & _).
    assert (Hbk : 0 <= is_back s <= 64) by (destruct Xbk as [XL _]; exact (XL Hm)).
    destruct (ilx_body M R FA S (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_hold r1) (is_extra s) (is_length s)
                (is_back s mod 2 ^ 32) RNG G14 G12 G15 G13 G26 G5 F28 F7 H22' F9 F25 FA0 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hbm ltac:(lia) ltac:(lia) DSF AmF AmS ZS C64 C488 C504 CL CBK'
                ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                Rf Rs Rsh)
      as (R2 & Ms2 & T26 & T19 & T21 & T24 & Tfr).
    (* the stores on the model's side *)
    set (L1 := LX.lx_len s r1).
    set (x2 := swrap32 (is_back s + is_extra s)).
    pose proof (lmemA_upd_length v (mkW s c (irset_next r1 n0)) M L1 C HM ltac:(cbn [w_r ir_put irset_next]; lia)) as
      K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_back v (mkW (iset_length s L1) c (irset_next r1 n0)) _ x2 C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_was v (mkW (iset_back (iset_length s L1) x2) c (irset_next r1 n0)) _ L1 C K2
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    pose proof (lmemA_upd_mode v (mkW (iset_was (iset_back (iset_length s L1) x2) L1) c (irset_next r1 n0)) _ DIST C K3
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K4.
    cbn [wset_s w_s w_c w_r] in K4.
    set (M4 := wbytes (wbytes (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L1)) (zw (S + 7164)) (Z_to_le_bytes 4
      x2))
                              (zw (S + 7168)) (Z_to_le_bytes 4 L1))
                      (zw (S + 8)) (Z_to_le_bytes 4 DIST)) in K4.
    assert (EM : lx_body_mem M S (ir_hold r1) (is_extra s) (is_length s) (is_back s mod 2 ^ 32) = M4).
    { unfold lx_body_mem, M4, L1, x2, LX.lx_len. rewrite InflArmLib6.szwrap32_of_mod32 by lia.
      rewrite (DX.le4_swrap32 (is_back s + is_extra s)). replace (BAD + -7) with DIST by (unfold DIST, BAD;
        reflexivity).
      reflexivity. }
    rewrite EM in Ms2. rewrite ilx_D_eq in Ms2.
    assert (Es4 : LX.lx_s s r1 = iset_mode (iset_was (iset_back (iset_length s L1) x2) L1) DIST) by reflexivity.
    assert (HMN4 : LMEMAN v (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) M4).
    { exists n0. rewrite Es4.
      exact (lmemA_rset v (mkW (iset_mode (iset_was (iset_back (iset_length s L1) x2) L1) DIST) c (irset_next r1 n0))
               (irset_next (LX.lx_r s r1) n0) M4 K4 eq_refl eq_refl eq_refl eq_refl). }
    assert (HX4 : LXA v (mkW (LX.lx_s s r1) c (LX.lx_r s r1))).
    { apply LXA_U. rewrite Es4.
      apply (InflArmLib6.LX_step0 (iaU v) s c r1 _ c (LX.lx_r s r1) HXu);
        cbn [is_mode iset_mode iset_was iset_back iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret
             LX.lx_r irset_bits irset_hold];
        try reflexivity; rewrite ?Hm.
      all: first [ lx_side Xret Xmsg
                 | unfold InflCtx6.bk_ok, x2; rewrite DF.swrap32_smallv by lia; unfold LENEXT, DIST;
                   split; intros Hc; [discriminate Hc | lia] ]. }
    assert (HF4 : LFIXA v R2) by (unfold LFIXA; rewrite !Tfr by reflexivity; exact HF).
    assert (HV4 : LVARSA v (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) R2).
    { unfold LVARSA. cbn [w_r LX.lx_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
      split; [exact T21|]. split; [exact T24|]. split; [exact T26|]. split; [exact T19|].
      rewrite Tfr by reflexivity. exact G30. }
    assert (C504' : cell s6a_segs M4 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M4; cwo).
    pose proof (InflArmLib6.hold_drop (ir_hold r1) (ir_bits r1) (is_extra s) ltac:(lia) Rhold) as HDr.
    assert (RI4 : RINV NI NO (LX.lx_r s r1)).
    { unfold RINV. cbn [LX.lx_r ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
      repeat split; lia. }
    assert (HD4 : DF.dist_facts (iaU v) (LX.lx_s s r1) c).
    { unfold LX.lx_s. apply LX.dist_facts_lx; [exact HDD|]. unfold LX.lx_len. lia. }
    destruct (dist_coreA v C RNG FP (LX.lx_s s r1) c (LX.lx_r s r1) R2 M4 ltac:(rewrite Es4; reflexivity) HD4 RI4 HMN4
                HX4 HF4 HV4 C504' ltac:(try unfold LX.lx_r; InflArmN6a.a7nb))
      as (R' & M' & pc' & Ms3 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) M M4).
    { subst M4.
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _
               (wbytes (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))
                       (zw (S + 7168)) (Z_to_le_bytes 4 L1))); [|mfw].
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _
               (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))); [|mfw].
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _ (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L1))); mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms2 | exact Ms3]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r1) (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) M M4 _ R' M' pc' HPOST);
        [cbn [w_s]; rewrite Es4; split; [reflexivity | split; reflexivity] |].
      cbn [w_r LX.lx_r ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - apply (res_frameN_chain v (mkW s c r1) (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) M M4 _ M' HFR).
      cbn [w_r LX.lx_r ir_put irset_bits irset_hold]. exact MFN.
  Qed.

  (** extra <> 0: from NEEDBITS (+0x604), a3 = extra, t0 = &back, the C locals in s5 / s8 / s10 / s3 *)
  Lemma lx_nzA : forall s c r R M,
    is_mode s = LENEXT -> LX.lenext_facts (iaU v) s c -> RINV NI NO r -> is_extra s <> 0 ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> getr R 5 = zw (S + 7164) -> getr R 13 = zw (is_extra s) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ilx_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HD RI E0 HMN HX HF HV C504 G5 G13 N4.
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (InflCtx6.cv_NI (iaU v)) with NI in CI. change (InflCtx6.cv_NO (iaU v)) with NO in CI.
    rewrite Z.shiftl_1_l in Hle.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. pose proof CI as CI0.
    InflArmLib6.open_rinv RI0. InflArmLib6.open_cinv CI0.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (I47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    assert (Hex1 : 1 <= is_extra s <= 15) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
    - (* enough bits: the body *)
      assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r))
        by (unfold NEEDBITS; apply needbits_k_done; cbn [w_r]; exact GE).
      iv16; rewrite (LX.arm_LENEXT_run s c r c r ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rhold).
      destruct (ilx_skip M R (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG G13 V19 V21 V24 ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) GE)
        as (R1 & Ms1 & K14 & K12 & K15 & Kfr).
      destruct (lx_finA s c r R1 M Hm HD RI E0 GE HMN HX ltac:(unfold LFIXA; rewrite !Kfr by reflexivity; exact HF)
                  C504 K14 K12 K15 ltac:(rewrite Kfr by reflexivity; exact G13)
                  ltac:(rewrite Kfr by reflexivity; exact V26) ltac:(rewrite Kfr by reflexivity; exact G5)
                  ltac:(rewrite Kfr by reflexivity; exact V30) ltac:(InflArmN6a.a7nb))
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
    - (* the pull loop *)
      destruct (ilx_head M R (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG G13 V19 V21 V24 ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R1 & Ms1 & H11 & H16 & H15 & H12 & Hfr1).
      assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
      { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
        change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
      assert (C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
        by (rewrite <- shadow_of_div; fsl FS).
      assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
      pose proof (ia_fpZ v RNG FP) as Rz'. pose proof (ia_fpZs v RNG FP C) as Rzs'.
      assert (G13' : getr R1 13 = zw (is_extra s)) by (rewrite Hfr1 by reflexivity; exact G13).
      assert (G26' : getr R1 20 = zw (ir_hold r)) by (rewrite Hfr1 by reflexivity; exact V26).
      assert (G25' : getr R1 21 = zw 2147450880) by (rewrite Hfr1 by reflexivity; exact F25).
      destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
      + (* nothing to pull: the leave *)
        assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r))
          by (unfold NEEDBITS; exact (nb_leave 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia) H0)).
        iv16; rewrite (LX.arm_LENEXT_leave s c r _ E0 HN).
        destruct (ilx_dry M R1 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG
                    ltac:(rewrite H12, H0; reflexivity) ltac:(rewrite Hfr1 by reflexivity; exact F9)
                    ltac:(rewrite Hfr1 by reflexivity; exact V19) ltac:(rewrite Hfr1 by reflexivity; exact V21)
                    ltac:(rewrite Hfr1 by reflexivity; exact V24) G25' FA0 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(lia) Hret AmF AmZ ZZ C296 C368 Rf Rz' Rzs')
          as (R2 & Ms2 & D19 & D21 & D24 & D27 & Dfr).
        destruct (de_leaveA v s c r r R2 M HMN HX
                    ltac:(apply LFIXLA_of; unfold LFIXA; rewrite !Dfr, !Hfr1 by reflexivity; exact HF)
                    ltac:(unfold LVARSA; cbn [w_r];
                          split; [rewrite D21, H0, Z.add_0_r; reflexivity|];
                          split; [rewrite D24, H0; reflexivity|];
                          split; [rewrite Dfr, Hfr1 by reflexivity; exact V26|];
                          split; [rewrite D19, H0, Z.mul_0_r, Z.add_0_r; reflexivity|];
                          rewrite Dfr, Hfr1 by reflexivity; exact V30)
                    D27 eq_refl)
          as (HPOST & HFR).
        exists R2, M, pca_leave. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact
          HFR]].
      + (* the first byte *)
        pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
        pose proof (la_in _ _ _ HM (ir_next r) ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
        replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cb0 by lia.
        assert (RG : RGA v (mkW s c r)).
        { unfold RGA. cbv zeta. cbn [w_r w_c].
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Cinb))))))); lia. }
        destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
          as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
        cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
        set (r1 := w_r (pull1 (mkW s c r))) in *.
        assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
        rewrite Ep in RG1.
        assert (RI1 : RINV NI NO r1) by (exact (rinv_pull1 v (mkW s c r) RI ltac:(rewrite Ep; exact RG1))).
        assert (HMN1 : LMEMAN v (mkW s c r1) M) by (exact (lmemAN_rset v s c r r1 M HMN eq_refl eq_refl eq_refl)).
        assert (HX1 : LXA v (mkW s c r1)) by (exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)).
        destruct (Z_lt_le_dec (ir_bits r + 8) (is_extra s)) as [B8|B8].
        * (* back to the head *)
          destruct (ilx_step_h M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                      (arr_get (ic_input c) (ir_next r)) I0 NI RNG H11 H16 H15 H12 G13' G26' G25' Rhold
                      ltac:(lia) ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(assert (H4' : 0 < NI) by lia; clear - Am_I H4'; unfold amem_rng in *; lia) Zi Cb0
                      (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) B8)
            as (R2 & Ms2 & S11 & S16 & S14 & S15 & S12 & S26 & Sfr).
          destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
          -- (* then nothing to pull: the leave *)
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r1)).
             { unfold NEEDBITS.
               rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                          ltac:(cbn [w_r]; lia)), Ep.
               exact (nb_leave 6 (is_extra s) (mkW s c r1) ltac:(cbn [w_r]; lia) H1). }
             iv16; rewrite (LX.arm_LENEXT_leave s c r _ E0 HN).
             destruct (ilx_dry M R2 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG
                         ltac:(rewrite S12; f_equal; lia)
                         ltac:(rewrite Sfr, Hfr1 by reflexivity; exact F9)
                         ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V19)
                         ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V21)
                         ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V24)
                         ltac:(rewrite Sfr by reflexivity; exact G25') FA0 ltac:(lia) ltac:(lia) ltac:(lia)
                         ltac:(lia) Hret AmF AmZ ZZ C296 C368 Rf Rz' Rzs')
               as (R3 & Ms3 & D19 & D21 & D24 & D27 & Dfr).
             destruct (de_leaveA v s c r r1 R3 M HMN1 HX1
                         ltac:(apply LFIXLA_of; unfold LFIXA; rewrite !Dfr, !Sfr, !Hfr1 by reflexivity; exact HF)
                         ltac:(unfold LVARSA; cbn [w_r];
                               split; [rewrite D21, Enext; f_equal; lia|];
                               split; [rewrite D24, H1; reflexivity|];
                               split; [rewrite Dfr, S26, Ehold by reflexivity; reflexivity|];
                               split; [rewrite D19, Ebits; f_equal; lia|];
                               rewrite Dfr, Sfr, Hfr1 by reflexivity; exact V30)
                         D27 eq_refl)
               as (HPOST & HFR).
             exists R3, M, pca_leave.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
             split; [exact HPOST | exact HFR].
          -- (* the second byte, then the body *)
             pose proof (la_in _ _ _ HM (ir_next r + 1) ltac:(lia)) as Cb1. cbn [w_c] in Cb1.
             replace (I0 + 1 * (ir_next r + 1)) with (I0 + ir_next r1) in Cb1 by lia.
             rewrite <- Enext in Cb1.
             destruct (RGA_pull1 v C (mkW s c r1) RG1 ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
               as (RG2 & Ehold2 & Ebits2 & Ehave2 & Enext2 & Hbyte2).
             cbn [w_r w_c] in Ehold2, Ebits2, Ehave2, Enext2, Hbyte2.
             set (r2 := w_r (pull1 (mkW s c r1))) in *.
             assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
             rewrite Ep2 in RG2.
             destruct (ilx_step_e M R2 (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (is_extra s)
                         (arr_get (ic_input c) (ir_next r1)) I0 NI RNG
                         ltac:(rewrite S11, Enext; f_equal; lia) ltac:(rewrite S16, Enext; f_equal; lia)
                         ltac:(rewrite S15, Ebits; reflexivity) ltac:(rewrite S12, Ehave; reflexivity)
                         ltac:(rewrite Sfr by reflexivity; exact G13') ltac:(rewrite S26, Ehold; reflexivity)
                         ltac:(rewrite Sfr by reflexivity; exact G25')
                         ltac:(pose proof RG1 as (_ & _ & _ & _ & Q & _); exact Q)
                         ltac:(lia) ltac:(lia) ltac:(lia) Hbyte2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                         ltac:(assert (H4' : 0 < NI) by lia; clear - Am_I H4'; unfold amem_rng in *; lia) Zi
                         Cb1 (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) ltac:(lia))
               as (R3 & Ms3 & T11 & T16 & T14 & T15 & T12 & T26 & Tfr).
             assert (RI2 : RINV NI NO r2) by (exact (rinv_pull1 v (mkW s c r1) RI1 ltac:(rewrite Ep2; exact RG2))).
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r2)).
             { unfold NEEDBITS.
               rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                          ltac:(cbn [w_r]; lia)), Ep.
               rewrite <- Ep2.
               apply (nb_pull 6 (is_extra s) (mkW s c r1)); cbn [w_r];
                 [lia | exact H1 | rewrite Ep2; cbn [w_r]; lia]. }
             pose proof RG2 as (_ & _ & _ & Rb2 & Rh2 & _). cbn [w_r] in Rb2, Rh2.
             iv16; rewrite (LX.arm_LENEXT_run s c r c r2 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rh2).
             (*                speed edit: the last argument by cbn + lia in place of InflArmN6a.a7nb (its goal is
                `0 <= ir_next _`; a7nb took 5.4-6.5 s u) *)
             (*     (         ): lx_finA applied in stages, the same arguments in the same order (was 4.3 s) *)
             pose proof (lx_finA s c r2 R3 M Hm HD RI2 E0 ltac:(lia)
                         (lmemAN_rset v s c r r2 M HMN eq_refl eq_refl eq_refl)
                         (LXA_rset v (mkW s c r) r2 HX eq_refl eq_refl eq_refl eq_refl)) as LXF.
             specialize (LXF ltac:(unfold LFIXA; rewrite !Tfr, !Sfr, !Hfr1 by reflexivity; exact HF) C504
                         ltac:(rewrite T14, Enext2; f_equal; lia) ltac:(rewrite T12, Ehave2; reflexivity)
                         ltac:(rewrite T15, Ebits2; reflexivity)).
             specialize (LXF ltac:(rewrite Tfr, Sfr by reflexivity; exact G13') ltac:(rewrite T26, Ehold2; reflexivity)
                         ltac:(rewrite Tfr, Sfr, Hfr1 by reflexivity; exact G5)
                         ltac:(rewrite Tfr, Sfr, Hfr1 by reflexivity; exact V30)).
             destruct (LXF ltac:(cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret]; lia))
               as (R' & M' & pc' & Ms4 & HPOST & HFR).
             exists R', M', pc'.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                       eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
             split.
             ++ apply (arm_postA_chainD v (mkW s c r) (mkW s c r2) M M _ R' M' pc' HPOST);
                  [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
             ++ exact (res_frameN_chain v (mkW s c r) (mkW s c r2) M M _ M' HFR (MFRAMEAN_refl v _ M)).
        * (* the first byte is enough: the body *)
          destruct (ilx_step_e M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                      (arr_get (ic_input c) (ir_next r)) I0 NI RNG H11 H16 H15 H12 G13' G26' G25' Rhold
                      ltac:(lia) ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(assert (H4' : 0 < NI) by lia; clear - Am_I H4'; unfold amem_rng in *; lia) Zi Cb0
                      (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) B8)
            as (R2 & Ms2 & S11 & S16 & S14 & S15 & S12 & S26 & Sfr).
          assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r1)).
          { unfold NEEDBITS. rewrite <- Ep.
            apply (nb_pull 7 (is_extra s) (mkW s c r)); cbn [w_r]; [lia | exact H0 | rewrite Ep; cbn [w_r]; lia]. }
          pose proof RG1 as (_ & _ & _ & Rb1 & Rh1 & _). cbn [w_r] in Rb1, Rh1.
          iv16; rewrite (LX.arm_LENEXT_run s c r c r1 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rh1).
          (*     (         ): lx_finA applied in stages, the same arguments in the same order (was 3.6 s) *)
          pose proof (lx_finA s c r1 R2 M Hm HD RI1 E0 ltac:(lia) HMN1 HX1) as LXF.
          specialize (LXF ltac:(unfold LFIXA; rewrite !Sfr, !Hfr1 by reflexivity; exact HF) C504
                      ltac:(rewrite S14, Enext; f_equal; lia) ltac:(rewrite S12, Ehave; reflexivity)
                      ltac:(rewrite S15, Ebits; reflexivity)).
          specialize (LXF ltac:(rewrite Sfr by reflexivity; exact G13') ltac:(rewrite S26, Ehold; reflexivity)
                      ltac:(rewrite Sfr, Hfr1 by reflexivity; exact G5) ltac:(rewrite Sfr, Hfr1 by reflexivity; exact
                        V30)).
          destruct (LXF ltac:(cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret]; lia))
            as (R' & M' & pc' & Ms3 & HPOST & HFR).
          exists R', M', pc'.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
          split.
          -- apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST);
               [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
          -- exact (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HFR (MFRAMEAN_refl v _ M)).
  Qed.

  (** extra = 0: from the tail (+0x3428): was := length, mode := DIST, into DIST's code *)
  Lemma lx_ztailA : forall s c r R M,
    is_mode s = LENEXT -> LX.lenext_facts (iaU v) s c -> RINV NI NO r -> is_extra s = 0 ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ilx_Z) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HD RI E0 HMN HX HF HV C504 N4.
    iv16; rewrite (LX.arm_LENEXT_zero s c r E0).
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (InflCtx6.cv_NI (iaU v)) with NI in CI. change (InflCtx6.cv_NO (iaU v)) with NO in CI.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. pose proof CI as CI0.
    InflArmLib6.open_rinv RI0. InflArmLib6.open_cinv CI0.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (C64 : cell s6a_segs M (FA + 64) 8 (S + 7168)) by fsl FS.
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _ & Xbk & _).
    assert (Hbk : 0 <= is_back s <= 64) by (destruct Xbk as [XL _]; exact (XL Hm)).
    destruct (ilx_ztail M R FA S (I0 + ir_next r) (ir_have r) (is_length s) RNG V21 V24 F28 F7 H22' F9 F25 FA0
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C64 C488 C504 CL
                ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                Rf Rs Rsh)
      as (R1 & Ms1 & Z21 & Z24 & Zfr).
    unfold lx_ztail_mem in Ms1. replace (BAD + -7) with DIST in Ms1 by (unfold DIST, BAD; reflexivity).
    rewrite ilx_D_eq in Ms1.
    pose proof (lmemA_upd_was v (mkW s c (irset_next r n0)) M (is_length s) C HM
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_mode v (mkW (iset_was s (is_length s)) c (irset_next r n0)) _ DIST C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    set (s2 := iset_mode (iset_was s (is_length s)) DIST) in *.
    set (M2 := wbytes (wbytes M (zw (S + 7168)) (Z_to_le_bytes 4 (is_length s))) (zw (S + 8)) (Z_to_le_bytes 4 DIST))
      in *.
    assert (HMN2 : LMEMAN v (mkW s2 c r) M2) by (exists n0; exact K2).
    assert (HX2 : LXA v (mkW s2 c r)).
    { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu); subst s2;
        cbn [is_mode iset_mode iset_was is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
        try reflexivity; rewrite ?Hm.
      all: first [ lx_side Xret Xmsg
                 | unfold InflCtx6.bk_ok, LENEXT, DIST; split; intros Hc; [discriminate Hc | lia] ]. }
    assert (HF2 : LFIXA v R1) by (unfold LFIXA; rewrite !Zfr by reflexivity; exact HF).
    assert (HV2 : LVARSA v (mkW s2 c r) R1).
    { unfold LVARSA. cbn [w_r]. split; [exact Z21|]. split; [exact Z24|].
      split; [rewrite Zfr by reflexivity; exact V26|]. split; [rewrite Zfr by reflexivity; exact V19|].
      rewrite Zfr by reflexivity. exact V30. }
    assert (C504' : cell s6a_segs M2 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M2; cwo).
    assert (HD2 : DF.dist_facts (iaU v) s2 c) by (subst s2; exact (LX.dist_facts_lz (iaU v) s c (is_length s) HDD)).
    destruct (dist_coreA v C RNG FP s2 c r R1 M2 eq_refl HD2 RI HMN2 HX2 HF2 HV2 C504' ltac:(try unfold LX.lx_r; InflArmN6a.a7nb))
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
    { subst M2.
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 7168)) (Z_to_le_bytes 4 (is_length s)))); mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r) (mkW s2 c r) M M2 _ R' M' pc' HPOST);
        [subst s2; split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
    - exact (res_frameN_chain v (mkW s c r) (mkW s2 c r) M M2 _ M' HFR MFN).
  Qed.
End LxA.

(** InflA_LenXa's two statements *)
Theorem lenext_nzA_ok : lenext_nzA.
Proof.
  intros v RNG s c r R M C FP Hm HD RI E0 HL G13 N4.
  destruct HL as (HMN & HX & HF & HV & C504 & G5).
  change InflA_LenS5a.ials_X with ilx_X.
  exact (lx_nzA v C RNG FP s c r R M Hm HD RI E0 HMN HX HF HV C504 G5 G13 N4).
Qed.

Theorem lenext_ztailA_ok : lenext_ztailA.
Proof.
  intros v RNG s c r R M C FP Hm HD RI E0 HL N4.
  destruct HL as (HMN & HX & HF & HV & C504 & _).
  change InflA_LenS5a.ials_X0 with ilx_Z.
  exact (lx_ztailA v C RNG FP s c r R M Hm HD RI E0 HMN HX HF HV C504 N4).
Qed.

(** the arm *)
Theorem lenext_armA_L : arm_stmtA_LN LENEXT.   (* HNE-2 A7: the N-form *)
Proof.
  intros v RNG w R M NPw C FP Hm HE HP. pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) LENEXT) with (arm_LENEXT ivar_16).
  pose proof (LX.lenext_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  pose proof HP as HP0. InflArmLib6.open_pinv HP0.
  destruct HE as (HM & HX & HF & HV & C504).
  pose proof (ia_open v RNG _ M C FP HM) as OP.
  destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof HD as (_ & Hex & _).
  pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
  pose proof (isl_extra s6a_segs IA_LENFIX IA_DISTFIX M (ca_S v) _ _ Msc) as CEX. cbn [iset_head is_extra] in CEX.
  (*            1.4: &extra lives in frame 216 and &back in frame 240 (ia_fslots) *)
  assert (C200 : cell s6a_segs M (fa_ofA (ca_sp v) + 216) 8 (ca_S v + 116)) by fsl FS.
  assert (C248 : cell s6a_segs M (fa_ofA (ca_sp v) + 240) 8 (ca_S v + 7164)) by fsl FS.
  destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
  - destruct (ilx_entry M R (fa_ofA (ca_sp v)) (ca_S v) (is_extra s) RNG F9 F25 FA0 ltac:(lia) ltac:(lia) DSF AmF AmS
                ZS C200 C248 CEX Rf Rs Rsh false E0)
      as (R1 & Ms1 & G13 & G5 & Gfr).
    destruct (lx_ztailA v C RNG FP s c r R1 M Hm HD RI E0 (LMEMAN_of v _ _ HM) HX
                ltac:(unfold LFIXA; rewrite !Gfr by reflexivity; exact HF)
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Gfr by reflexivity; exact HV) C504 N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
    rewrite <- ilx_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
  - destruct (ilx_entry M R (fa_ofA (ca_sp v)) (ca_S v) (is_extra s) RNG F9 F25 FA0 ltac:(lia) ltac:(lia) DSF AmF AmS
                ZS C200 C248 CEX Rf Rs Rsh true E0)
      as (R1 & Ms1 & G13 & G5 & Gfr).
    destruct (lx_nzA v C RNG FP s c r R1 M Hm HD RI E0 (LMEMAN_of v _ _ HM) HX
                ltac:(unfold LFIXA; rewrite !Gfr by reflexivity; exact HF)
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Gfr by reflexivity; exact HV) C504 G5 G13 N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
    rewrite <- ilx_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
Qed.

Theorem lenext_armA_N : InflArmN6a.arm_stmtAN LENEXT.   (* HNE-2 A7: the N-form *)
Proof. exact (arm_stmtAN_of_LN LENEXT lenext_armA_L). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem lenext_armA : InflCtx6a.arm_stmtA LENEXT.
Proof. exact (InflArmN6a.arm_stmtA_of_N LENEXT lenext_armA_N). Qed.
End FXG.
