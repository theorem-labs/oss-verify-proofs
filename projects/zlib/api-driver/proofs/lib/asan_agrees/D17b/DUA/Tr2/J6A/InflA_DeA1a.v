(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: distext_armA *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, second mechanical pass: 4 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (6) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_DeA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DISTEXT arm statement
   (InflA_LenWa.arm_stmtA_L DISTEXT, hence InflCtx6a.arm_stmtA DISTEXT), the twin of                   's
   distext_core / distext_body, over InflA_De1a's walks and J6U's model kit (dx_s / dx_r, arm_DISTEXT_run / _zero /
   _leave):
   - de_finA: from the tail (+0x3868, NEEDBITS done) into MATCH's code: offset / back / mode stored (lmemA_upd_offset / _back / _mode),
     then InflA_MtA2a.match_coreA (LMEMAN: frame 496 is stale there);
   - de_bodyA: from the body's entry (+0x37a4, a2 = extra; DIST's code falls in here): extra = 0 straight into MATCH,
     else NEEDBITS(extra) with at most two bytes (ide_step_h / ide_step_e) or its leave (ide_dry), then de_finA;
   - distext_armA_N: the arm, ide_entry then de_bodyA. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Match2 InflA_Match3
  InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_MtA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_De1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
(* a cell no store of a chain into the state block touches *)
Local Ltac cwo :=
  lazymatch goal with
  | |- cell _ (wbytes _ _ _) _ _ _ =>
      apply cell_write_other; [cwo | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                              | rewrite length_Z_to_le_bytes;
                                first [ lia | match goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end ] ]
  | |- cell _ _ _ _ _ => assumption
  end.

(** InflA_LenA3a's chain, restated so the distance half does not import the LEN arm *)
Lemma arm_postA_chainD : forall v w0 w1 M0 M1 res R' M' pc',
  arm_postA v w1 M1 res R' M' pc' -> same_blocksA (w_s w0) (w_s w1) ->
  MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 -> arm_postA v w0 M0 res R' M' pc'.
Proof.
  intros v w0 w1 M0 M1 res R' M' pc' HP SB MF. destruct res as [u w' | w' | rc w']; cbn in HP |- *.
  - destruct HP as (Hpc & HE & SB' & MF'). split; [exact Hpc|]. split; [exact HE|].
    split; [exact (same_blocksA_trans _ _ _ SB SB') | exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF')].
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
Qed.

Section DeA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** LMEMAN across new C locals (put / out / ret kept) *)
  Lemma lmemAN_rset : forall s c r r1 M, LMEMAN v (mkW s c r) M -> ir_put r1 = ir_put r -> ir_out r1 = ir_out r ->
    ir_ret r1 = ir_ret r -> LMEMAN v (mkW s c r1) M.
  Proof.
    intros s c r r1 M (n0 & H) Ep Eo Er. exists n0.
    exact (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M H eq_refl Ep Eo Er).
  Qed.

  (** from the tail (NEEDBITS(extra) done, the C locals r1 in a4 / a3 / a5 / s10) into MATCH *)
  Lemma de_finA : forall s c r1 R M,
    is_mode s = DISTEXT -> DX.distext_facts (iaU v) s c r1 -> is_extra s <> 0 -> is_extra s <= ir_bits r1 ->
    LMEMAN v (mkW s c r1) M -> LXA v (mkW s c r1) -> LFIXA v R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    getr R 14 = zw (I0 + ir_next r1) -> getr R 13 = zw (ir_have r1) -> getr R 15 = zw (ir_bits r1) ->
    getr R 12 = zw (is_extra s) -> getr R 20 = zw (ir_hold r1) -> getr R 5 = zw (S + 7164) ->
    getr R 6 = zw (S + 112) -> getr R 29 = zw (ir_left r1) ->   (*            1.4: t0 = &back, t1 = &offset *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ide_T) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r1) M (arm_MATCH ivar_16 (mkW (DX.dx_s s r1) c (DX.dx_r s r1))) R' M' pc'
      /\ res_frameN v (mkW s c r1) M (arm_MATCH ivar_16 (mkW (DX.dx_s s r1) c (DX.dx_r s r1))) M'.
  Proof using C FP.
    intros s c r1 R M Hm HD E0 Hbx HMN HX HF C504 G14 G13 G15 G12 G26 G5 G6 G30.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r1 n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    InflArmLib6.open_rinv RI. InflArmLib6.open_cinv CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    rewrite Z.shiftl_1_l in Hoe.
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ is_extra s) ltac:(lia)) as Hv1.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_offset s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as COF. cbn [iset_head is_offset] in COF.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
    assert (CBK' : cell s6a_segs M (S + 7164) 4 (is_back s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    destruct (ide_tail M R FA S (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_hold r1) (is_extra s) (is_offset s)
                (is_back s mod 2 ^ 32) RNG G14 G13 G15 G12 G26 G5 G6 F7 H22' F9 F25 FA0 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hbm ltac:(lia) ltac:(lia) DSF AmF AmS ZS C488 COF CBK'
                ltac:(intros x Hx; apply WW; right; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh)
      as (R2 & Ms2 & T26 & T19 & T21 & T24 & Tfr).
    (* the stores on the model's side *)
    set (x1 := is_offset s + ir_hold r1 mod 2 ^ is_extra s).
    set (x2 := swrap32 (is_back s + is_extra s)).
    pose proof (lmemA_upd_offset v (mkW s c (irset_next r1 n0)) M x1 C HM ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_back v (mkW (iset_offset s x1) c (irset_next r1 n0)) _ x2 C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_mode v (mkW (iset_back (iset_offset s x1) x2) c (irset_next r1 n0)) _ MATCH C K2
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    set (M3 := wbytes (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))
                      (zw (S + 8)) (Z_to_le_bytes 4 MATCH)) in K3.
    assert (EM : de_tail_mem M S (ir_hold r1) (is_extra s) (is_offset s) (is_back s mod 2 ^ 32) = M3).
    { unfold de_tail_mem, M3, x1, x2. rewrite InflArmLib6.szwrap32_of_mod32 by lia.
      rewrite (DX.le4_swrap32 (is_back s + is_extra s)). replace (BAD + -5) with MATCH by (unfold MATCH, BAD; reflexivity).
      reflexivity. }
    rewrite EM in Ms2. rewrite ide_M_eq in Ms2.
    assert (Es3 : DX.dx_s s r1 = iset_mode (iset_back (iset_offset s x1) x2) MATCH) by reflexivity.
    assert (HMN3 : LMEMAN v (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M3).
    { exists n0. rewrite Es3.
      exact (lmemA_rset v (mkW (iset_mode (iset_back (iset_offset s x1) x2) MATCH) c (irset_next r1 n0))
               (irset_next (DX.dx_r s r1) n0) M3 K3 eq_refl eq_refl eq_refl eq_refl). }
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX3 : LXA v (mkW (DX.dx_s s r1) c (DX.dx_r s r1))).
    { apply LXA_U. rewrite Es3.
      apply (InflArmLib6.LX_step0 (iaU v) s c r1 _ c (DX.dx_r s r1) HXu);
        cbn [is_mode iset_mode iset_back iset_offset is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret
             DX.dx_r irset_bits irset_hold];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold DISTEXT, HEAD; discriminate
                 | unfold DISTEXT, BAD; discriminate | unfold InflCtx6.live_mode, MATCH, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, MATCH, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (HF3 : LFIXA v R2) by (unfold LFIXA; rewrite !Tfr by reflexivity; exact HF).
    assert (HV3 : LVARSA v (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) R2).
    { unfold LVARSA. cbn [w_r DX.dx_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
      split; [exact T21|]. split; [exact T24|]. split; [exact T26|]. split; [exact T19|].
      rewrite Tfr by reflexivity. exact G30. }
    assert (C504' : cell s6a_segs M3 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M3; cwo).
    pose proof (InflArmLib6.hold_drop (ir_hold r1) (ir_bits r1) (is_extra s) ltac:(lia) Rhold) as HDr.
    assert (MF3 : InflA_Match3.match_facts (iaU v) (DX.dx_s s r1) c (DX.dx_r s r1)).
    { rewrite Es3. unfold InflA_Match3.match_facts. cbn [is_sane is_length is_offset is_whave is_wsize is_wnext
                                                          is_window iset_mode iset_back iset_offset].
      change (InflCtx6.cv_WN (iaU v)) with WN. change (InflCtx6.cv_NI (iaU v)) with NI.
      change (InflCtx6.cv_NO (iaU v)) with NO.
      assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
      split; [exact Hsane|]. split; [lia|]. split; [subst x1; lia|]. split; [exact Hwh|]. split; [exact Hwn|].
      split; [exact Hwl|]. split; [exact Hws'|]. split; [exact Hwb|]. split; [| exact CI].
      unfold RINV. cbn [DX.dx_r ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
      repeat split; lia. }
    destruct (match_coreA v C RNG FP (DX.dx_s s r1) c (DX.dx_r s r1) R2 M3 ltac:(rewrite Es3; reflexivity) HMN3 HX3
                HF3 HV3 C504' MF3)
      as (R' & M' & pc' & Ms3 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) M M3).
    { subst M3.
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _
               (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))); [|mfw].
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _ (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1))); mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms2 | exact Ms3]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r1) (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M M3 _ R' M' pc' HPOST);
        [cbn [w_s]; rewrite Es3; split; [reflexivity | split; reflexivity] |].
      cbn [w_r DX.dx_r ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - apply (res_frameN_chain v (mkW s c r1) (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M M3 _ M' HFR).
      cbn [w_r DX.dx_r ir_put irset_bits irset_hold]. exact MFN.
  Qed.

  (** the leave end, memory untouched, the C locals r1 (put kept) *)
  Lemma de_leaveA : forall s c r r1 R' M,
    LMEMAN v (mkW s c r1) M -> LXA v (mkW s c r1) -> LFIXLA v R' -> LVARSA v (mkW s c r1) R' ->
    getr R' 23 = zw (ir_ret r1 mod 2 ^ 64) -> ir_put r1 = ir_put r ->
    arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R' M pca_leave
    /\ res_frameN v (mkW s c r) M (@ALeave unit (mkW s c r1)) M.
  Proof.
    intros s c r r1 R' M HMN HX HF HV G27 Ep. split.
    - cbn [arm_postA]. split; [reflexivity|]. split.
      + unfold loop_postA. split; [exact HMN|]. split; [exact HX|]. split; [exact (same_blocksA_refl s)|].
        unfold LREGA_leave. split; [exact HF|]. split; [exact HV|].
        cbn [w_r]. rewrite G27. apply zw_neg_mod.
      + cbn [w_r]. rewrite Ep. exact (MFRAMEA_refl v _ M).
    - cbn [res_frameN w_r]. rewrite Ep. exact (MFRAMEAN_refl v _ M).
  Qed.

  (** RINV across a pull (pull1 keeps put / left / in / out) *)
  Lemma rinv_pull1 : forall w, RINV NI NO (w_r w) -> RGA v (pull1 w) -> RINV NI NO (w_r (pull1 w)).
  Proof.
    intros [s c r] HR RG. pose proof HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
    pose proof RG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8). cbn [w_r w_c pull1 wset_r] in *.
    unfold RINV. cbn [ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold] in *.
    repeat split; lia.
  Qed.

  (** from the body's entry (+0x37a4): a2 = extra, the C locals in s5 / s8 / s10 / s3 *)
  Lemma de_bodyA : forall s c r R M,
    is_mode s = DISTEXT -> DX.distext_facts (iaU v) s c r ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> getr R 12 = zw (is_extra s) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_DISTEXT ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_DISTEXT ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HD HMN HX HF HV C504 G12 N4.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    rewrite Z.shiftl_1_l in Hoe.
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
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    assert (C208 : cell s6a_segs M (FA + 200) 8 (S + 112)) by fsl FS.
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164)) by fsl FS.
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
    - (* extra = 0: mode := MATCH, into MATCH's code *)
      iv16; rewrite (DX.arm_DISTEXT_zero s c r E0).
      destruct (ide_zero M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG F9 G12 V19 V21 V24 F7 H22'
                  F25 FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C208 C248 C488 W8
                  Rf Rs Rsh E0)
        as (R1 & Ms1 & Z21 & Z24 & Zfr).
      replace (BAD + -5) with MATCH in Ms1 by (unfold MATCH, BAD; reflexivity). rewrite ide_M_eq in Ms1.
      set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MATCH)) in *.
      pose proof (lmemA_upd_mode v (mkW s c (irset_next r n0)) M MATCH C HM
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1.
      assert (HMN1 : LMEMAN v (mkW (iset_mode s MATCH) c r) M1) by (exists n0; exact K1).
      assert (HX1 : LXA v (mkW (iset_mode s MATCH) c r)).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu);
          cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold DISTEXT, HEAD; discriminate
                   | unfold DISTEXT, BAD; discriminate | unfold InflCtx6.live_mode, MATCH, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, MATCH, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1) by (unfold LFIXA; rewrite !Zfr by reflexivity; exact HF).
      assert (HV1 : LVARSA v (mkW (iset_mode s MATCH) c r) R1).
      { unfold LVARSA. cbn [w_r]. split; [exact Z21|]. split; [exact Z24|].
        split; [rewrite Zfr by reflexivity; exact V26|]. split; [rewrite Zfr by reflexivity; exact V19|].
        rewrite Zfr by reflexivity. exact V30. }
      assert (C504' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M1; cwo).
      assert (MF1 : InflA_Match3.match_facts (iaU v) (iset_mode s MATCH) c r).
      { unfold InflA_Match3.match_facts.
        cbn [is_sane is_length is_offset is_whave is_wsize is_wnext is_window iset_mode].
        change (InflCtx6.cv_WN (iaU v)) with WN. change (InflCtx6.cv_NI (iaU v)) with NI.
        change (InflCtx6.cv_NO (iaU v)) with NO.
        assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
        rewrite E0 in Hoe. change (2 ^ 0) with 1 in Hoe.
        split; [exact Hsane|]. split; [lia|]. split; [lia|]. split; [exact Hwh|]. split; [exact Hwn|].
        split; [exact Hwl|]. split; [exact Hws'|]. split; [exact Hwb|]. split; [exact RI | exact CI]. }
      destruct (match_coreA v C RNG FP (iset_mode s MATCH) c r R1 M1 eq_refl HMN1 HX1 HF1 HV1 C504' MF1)
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1) by (subst M1; mfw).
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW (iset_mode s MATCH) c r) M M1 _ R' M' pc' HPOST);
          [split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
      + exact (res_frameN_chain v (mkW s c r) (mkW (iset_mode s MATCH) c r) M M1 _ M' HFR MFN).
    - assert (Hex1 : 1 <= is_extra s <= 15) by lia.
      destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
      + (* enough bits: the tail *)
        assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r))
          by (unfold NEEDBITS; apply needbits_k_done; cbn [w_r]; exact GE).
        iv16; rewrite (DX.arm_DISTEXT_run s c r c r ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rhold).
        destruct (ide_skip M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG F9 G12 V19 V21 V24 F7 H22'
                    F25 FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C208 C248 C488 W8
                    Rf Rs Rsh E0 GE)
          as (R1 & Ms1 & K14 & K13 & K15 & K5 & K6 & Kfr).
        destruct (de_finA s c r R1 M Hm HD E0 GE HMN HX ltac:(unfold LFIXA; rewrite !Kfr by reflexivity; exact HF)
                    C504 K14 K13 K15 ltac:(rewrite Kfr by reflexivity; exact G12)
                    ltac:(rewrite Kfr by reflexivity; exact V26) K5 K6 ltac:(rewrite Kfr by reflexivity; exact V30))
          as (R' & M' & pc' & Ms2 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
      + (* the pull loop *)
        destruct (ide_head M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG F9 G12 V19 V21 V24 F7 H22'
                    F25 FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C208 C248 C488 W8
                    Rf Rs Rsh E0 ltac:(lia))
          as (R1 & Ms1 & H11 & H16 & H15 & H13 & H5 & H6 & Hfr1).
        assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
        { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
          change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
        assert (C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
          by (rewrite <- shadow_of_div; fsl FS).
        assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fpZ v RNG FP) as Rz'. pose proof (ia_fpZs v RNG FP C) as Rzs'.
        assert (G12' : getr R1 12 = zw (is_extra s)) by (rewrite Hfr1 by reflexivity; exact G12).
        assert (G26' : getr R1 20 = zw (ir_hold r)) by (rewrite Hfr1 by reflexivity; exact V26).
        assert (G25' : getr R1 21 = zw 2147450880) by (rewrite Hfr1 by reflexivity; exact F25).
        destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
        * (* nothing to pull: the leave *)
          assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r))
            by (unfold NEEDBITS; exact (nb_leave 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia) H0)).
          iv16; rewrite (DX.arm_DISTEXT_leave s c r _ E0 HN).
          destruct (ide_dry M R1 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG
                      ltac:(rewrite H13, H0; reflexivity) ltac:(rewrite Hfr1 by reflexivity; exact F9)
                      ltac:(rewrite Hfr1 by reflexivity; exact V19) ltac:(rewrite Hfr1 by reflexivity; exact V21)
                      ltac:(rewrite Hfr1 by reflexivity; exact V24) G25' FA0 ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(lia) Hret AmF AmZ ZZ C296 C368 Rf Rz' Rzs')
            as (R2 & Ms2 & D19 & D21 & D24 & D27 & Dfr).
          destruct (de_leaveA s c r r R2 M HMN HX
                      ltac:(apply LFIXLA_of; unfold LFIXA; rewrite !Dfr, !Hfr1 by reflexivity; exact HF)
                      ltac:(unfold LVARSA; cbn [w_r];
                            split; [rewrite D21, H0, Z.add_0_r; reflexivity|];
                            split; [rewrite D24, H0; reflexivity|];
                            split; [rewrite Dfr, Hfr1 by reflexivity; exact V26|];
                            split; [rewrite D19, H0, Z.mul_0_r, Z.add_0_r; reflexivity|];
                            rewrite Dfr, Hfr1 by reflexivity; exact V30)
                      D27 eq_refl)
            as (HPOST & HFR).
          exists R2, M, pca_leave. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
        * (* the first byte *)
          pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
          pose proof (la_in _ _ _ HM (ir_next r) ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
          replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cb0 by lia.
          assert (RG : RGA v (mkW s c r)).
          { unfold RGA. cbv zeta. cbn [w_r w_c]. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Cinb))))))); lia. }
          destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
            as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
          cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
          set (r1 := w_r (pull1 (mkW s c r))) in *.
          assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
          rewrite Ep in RG1.
          assert (RI1 : RINV NI NO r1) by (exact (rinv_pull1 (mkW s c r) RI ltac:(rewrite Ep; exact RG1))).
          assert (HMN1 : LMEMAN v (mkW s c r1) M) by (exact (lmemAN_rset s c r r1 M HMN eq_refl eq_refl eq_refl)).
          assert (HX1 : LXA v (mkW s c r1)) by (exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)).
          assert (HD1 : DX.distext_facts (iaU v) s c r1).
          { unfold DX.distext_facts. change (InflCtx6.cv_WN (iaU v)) with WN.
            change (InflCtx6.cv_NI (iaU v)) with NI. change (InflCtx6.cv_NO (iaU v)) with NO.
            assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
            rewrite Z.shiftl_1_l.
            exact (conj Hsane (conj Hlen (conj Hoff (conj Hex (conj Hoe (conj Hback (conj Hwh (conj Hwn (conj Hwl
                     (conj Hws' (conj Hwb (conj RI1 CI)))))))))))). }
          destruct (Z_lt_le_dec (ir_bits r + 8) (is_extra s)) as [B8|B8].
          -- (* back to the head *)
             destruct (ide_step_h M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                         (arr_get (ic_input c) (ir_next r)) I0 NI RNG H11 H16 H15 H13 G12' G26' G25' Rhold
                         ltac:(lia) ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AmI4 Zi Cb0
                         (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) B8)
               as (R2 & Ms2 & S11 & S16 & S14 & S15 & S13 & S26 & Sfr).
             destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
             ++ (* then nothing to pull: the leave *)
                assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r1)).
                { unfold NEEDBITS.
                  rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                             ltac:(cbn [w_r]; lia)), Ep.
                  exact (nb_leave 6 (is_extra s) (mkW s c r1) ltac:(cbn [w_r]; lia) H1). }
                iv16; rewrite (DX.arm_DISTEXT_leave s c r _ E0 HN).
                destruct (ide_dry M R2 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG
                            ltac:(rewrite S13; f_equal; lia)
                            ltac:(rewrite Sfr, Hfr1 by reflexivity; exact F9)
                            ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V19)
                            ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V21)
                            ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V24)
                            ltac:(rewrite Sfr by reflexivity; exact G25') FA0 ltac:(lia) ltac:(lia) ltac:(lia)
                            ltac:(lia) Hret AmF AmZ ZZ C296 C368 Rf Rz' Rzs')
                  as (R3 & Ms3 & D19 & D21 & D24 & D27 & Dfr).
                destruct (de_leaveA s c r r1 R3 M HMN1 HX1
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
             ++ (* the second byte, then the tail *)
                pose proof (la_in _ _ _ HM (ir_next r + 1) ltac:(lia)) as Cb1. cbn [w_c] in Cb1.
                replace (I0 + 1 * (ir_next r + 1)) with (I0 + ir_next r1) in Cb1 by lia.
                rewrite <- Enext in Cb1.
                destruct (RGA_pull1 v C (mkW s c r1) RG1 ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                  as (RG2 & Ehold2 & Ebits2 & Ehave2 & Enext2 & Hbyte2).
                cbn [w_r w_c] in Ehold2, Ebits2, Ehave2, Enext2, Hbyte2.
                set (r2 := w_r (pull1 (mkW s c r1))) in *.
                assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
                rewrite Ep2 in RG2.
                destruct (ide_step_e M R2 (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (is_extra s)
                            (arr_get (ic_input c) (ir_next r1)) I0 NI RNG
                            ltac:(rewrite S11, Enext; f_equal; lia) ltac:(rewrite S16, Enext; f_equal; lia)
                            ltac:(rewrite S15, Ebits; reflexivity) ltac:(rewrite S13, Ehave; reflexivity)
                            ltac:(rewrite Sfr by reflexivity; exact G12') ltac:(rewrite S26, Ehold; reflexivity)
                            ltac:(rewrite Sfr by reflexivity; exact G25')
                            ltac:(pose proof RG1 as (_ & _ & _ & _ & Q & _); exact Q)
                            ltac:(lia) ltac:(lia) ltac:(lia) Hbyte2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AmI4 Zi
                            Cb1 (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) ltac:(lia))
                  as (R3 & Ms3 & T11 & T16 & T14 & T15 & T13 & T26 & Tfr).
                assert (RI2 : RINV NI NO r2) by (exact (rinv_pull1 (mkW s c r1) RI1 ltac:(rewrite Ep2; exact RG2))).
                assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r2)).
                { unfold NEEDBITS.
                  rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                             ltac:(cbn [w_r]; lia)), Ep.
                  rewrite <- Ep2.
                  apply (nb_pull 6 (is_extra s) (mkW s c r1)); cbn [w_r];
                    [lia | exact H1 | rewrite Ep2; cbn [w_r]; lia]. }
                pose proof RG2 as (_ & _ & _ & Rb2 & Rh2 & _). cbn [w_r] in Rb2, Rh2.
                iv16; rewrite (DX.arm_DISTEXT_run s c r c r2 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rh2).
                assert (HD2 : DX.distext_facts (iaU v) s c r2).
                { unfold DX.distext_facts. change (InflCtx6.cv_WN (iaU v)) with WN.
                  change (InflCtx6.cv_NI (iaU v)) with NI. change (InflCtx6.cv_NO (iaU v)) with NO.
                  assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
                  rewrite Z.shiftl_1_l.
                  exact (conj Hsane (conj Hlen (conj Hoff (conj Hex (conj Hoe (conj Hback (conj Hwh (conj Hwn (conj Hwl
                           (conj Hws' (conj Hwb (conj RI2 CI)))))))))))). }
                destruct (de_finA s c r2 R3 M Hm HD2 E0 ltac:(lia)
                            (lmemAN_rset s c r r2 M HMN eq_refl eq_refl eq_refl)
                            (LXA_rset v (mkW s c r) r2 HX eq_refl eq_refl eq_refl eq_refl)
                            ltac:(unfold LFIXA; rewrite !Tfr, !Sfr, !Hfr1 by reflexivity; exact HF) C504
                            ltac:(rewrite T14, Enext2; f_equal; lia) ltac:(rewrite T13, Ehave2; reflexivity)
                            ltac:(rewrite T15, Ebits2; reflexivity)
                            ltac:(rewrite Tfr, Sfr by reflexivity; exact G12') ltac:(rewrite T26, Ehold2; reflexivity)
                            ltac:(rewrite Tfr, Sfr by reflexivity; exact H5)
                            ltac:(rewrite Tfr, Sfr by reflexivity; exact H6)
                            ltac:(rewrite Tfr, Sfr, Hfr1 by reflexivity; exact V30))
                  as (R' & M' & pc' & Ms4 & HPOST & HFR).
                exists R', M', pc'.
                split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                          eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
                split.
                ** apply (arm_postA_chainD v (mkW s c r) (mkW s c r2) M M _ R' M' pc' HPOST);
                     [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
                ** exact (res_frameN_chain v (mkW s c r) (mkW s c r2) M M _ M' HFR (MFRAMEAN_refl v _ M)).
          -- (* the first byte is enough: the tail *)
             destruct (ide_step_e M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                         (arr_get (ic_input c) (ir_next r)) I0 NI RNG H11 H16 H15 H13 G12' G26' G25' Rhold
                         ltac:(lia) ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AmI4 Zi Cb0
                         (ia_fpI4 v RNG FP C ltac:(lia)) (ia_fpIs4 v RNG FP C ltac:(lia)) B8)
               as (R2 & Ms2 & S11 & S16 & S14 & S15 & S13 & S26 & Sfr).
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r1)).
             { unfold NEEDBITS. rewrite <- Ep.
               apply (nb_pull 7 (is_extra s) (mkW s c r)); cbn [w_r]; [lia | exact H0 | rewrite Ep; cbn [w_r]; lia]. }
             pose proof RG1 as (_ & _ & _ & Rb1 & Rh1 & _). cbn [w_r] in Rb1, Rh1.
             iv16; rewrite (DX.arm_DISTEXT_run s c r c r1 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rh1).
             destruct (de_finA s c r1 R2 M Hm HD1 E0 ltac:(lia) HMN1 HX1
                         ltac:(unfold LFIXA; rewrite !Sfr, !Hfr1 by reflexivity; exact HF) C504
                         ltac:(rewrite S14, Enext; f_equal; lia) ltac:(rewrite S13, Ehave; reflexivity)
                         ltac:(rewrite S15, Ebits; reflexivity)
                         ltac:(rewrite Sfr by reflexivity; exact G12') ltac:(rewrite S26, Ehold; reflexivity)
                         ltac:(rewrite Sfr by reflexivity; exact H5) ltac:(rewrite Sfr by reflexivity; exact H6)
                         ltac:(rewrite Sfr, Hfr1 by reflexivity; exact V30))
               as (R' & M' & pc' & Ms3 & HPOST & HFR).
             exists R', M', pc'.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
             split.
             ++ apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST);
                  [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
             ++ exact (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HFR (MFRAMEAN_refl v _ M)).
  Qed.
End DeA.

Theorem distext_armA_L : arm_stmtA_LN DISTEXT.   (* HNE-2 A7: the N-form *)
Proof.
  intros v RNG w R M NPw C FP Hm HE HP.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) DISTEXT) with (arm_DISTEXT ivar_16).
  pose proof (DX.distext_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  destruct HE as (HM & HX & HF & HV & C504).
  pose proof (ia_open v RNG _ M C FP HM) as OP.
  destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
  pose proof HD as (_ & _ & _ & Hex & _).
  pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
  pose proof (isl_extra s6a_segs IA_LENFIX IA_DISTFIX M (ca_S v) _ _ Msc) as CEX. cbn [iset_head is_extra] in CEX.
  destruct (ide_entry M R (fa_ofA (ca_sp v)) (ca_S v) (is_extra s) RNG F9 F25 FA0 ltac:(lia) ltac:(lia) DSF AmF AmS ZS
              ltac:(apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])) CEX Rf Rs Rsh)
    as (R1 & Ms1 & G12 & Gfr).
  destruct (de_bodyA v C RNG FP s c r R1 M Hm HD (LMEMAN_of v _ _ HM) HX
              ltac:(unfold LFIXA; rewrite !Gfr by reflexivity; exact HF)
              ltac:(unfold LVARSA; cbn [w_r]; rewrite !Gfr by reflexivity; exact HV) C504 G12 N4)
    as (R' & M' & pc' & Ms2 & HPOST & HFR).
  exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
  rewrite <- ide_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
Qed.

Theorem distext_armA_N : InflArmN6a.arm_stmtAN DISTEXT.   (* HNE-2 A7: the N-form *)
Proof. exact (arm_stmtAN_of_LN DISTEXT distext_armA_L). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem distext_armA : InflCtx6a.arm_stmtA DISTEXT.
Proof. exact (InflArmN6a.arm_stmtA_of_N DISTEXT distext_armA_N). Qed.
End FXG.
