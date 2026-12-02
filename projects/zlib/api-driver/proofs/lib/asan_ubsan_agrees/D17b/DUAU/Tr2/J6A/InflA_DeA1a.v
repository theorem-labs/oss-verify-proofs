(* inflate() on the ASan + UBSan image: the DISTEXT arm statement in the three forms the loop composition uses
   (arm_stmtA_LN, arm_stmtAN, arm_stmtA), over the machine walks of the DISTEXT code (InflA_De1a) and the model kit
   (InflA_Distext3: distext_facts, arm_DISTEXT_run / _zero / _leave, dx_s / dx_r).
   On this image next lives in the frame (slot 536). The arm is entered with LMEMA (next exact); inside the pull loop
   next is kept in registers and the slot is stale (LMEMAN); every exit stores it back:
   - de_finA: from the tail (NEEDBITS(extra) done; next x15, have x13, bits x14, extra x12, hold x23) into MATCH's code:
     offset / back / mode and next stored, then the MATCH arm (InflA_MtA2a.match_coreA);
   - de_leaveA: the leave (the dry exit stores next + have into slot 536);
   - de_bodyA: from the body point (DIST's code falls in here): extra = 0 straight into MATCH, enough bits to the tail,
     else the pull loop (at most two bytes: extra <= 15), its dry exit to the leave;
   - distext_armA_L / _N / distext_armA: the arm, ide_entry then de_bodyA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Match2 InflA_Match3
  InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_MtA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_De1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
(* one level of cwo per call (one sentence per store of a deep chain) *)
Local Ltac cwo1 :=
  lazymatch goal with
  | |- cell _ (wbytes _ _ _) _ _ _ =>
      apply cell_write_other; [idtac | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                              | rewrite length_Z_to_le_bytes;
                                first [ lia | match goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end ] ]
  end.

(** a chain of arm posts: an arm post from a later point is one from an earlier point of the same arm *)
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

  (* a walk's premises, one by one, from the facts in context: a fact itself, lia, a frame constant, or a mapped
     range of the memory *)
  Local Ltac feed H FS HM :=
    repeat match type of H with
      | ?P -> _ =>
          specialize (H ltac:(solve [ assumption | fsl FS
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_f _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_S _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_Z _ _ _ HM); lia
                                    | lia ]))
    end.
  (* the same, one premise per call (a long walk's premises in two sentences: do k (feed1 ..), then feed) *)
  Local Ltac feed1 H FS HM :=
    match type of H with
      | ?P -> _ =>
          specialize (H ltac:(solve [ assumption | fsl FS
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_f _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_S _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (la_map_Z _ _ _ HM); lia
                                    | lia ]))
    end.

  (** LMEMA with next stale, for new C locals with put / out / ret / left kept *)
  Lemma lmemAN_of_rset : forall s c r r1 M, LMEMA v (mkW s c r) M -> ir_put r1 = ir_put r -> ir_out r1 = ir_out r ->
    ir_ret r1 = ir_ret r -> ir_left r1 = ir_left r -> LMEMAN v (mkW s c r1) M.
  Proof.
    intros s c r r1 M HM Ep Eo Er El. exists (ir_next r).
    exact (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er El).
  Qed.

  (** from the tail (NEEDBITS(extra) done; the C locals r1 in x15 / x13 / x14 / x23) into MATCH *)
  Lemma de_finA : forall s c r1 R M,
    is_mode s = DISTEXT -> DX.distext_facts (iaU v) s c r1 -> is_extra s <> 0 -> is_extra s <= ir_bits r1 ->
    LMEMAN v (mkW s c r1) M -> LXA v (mkW s c r1) -> LFIXLA v R ->
    cell s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    getr R 15 = zw (I0 + ir_next r1) -> getr R 13 = zw (ir_have r1) -> getr R 14 = zw (ir_bits r1) ->
    getr R 12 = zw (is_extra s) -> getr R 23 = zw (ir_hold r1) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ide_T) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r1) M (arm_MATCH ivar_16 (mkW (DX.dx_s s r1) c (DX.dx_r s r1))) R' M' pc'
      /\ res_frameN v (mkW s c r1) M (arm_MATCH ivar_16 (mkW (DX.dx_s s r1) c (DX.dx_r s r1))) M'.
  Proof using C FP.
    intros s c r1 R M Hm HD E0 Hbx HMN HX HF C512 G15 G13 G14 G12 G23.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    destruct HMN as (n0 & HM0). cbn [wset_r w_r] in HM0.
    pose proof (ia_open v RNG _ M C FP HM0) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    InflArmLib6.open_rinv RI. InflArmLib6.open_cinv CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    rewrite Z.shiftl_1_l in Hoe.
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ is_extra s) ltac:(lia)) as Hv1.
    pose proof (la_sc _ _ _ HM0) as Msc. cbn [w_s] in Msc.
    pose proof (isl_offset s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as COF. cbn [iset_head is_offset] in COF.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
    assert (CBK' : cell s6a_segs M (S + 7164) 4 (is_back s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (ide_tail M R FA S (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_hold r1) (is_extra s) (is_offset s)
                  (is_back s mod 2 ^ 32) RNG) as TT.
    do 18 (feed1 TT FS HM0).
    feed TT FS HM0.
    destruct TT as (R2 & Ms2 & T23 & T5 & T15 & T17 & Tfr).
    (* the stores on the model's side *)
    set (r0 := irset_next r1 n0) in HM0.
    set (x1 := is_offset s + ir_hold r1 mod 2 ^ is_extra s).
    set (x2 := swrap32 (is_back s + is_extra s)).
    pose proof (lmemA_upd_offset v (mkW s c r0) M x1 C HM0 ltac:(subst r0; cbn [w_r ir_put irset_next]; lia)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_back v (mkW (iset_offset s x1) c r0) _ x2 C K1
                  ltac:(subst r0; cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_mode v (mkW (iset_back (iset_offset s x1) x2) c r0) _ MATCH C K2
                  ltac:(subst r0; cbn [w_r ir_put irset_next]; lia)) as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    pose proof (lmemA_next v (mkW (iset_mode (iset_back (iset_offset s x1) x2) MATCH) c r0) (DX.dx_r s r1) _ C K3
                  eq_refl eq_refl eq_refl eq_refl ltac:(subst r0; cbn [w_r ir_put irset_next]; lia)) as K4.
    cbn [wset_r w_s w_c w_r] in K4.
    set (M4 := wbytes (wbytes (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))
                              (zw (S + 8)) (Z_to_le_bytes 4 MATCH))
                      (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next (DX.dx_r s r1)))) in K4.
    lazymatch type of Ms2 with mstepsF _ _ _ (mkst _ _ ?Mx _) => assert (EM : Mx = M4) end.
    { unfold de_tail_mem, M4, x1, x2. rewrite InflArmLib6.szwrap32_of_mod32 by lia.
      rewrite (DX.le4_swrap32 (is_back s + is_extra s)). replace (BAD + -5) with MATCH by (unfold MATCH, BAD; reflexivity).
      reflexivity. }
    rewrite EM in Ms2. rewrite ide_M_eq in Ms2.
    assert (Es3 : DX.dx_s s r1 = iset_mode (iset_back (iset_offset s x1) x2) MATCH) by reflexivity.
    assert (HM4 : LMEMA v (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M4) by (rewrite Es3; exact K4).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX4 : LXA v (mkW (DX.dx_s s r1) c (DX.dx_r s r1))).
    { apply LXA_U. rewrite Es3.
      apply (InflArmLib6.LX_step0 (iaU v) s c r1 _ c (DX.dx_r s r1) HXu);
        cbn [is_mode iset_mode iset_back iset_offset is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret
             DX.dx_r irset_bits irset_hold];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold DISTEXT, HEAD; discriminate
                 | unfold DISTEXT, BAD; discriminate | unfold InflCtx6.live_mode, MATCH, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, MATCH, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (HF4 : LFIXA v R2).
    { unfold LFIXA. repeat split.
      all: first [ exact T15 | rewrite Tfr by reflexivity; assumption ]. }
    assert (HV4 : LVARSA v (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) R2).
    { unfold LVARSA. cbn [w_r DX.dx_r ir_have ir_hold ir_bits irset_bits irset_hold].
      split; [exact T17|].
      split; [first [ exact T23 | rewrite T23; f_equal; first [ reflexivity | rewrite Z.shiftr_div_pow2 by lia; reflexivity ] ]|].
      exact T5. }
    assert (C512' : cell s6a_segs M4 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
    { subst M4. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. assumption. }
    pose proof (InflArmLib6.hold_drop (ir_hold r1) (ir_bits r1) (is_extra s) ltac:(lia) Rhold) as HDr.
    assert (MF4 : InflA_Match3.match_facts (iaU v) (DX.dx_s s r1) c (DX.dx_r s r1)).
    { rewrite Es3. unfold InflA_Match3.match_facts. cbn [is_sane is_length is_offset is_whave is_wsize is_wnext
                                                          is_window iset_mode iset_back iset_offset].
      change (InflCtx6.cv_WN (iaU v)) with WN. change (InflCtx6.cv_NI (iaU v)) with NI.
      change (InflCtx6.cv_NO (iaU v)) with NO.
      assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
      split; [exact Hsane|]. split; [lia|]. split; [subst x1; lia|]. split; [exact Hwh|]. split; [exact Hwn|].
      split; [exact Hwl|]. split; [exact Hws'|]. split; [exact Hwb|]. split; [| exact CI].
      unfold RINV. cbn [DX.dx_r ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
      repeat split; lia. }
    destruct (match_coreA v C RNG FP (DX.dx_s s r1) c (DX.dx_r s r1) R2 M4 ltac:(rewrite Es3; reflexivity) HM4 HX4
                HF4 HV4 C512' MF4)
      as (R' & M' & pc' & Ms3 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) M M4).
    { subst M4.
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _
               (wbytes (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))
                       (zw (S + 8)) (Z_to_le_bytes 4 MATCH))); [|mfw].
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _
               (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1)) (zw (S + 7164)) (Z_to_le_bytes 4 x2))); [|mfw].
      apply (MFRAMEAN_trans v _ (ir_put r1) _ _ (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x1))); mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms2 | exact Ms3]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r1) (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M M4 _ R' M' pc' HPOST);
        [cbn [w_s]; rewrite Es3; split; [reflexivity | split; reflexivity] |].
      cbn [w_r DX.dx_r ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - apply (res_frameN_chain v (mkW s c r1) (mkW (DX.dx_s s r1) c (DX.dx_r s r1)) M M4 _ M' HFR).
      cbn [w_r DX.dx_r ir_put irset_bits irset_hold]. exact MFN.
  Qed.

  (** the leave: the C locals r1 (put kept), next exact in the leave memory M' *)
  Lemma de_leaveA : forall s c r r1 R' M M',
    LMEMA v (mkW s c r1) M' -> LXA v (mkW s c r1) -> LFIXLA v R' -> LVARSA v (mkW s c r1) R' ->
    getr R' 26 = zw (ir_ret r1) -> ir_put r1 = ir_put r ->
    MFRAMEAN v (ir_put r) (ir_put r) M M' ->
    arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R' M' pca_leave
    /\ res_frameN v (mkW s c r) M (@ALeave unit (mkW s c r1)) M'.
  Proof.
    intros s c r r1 R' M M' HM HX HF HV G26 Ep MF. split.
    - cbn [arm_postA]. split; [reflexivity|]. split.
      + unfold loop_postA. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.lfix wset_r w_r].
        split; [exists (ir_ret r1); destruct r1; exact HM|].
        split; [exact HX|]. split; [exact (same_blocksA_refl s)|].
        unfold LREGA_leave. split; [exact HF|]. split; [exact HV|]. exact G26.
      + cbn [w_r]. rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MF).
    - cbn [res_frameN w_r]. rewrite Ep. exact MF.
  Qed.

  (** RINV across a pull (pull1 keeps put / left / in / out) *)
  Lemma rinv_pull1 : forall w, RINV NI NO (w_r w) -> RGA v (pull1 w) -> RINV NI NO (w_r (pull1 w)).
  Proof.
    intros [s c r] HR RG. pose proof HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
    pose proof RG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8). cbn [w_r w_c pull1 wset_r] in *.
    unfold RINV. cbn [ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold] in *.
    repeat split; lia.
  Qed.

  (** from the body point: extra in x12, the C locals in x17 / x23 / x5 (LVARSA), next in slot 536 (LMEMA) *)
  Lemma de_bodyA : forall s c r R M,
    is_mode s = DISTEXT -> DX.distext_facts (iaU v) s c r ->
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXLA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) -> getr R 12 = zw (is_extra s) ->
    0 <= ir_next r ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_DISTEXT ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_DISTEXT ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HD HM HX HF HV C512 G12 N4.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    rewrite Z.shiftl_1_l in Hoe.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RI as RI0. pose proof CI as CI0.
    InflArmLib6.open_rinv RI0. InflArmLib6.open_cinv CI0.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
    - (* extra = 0: mode := MATCH, next stored back, into MATCH's code *)
      iv16; rewrite (DX.arm_DISTEXT_zero s c r E0).
      pose proof (ide_zero M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG) as T0.
      feed T0 FS HM.
      destruct T0 as (R1 & Ms1 & Z15 & Z17 & Zfr).
      unfold de_zero_mem in Ms1.
      replace (BAD + -5) with MATCH in Ms1 by (unfold MATCH, BAD; reflexivity). rewrite ide_M_eq in Ms1.
      pose proof (lmemA_upd_mode v (mkW s c r) M MATCH C HM ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1.
      pose proof (lmemA_next v (mkW (iset_mode s MATCH) c r) r _ C K1 eq_refl eq_refl eq_refl eq_refl
                    ltac:(cbn [w_r]; lia)) as K2.
      cbn [wset_r w_s w_c w_r] in K2.
      set (M1 := wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MATCH)) (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r)))
        in *.
      assert (HX1 : LXA v (mkW (iset_mode s MATCH) c r)).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu);
          cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold DISTEXT, HEAD; discriminate
                   | unfold DISTEXT, BAD; discriminate | unfold InflCtx6.live_mode, MATCH, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, MATCH, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact Z15 | rewrite Zfr by reflexivity; assumption ]. }
      assert (HV1 : LVARSA v (mkW (iset_mode s MATCH) c r) R1).
      { unfold LVARSA. cbn [w_r]. split; [exact Z17|].
        split; [rewrite Zfr by reflexivity; exact V23 | rewrite Zfr by reflexivity; exact V5]. }
      assert (C512' : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { subst M1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. try cwo1. assumption. }
      assert (MF1 : InflA_Match3.match_facts (iaU v) (iset_mode s MATCH) c r).
      { unfold InflA_Match3.match_facts.
        cbn [is_sane is_length is_offset is_whave is_wsize is_wnext is_window iset_mode].
        change (InflCtx6.cv_WN (iaU v)) with WN. change (InflCtx6.cv_NI (iaU v)) with NI.
        change (InflCtx6.cv_NO (iaU v)) with NO.
        assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
        rewrite E0 in Hoe. change (2 ^ 0) with 1 in Hoe.
        split; [exact Hsane|]. split; [lia|]. split; [lia|]. split; [exact Hwh|]. split; [exact Hwn|].
        split; [exact Hwl|]. split; [exact Hws'|]. split; [exact Hwb|]. split; [exact RI | exact CI]. }
      destruct (match_coreA v C RNG FP (iset_mode s MATCH) c r R1 M1 eq_refl K2 HX1 HF1 HV1 C512' MF1)
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1).
      { subst M1. apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MATCH))); mfw. }
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW (iset_mode s MATCH) c r) M M1 _ R' M' pc' HPOST);
          [split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
      + exact (res_frameN_chain v (mkW s c r) (mkW (iset_mode s MATCH) c r) M M1 _ M' HFR MFN).
    - assert (Hex1 : 1 <= is_extra s <= 15) by lia.
      assert (HMN : LMEMAN v (mkW s c r) M) by exact (LMEMAN_of v _ _ HM).
      destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
      + (* enough bits: the tail *)
        assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r))
          by (unfold NEEDBITS; apply needbits_k_done; cbn [w_r]; exact GE).
        iv16; rewrite (DX.arm_DISTEXT_run s c r c r ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rhold).
        pose proof (ide_skip M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG) as T1.
        feed T1 FS HM.
        destruct T1 as (R1 & Ms1 & K15 & K13 & K14 & Kfr).
        destruct (de_finA s c r R1 M Hm HD E0 GE HMN HX
                    ltac:(unfold LFIXLA; repeat split; rewrite Kfr by reflexivity; assumption)
                    C512 K15 K13 K14 ltac:(rewrite Kfr by reflexivity; exact G12)
                    ltac:(rewrite Kfr by reflexivity; exact V23))
          as (R' & M' & pc' & Ms2 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
      + (* the pull loop *)
        pose proof (ide_head M R FA S (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG) as TH.
        feed TH FS HM.
        destruct TH as (R1 & Ms1 & H11 & H5 & H16 & H14 & H13 & H17 & H28 & H7 & Hfr1).
        pose proof (la_retc _ _ _ HM) as C264r. cbn [w_r] in C264r.
        assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r mod 2 ^ 64)).
        { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact C264r |].
          change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
        assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        assert (G12' : getr R1 12 = zw (is_extra s)) by (rewrite Hfr1 by reflexivity; exact G12).
        assert (G23' : getr R1 23 = zw (ir_hold r)) by (rewrite Hfr1 by reflexivity; exact V23).
        assert (G21' : getr R1 21 = zw SHB) by (rewrite Hfr1 by reflexivity; exact F21).
        assert (G9' : getr R1 9 = zw FA) by (rewrite Hfr1 by reflexivity; exact F9).
        destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
        * (* nothing to pull: the leave *)
          assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r))
            by (unfold NEEDBITS; exact (nb_leave 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia) H0)).
          iv16; rewrite (DX.arm_DISTEXT_leave s c r _ E0 HN).
          pose proof (ide_dry M R1 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG) as TD.
          assert (H13z : getr R1 13 = zw 0) by (rewrite H13, H0; reflexivity).
          feed TD FS HM.
          destruct TD as (R2 & Ms2 & D5 & D17 & D26 & Dfr).
          unfold de_dry_mem in Ms2. rewrite H0, Z.add_0_r in Ms2.
          set (MD := wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
          pose proof (lmemA_next v (mkW s c r) r M C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HMD.
          cbn [wset_r w_s w_c w_r] in HMD. fold MD in HMD.
          assert (MFD : MFRAMEAN v (ir_put r) (ir_put r) M MD) by (subst MD; mfw).
          destruct (de_leaveA s c r r R2 M MD HMD HX
                      ltac:(unfold LFIXLA; repeat split; rewrite Dfr, Hfr1 by reflexivity; assumption)
                      ltac:(unfold LVARSA; cbn [w_r];
                            split; [rewrite D17, H0; reflexivity|];
                            split; [rewrite Dfr, Hfr1 by reflexivity; exact V23|];
                            rewrite D5, H0, Z.mul_0_r, Z.add_0_r; reflexivity)
                      ltac:(rewrite D26; apply zw_neg_mod) eq_refl MFD)
            as (HPOST & HFR).
          exists R2, MD, pca_leave. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] |].
          split; [exact HPOST | exact HFR].
        * (* the first byte *)
          pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _). specialize (Zi ltac:(lia)).
          pose proof (ia_am v C) as (_ & _ & _ & _ & _ & AmI4 & _).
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
          assert (HMN1 : LMEMAN v (mkW s c r1) M)
            by (exact (lmemAN_of_rset s c r r1 M HM eq_refl eq_refl eq_refl eq_refl)).
          assert (HX1 : LXA v (mkW s c r1)) by (exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)).
          assert (HD1 : DX.distext_facts (iaU v) s c r1).
          { unfold DX.distext_facts. change (InflCtx6.cv_WN (iaU v)) with WN.
            change (InflCtx6.cv_NI (iaU v)) with NI. change (InflCtx6.cv_NO (iaU v)) with NO.
            assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
            rewrite Z.shiftl_1_l.
            exact (conj Hsane (conj Hlen (conj Hoff (conj Hex (conj Hoe (conj Hback (conj Hwh (conj Hwn (conj Hwl
                     (conj Hws' (conj Hwb (conj RI1 CI)))))))))))). }
          assert (I47 : I0 + NI <= 2 ^ 47) by (clear - AmI4; unfold LayoutA.amem_rng, SHB, HIGHMEM_LO in AmI4; lia).
          assert (FpI : rng RNG I0 NI) by exact (ia_fpI4 v RNG FP C ltac:(lia)).
          pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
          destruct (Z_lt_le_dec (ir_bits r + 8) (is_extra s)) as [B8|B8].
          -- (* back to the head *)
             pose proof (ide_step_h M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                           (arr_get (ic_input c) (ir_next r)) I0 NI RNG) as TS.
             feed TS FS HM.
             destruct TS as (R2 & Ms2 & S11 & S5 & S15 & S16 & S14 & S13 & S23 & Sfr).
             destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
             ++ (* then nothing to pull: the leave *)
                assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r1)).
                { unfold NEEDBITS.
                  rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                             ltac:(cbn [w_r]; lia)), Ep.
                  exact (nb_leave 6 (is_extra s) (mkW s c r1) ltac:(cbn [w_r]; lia) H1). }
                iv16; rewrite (DX.arm_DISTEXT_leave s c r _ E0 HN).
                pose proof (ide_dry M R2 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG) as TD.
                assert (S13z : getr R2 13 = zw 0) by (rewrite S13; f_equal; lia).
                assert (S9 : getr R2 9 = zw FA) by (rewrite Sfr by reflexivity; exact G9').
                assert (S28 : getr R2 28 = zw (ir_bits r)) by (rewrite Sfr by reflexivity; exact H28).
                assert (S7 : getr R2 7 = zw (ir_have r)) by (rewrite Sfr by reflexivity; exact H7).
                feed TD FS HM.
                destruct TD as (R3 & Ms3 & D5 & D17 & D26 & Dfr).
                unfold de_dry_mem in Ms3.
                replace (I0 + ir_next r + ir_have r) with (I0 + ir_next r1) in Ms3 by lia.
                set (MD := wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
                pose proof (lmemA_next v (mkW s c r) r1 M C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia))
                  as HMD.
                cbn [wset_r w_s w_c w_r] in HMD. fold MD in HMD.
                assert (MFD : MFRAMEAN v (ir_put r) (ir_put r) M MD) by (subst MD; mfw).
                destruct (de_leaveA s c r r1 R3 M MD HMD HX1
                            ltac:(unfold LFIXLA; repeat split; rewrite Dfr, Sfr, Hfr1 by reflexivity; assumption)
                            ltac:(unfold LVARSA; cbn [w_r];
                                  split; [rewrite D17, H1; reflexivity|];
                                  split; [rewrite Dfr, S23, Ehold by reflexivity; reflexivity|];
                                  rewrite D5, Ebits; f_equal; lia)
                            ltac:(rewrite D26; apply zw_neg_mod) eq_refl MFD)
                  as (HPOST & HFR).
                exists R3, MD, pca_leave.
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
                assert (S11' : getr R2 11 = zw (I0 + ir_next r1)) by (rewrite S11; f_equal; lia).
                assert (S5' : getr R2 5 = zw (I0 + ir_next r1)) by (rewrite S5; f_equal; lia).
                assert (S16' : getr R2 16 = zw (ir_bits r1)) by (rewrite S16, Ebits; reflexivity).
                assert (S14' : getr R2 14 = zw (ir_bits r1)) by (rewrite S14, Ebits; reflexivity).
                assert (S13' : getr R2 13 = zw (ir_have r1)) by (rewrite S13, Ehave; reflexivity).
                assert (S23' : getr R2 23 = zw (ir_hold r1)) by (rewrite S23, Ehold; reflexivity).
                assert (S17 : getr R2 17 = zw (is_extra s)) by (rewrite Sfr by reflexivity; exact H17).
                assert (S21 : getr R2 21 = zw SHB) by (rewrite Sfr by reflexivity; exact G21').
                pose proof RG1 as (_ & _ & _ & Rb1 & Rh1 & _). cbn [w_r] in Rb1, Rh1.
                pose proof (ide_step_e M R2 (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (is_extra s)
                              (arr_get (ic_input c) (ir_next r1)) I0 NI RNG) as TE.
                feed TE FS HM.
                destruct TE as (R3 & Ms3 & T11 & T5 & T15 & T16 & T14 & T13 & T23 & Tfr).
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
                            (lmemAN_of_rset s c r r2 M HM eq_refl eq_refl eq_refl eq_refl)
                            (LXA_rset v (mkW s c r) r2 HX eq_refl eq_refl eq_refl eq_refl)
                            ltac:(unfold LFIXLA; repeat split; rewrite Tfr, Sfr, Hfr1 by reflexivity; assumption) C512
                            ltac:(rewrite T15, Enext2; f_equal; lia) ltac:(rewrite T13, Ehave2; reflexivity)
                            ltac:(rewrite T14, Ebits2; reflexivity)
                            ltac:(rewrite Tfr, Sfr by reflexivity; exact G12') ltac:(rewrite T23, Ehold2; reflexivity))
                  as (R' & M' & pc' & Ms4 & HPOST & HFR).
                exists R', M', pc'.
                split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                          eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
                split.
                ** apply (arm_postA_chainD v (mkW s c r) (mkW s c r2) M M _ R' M' pc' HPOST);
                     [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
                ** exact (res_frameN_chain v (mkW s c r) (mkW s c r2) M M _ M' HFR (MFRAMEAN_refl v _ M)).
          -- (* the first byte is enough: the tail *)
             pose proof (ide_step_e M R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                           (arr_get (ic_input c) (ir_next r)) I0 NI RNG) as TE.
             feed TE FS HM.
             destruct TE as (R2 & Ms2 & S11 & S5 & S15 & S16 & S14 & S13 & S23 & Sfr).
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r1)).
             { unfold NEEDBITS. rewrite <- Ep.
               apply (nb_pull 7 (is_extra s) (mkW s c r)); cbn [w_r]; [lia | exact H0 | rewrite Ep; cbn [w_r]; lia]. }
             pose proof RG1 as (_ & _ & _ & Rb1 & Rh1 & _). cbn [w_r] in Rb1, Rh1.
             iv16; rewrite (DX.arm_DISTEXT_run s c r c r1 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rh1).
             destruct (de_finA s c r1 R2 M Hm HD1 E0 ltac:(lia) HMN1 HX1
                         ltac:(unfold LFIXLA; repeat split; rewrite Sfr, Hfr1 by reflexivity; assumption) C512
                         ltac:(rewrite S15, Enext; f_equal; lia) ltac:(rewrite S13, Ehave; reflexivity)
                         ltac:(rewrite S14, Ebits; reflexivity)
                         ltac:(rewrite Sfr by reflexivity; exact G12') ltac:(rewrite S23, Ehold; reflexivity))
               as (R' & M' & pc' & Ms3 & HPOST & HFR).
             exists R', M', pc'.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
             split.
             ++ apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST);
                  [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ M)].
             ++ exact (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HFR (MFRAMEAN_refl v _ M)).
  Qed.
End DeA.

Theorem distext_armA_L : arm_stmtA_LN DISTEXT.
Proof.
  intros v RNG w R M NPw C FP Hm HE HP.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) DISTEXT) with (arm_DISTEXT ivar_16).
  pose proof (DX.distext_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  destruct HE as (HM & HX & HF & HV & C512).
  pose proof (ia_open v RNG _ M C FP HM) as OP.
  destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
  pose proof (isl_extra s6a_segs IA_LENFIX IA_DISTFIX M (ca_S v) _ _ Msc) as CEX. cbn [iset_head is_extra] in CEX.
  pose proof HD as (_ & _ & _ & Hex & _).
  pose proof (ide_entry M R (fa_ofA (ca_sp v)) (ca_S v) (is_extra s) RNG) as TE.
  repeat match type of TE with
         | ?P -> _ => specialize (TE ltac:(solve [ assumption | lia
                                                | apply FS; unfold ia_fslots; cbn [In];
                                                  repeat (first [left; reflexivity | right]) ]))
         end.
  destruct TE as (R1 & Ms1 & G12 & Gfr).
  destruct (de_bodyA v C RNG FP s c r R1 M Hm HD HM HX
              ltac:(unfold LFIXLA; repeat split; rewrite Gfr by reflexivity; assumption)
              ltac:(unfold LVARSA; cbn [w_r]; pose proof HV as (V17 & V23 & V5); cbn [w_r] in V17, V23, V5;
                    repeat split; rewrite Gfr by reflexivity; assumption) C512 G12 N4)
    as (R' & M' & pc' & Ms2 & HPOST & HFR).
  exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
  rewrite <- ide_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
Qed.

Theorem distext_armA_N : InflArmN6a.arm_stmtAN DISTEXT.
Proof. exact (arm_stmtAN_of_LN DISTEXT distext_armA_L). Qed.
Theorem distext_armA : InflCtx6a.arm_stmtA DISTEXT.
Proof. exact (InflArmN6a.arm_stmtA_of_N DISTEXT distext_armA_N). Qed.

End FXG.
