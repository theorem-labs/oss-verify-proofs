(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CpA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): COPY on the walk relation, the twin of                 's
   InflA_Copy.copy_core, over InflA_Cp1a's walks and J6U's model kit (InflA_Copy.arm_COPY_eq: copy_s / copy_c / copy_r,
   cmin). From +0x1200 with LMEMAN (frame 496 stale: STORED's code falls in there):
   - copy_zeroA: length = 0: frame 496 := next, mode := TYPE (lmemA_next, lmemA_upd_mode), then ia_head_entryN;
   - copy_leaveA: copy = 0: frame 496 := next, to pca_leave (arm_postA's ALeave);
   PART 1 (the no-copy cases); the call case (__asan_memcpy) comes in part 2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cp1a.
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

(** InflA_Copy's cmin is the min of length, have and left *)
Lemma cmin_min : forall s r, CP.cmin s r = Z.min (Z.min (is_length s) (ir_have r)) (ir_left r).
Proof.
  intros s r. unfold CP.cmin.
  destruct (Z.ltb_spec (ir_have r) (is_length s));
    [destruct (Z.ltb_spec (ir_left r) (ir_have r)) | destruct (Z.ltb_spec (ir_left r) (is_length s))]; lia.
Qed.

Section CpA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** length = 0: mode := TYPE, the head *)
  Lemma copy_zeroA : forall s c r R M,
    is_mode s = COPY -> is_length s = 0 -> RINV NI NO r ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ARun tt (mkW (iset_mode s TYPE) c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (@ARun unit tt (mkW (iset_mode s TYPE) c r)) M'.
  Proof using C FP.
    intros s c r R M Hm L0 RI HMN HX HF HV C504.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    rewrite L0 in CL.
    assert (C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; fsl FS).
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    (* 1.4: t5 is read in place (InflA_Cp1a's H22) *)
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    destruct (icp_zero M R FA S ZP (I0 + ir_next r) (ir_have r) (ir_left r) 0 RNG F9 V21 V24 V30 F28 F7 F25 F22' FA0
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C504 CL C456 C488
                ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh
                eq_refl)
      as (R1 & Ms1 & Z22 & Zfr).
    replace (BAD + -18) with TYPE in Ms1 by (unfold TYPE, BAD; reflexivity).
    (* the model's side: next written back, mode := TYPE *)
    pose proof (lmemA_next v (mkW s c (irset_next r n0)) r M C HM eq_refl eq_refl eq_refl
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
    cbn [wset_r] in K1.
    pose proof (lmemA_upd_mode v (mkW s c r) _ TYPE C K1 ltac:(cbn [w_r]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX1 : LXA v (mkW (iset_mode s TYPE) c r)).
    { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu);
        cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold COPY, HEAD; discriminate
                 | unfold COPY, BAD; discriminate | unfold InflCtx6.live_mode, TYPE, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, TYPE, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA. repeat split.
      all: first [ rewrite Z22, <- shadow_of_div; reflexivity | rewrite Zfr by reflexivity; assumption ]. }
    destruct (ia_head_entryN v C RNG (mkW (iset_mode s TYPE) c r) R1 _ FP K2 HX1 HF1
                ltac:(cbn [w_r]; rewrite Zfr by reflexivity; exact V24)
                ltac:(cbn [w_r]; rewrite Zfr by reflexivity; exact V26)
                ltac:(cbn [w_r]; rewrite Zfr by reflexivity; exact V19)
                ltac:(cbn [w_r]; rewrite Zfr by reflexivity; exact V30)
                ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, TYPE, MEM; lia)
                ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (R2 & M2 & Ms2 & HE2 & MF2).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
    { eapply MFRAMEAN_trans; [| exact MF2].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))));
        mfw. }
    exists R2, M2, (pca_arm (is_mode (iset_mode s TYPE))).
    split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    - cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity]|]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - cbn [res_frameN w_r]. exact MFN.
  Qed.

  (** copy = 0 (have or left is 0): to pca_leave, the C locals unchanged *)
  Lemma copy_leaveA : forall s c r R M,
    is_mode s = COPY -> 0 < is_length s <= 65535 -> (ir_have r = 0 \/ ir_left r = 0) -> RINV NI NO r ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ALeave (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (@ALeave unit (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HL HZ RI HMN HX HF HV C504.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RI as RI0. InflArmLib6.open_rinv RI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    assert (C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; fsl FS).
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
    { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
      change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
    assert (C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; fsl FS).
    assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    (* 1.4: t5 in place, the leave stores frame 504 (a temporary) and not next: LMEMAN stays at the stale n0 *)
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    assert (W504s : forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    destruct (icp_leave M R FA S ZP (I0 + ir_next r) (ir_have r) (ir_left r) (is_length s) (ir_ret r mod 2 ^ 64) RNG
                F9 V21 V24 V30 F28 F7 F25 F22' FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL Hret DSF
                AmF AmS AmZ ZS ZZ C504 CL C456 C296 C368 W504s Rf Rs Rsh Rz Rzsh HZ)
      as (R1 & Ms1 & L21 & L22 & L27 & Lfr).
    pose proof (lmemA_tmp v C (mkW s c (irset_next r n0)) M 504 ((S + 108) / 2 ^ 3 + 2147450880) HM ltac:(lia)
                  ltac:(right; right; right; lia) ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M
                    (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880))))
      by mfw.
    exists R1, (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880))), pca_leave.
    split; [exact Ms1|].
    split.
    - cbn [arm_postA]. split; [reflexivity|]. split.
      + unfold loop_postA. split; [exact (LMEMANS_of v (mkW s c r) _ (ex_intro _ n0 K1))|]. split; [exact HX|].
        split; [exact (same_blocksA_refl s)|].
        unfold LREGA_leave. split.
        * unfold LFIXLA. repeat split.
          all: first [ rewrite L22, <- shadow_of_div; reflexivity | rewrite Lfr by reflexivity; assumption ].
        * split.
          -- unfold LVARSA. cbn [w_r]. split; [exact L21|].
             split; [rewrite Lfr by reflexivity; exact V24|]. split; [rewrite Lfr by reflexivity; exact V26|].
             split; [rewrite Lfr by reflexivity; exact V19|]. rewrite Lfr by reflexivity; exact V30.
          -- cbn [w_r]. rewrite L27. apply zw_neg_mod.
      + cbn [w_r]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - cbn [res_frameN w_r]. exact MFN.
  Qed.
End CpA.
End FXG.
