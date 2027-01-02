(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Stored.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputHeadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputEntryA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputDistanceExtraA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Cp1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module CP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflA_Stored.InflA_Copy.

 
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

 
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
     
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    destruct (icp_zero M R FA S ZP (I0 + ir_next r) (ir_have r) (ir_left r) 0 RNG F9 V21 V24 V30 F28 F7 F25 F22' FA0
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS C504 CL C456 C488
                ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh
                eq_refl)
      as (R1 & Ms1 & Z22 & Zfr).
    replace (BAD + -18) with TYPE in Ms1 by (unfold TYPE, BAD; reflexivity).
     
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
