(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (4) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_MtA2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the MATCH arm statement
   (InflA_LenWa.arm_stmtA_L MATCH, hence InflCtx6a.arm_stmtA MATCH), the twin of                               , over
   J6U/InflA_Match2.arm_MATCH_eq (msel / mclamp) and InflA_Mt1a's walks:
   - left = 0: iamt_leave to inf_leave (arm_postA's ALeave);
   - too far back (whave < offset - copy; sane is 1): iamt_pre_bad, strm->msg and mode := BAD (lmemA_next, lmemA_msg,
     lmemA_upd_mode), then ia_head_entryN;
   - from the output or the window: iamt_pre_out / iamt_pre_win, then InflA_MtA1a.mt_tailA. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6 InflA_Match2 InflA_Match3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Mt1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Mt2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_MtA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

Section MtArm.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma match_coreA : forall s c r R M,
    is_mode s = MATCH -> LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> InflA_Match3.match_facts (iaU v) s c r ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_MATCH ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_MATCH ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HMN HX HF HV C504 HD.
    pose proof HD as HD0. destruct HD0 as (Hsane & Hlen & Hoff & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    change (InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    InflArmLib6.open_rinv RI. InflArmLib6.open_cinv CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & Am_P & Am_W & _).
    assert (HWB47 : 0 <= WB < 2 ^ 47).
    { destruct (Z.eq_dec WN 0) as [E|E]; [clear - CW3 E; lia|].
      assert (W1 : 0 < WN) by (clear - CW3 E; lia). specialize (Am_W W1).
      clear - Am_W CW1 W1. unfold amem_rng, SHB, HIGHMEM_LO in Am_W. lia. }
    assert (HWNb : WN < 2 ^ 31) by (clear - CW3; lia).
    clear CW3 Am_W.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (isl_offset s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as COF. cbn [iset_head is_offset] in COF.
    pose proof (isl_whave s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWH. cbn [iset_head is_whave] in CWH.
    pose proof (isl_wnext s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWN. cbn [iset_head is_wnext] in CWN.
    pose proof (isl_wsize s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWS. cbn [iset_head is_wsize] in CWS.
    pose proof (isl_sane s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CSN. cbn [iset_head is_sane] in CSN.
    rewrite Hsane in CSN.
    pose proof (isl_window s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWB. cbn [q_window] in CWB.
    pose proof (la_putc _ _ _ HM) as C448. cbn [w_r ir_put irset_next] in C448.
    pose proof (la_outc _ _ _ HM) as C376. cbn [w_r ir_out irset_next] in C376.
    assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
    { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
      change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
    assert (H22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
    assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    iv16; rewrite (InflA_Match2.arm_MATCH_eq s c r Hsane) by lia.
    destruct (Z.eq_dec (ir_left r) 0) as [L0|L0].
    - (* left = 0: to inf_leave *)
      rewrite (proj2 (Z.eqb_eq _ _) L0).
      destruct (iamt_leave M R FA S ZP P0 NO (ir_put r) (ir_left r) (ir_ret r mod 2 ^ 64) RNG F9 V30 F25 FA0
                  ltac:(lia) ltac:(lia) CP1 ltac:(lia) Rpt0 ltac:(lia) Rpl Hret AmF AmZ ZZ C296 ltac:(fsl FS)
                  Rf Rz Rzsh L0)
        as (R' & Ms & G27 & Gf).
      exists R', M, pca_leave. split; [exact Ms|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split.
        * unfold loop_postA. split; [exact HMN|]. split; [exact HX|].
          split; [exact (same_blocksA_refl s)|].
          unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; rewrite !Gf by reflexivity; exact HF|].
          split; [unfold LVARSA; cbn [w_r]; rewrite !Gf by reflexivity; exact HV|].
          cbn [w_r]. rewrite G27. apply zw_neg_mod.
        * exact (MFRAMEA_refl v _ M).
      + cbn [res_frameN]. exact (MFRAMEAN_refl v _ M).
    - rewrite (proj2 (Z.eqb_neq _ _) L0).
      assert (HNO : 0 < NO) by lia.
      assert (HS2 : 0 < S < 2 ^ 47) by lia.
      assert (HZ2 : 0 < ZP < 2 ^ 47) by lia.
      assert (Hnx : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
      assert (Hout : 0 <= ir_out r - ir_left r < 2 ^ 31 /\ ir_out r < 2 ^ 32) by lia.
      assert (Hl2 : 1 <= ir_left r < 2 ^ 31) by lia.
      assert (Hpp : is_offset s <= P0 + ir_put r < 2 ^ 63) by (pose proof (ia_o_P v C HNO); lia).
      assert (Hlen2 : 0 <= is_length s < 2 ^ 31) by lia.
      assert (Hwin : 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s /\ is_wsize s < 2 ^ 31).
      { assert (X : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws. lia. }
      assert (C208 : cell s6a_segs M (FA + 200) 8 (S + 112)) by fsl FS.
      assert (C152 : cell s6a_segs M (FA + 152) 8 (S + 76)) by fsl FS.
      assert (C144 : cell s6a_segs M (FA + 48) 8 (S + 80)) by fsl FS.
      assert (C136 : cell s6a_segs M (FA + 160) 8 (S + 7160)) by fsl FS.
      assert (C128 : cell s6a_segs M (FA + 40) 8 (S + 88)) by fsl FS.
      assert (C256 : cell s6a_segs M (FA + 248) 8 (S + 72)) by fsl FS.
      assert (C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48)) by fsl FS.
      assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
      assert (W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None)
        by (intros x Hx; apply WW; left; lia).
      assert (W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
        by (intros x Hx; apply WW; right; right; lia).
      assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
        by (intros x Hx; apply WW; right; left; lia).
      unfold InflA_Match2.msel. cbv zeta.
      destruct (Z.ltb_spec (ir_out r - ir_left r) (is_offset s)) as [LT|GE].
      + destruct (Z.ltb_spec (is_whave s) (is_offset s - (ir_out r - ir_left r))) as [BW|BW].
        * (* too far back: msg, mode := BAD, the head *)
          destruct (iamt_pre_bad M R FA S ZP (I0 + ir_next r) (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                      (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB RNG F9 V30 F7 F28 V21 H22' F25 FA0 HS2
                      HZ2 Hnx Hoff Hout Hl2 Hpp Hlen2 Hwin HWB47 DSF DZF DZS AmF AmS AmZ ZS ZZ C208 C376 C448 C152
                      C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8 Rf Rs Rsh Rz Rzsh
                      LT BW)
            as (R1 & Ms1 & B7 & Bfr).
          cbv beta iota.
          pose proof (lmemA_next v (mkW s c (irset_next r n0)) r M C HM eq_refl eq_refl eq_refl ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
          cbn [wset_r] in K1.
          pose proof (lmemA_msg v (mkW s c r) _ MSG_invalid_distance_too_far_back IA_MSG_FB C K1
                        ltac:(cbn [w_r]; lia) ltac:(right; vm_compute; left; reflexivity)) as K2.
          cbn [wset_c w_s w_c w_r] in K2.
          pose proof (lmemA_upd_mode v (mkW s (icset_msg c MSG_invalid_distance_too_far_back) r) _ BAD C K2
                        ltac:(cbn [w_r]; lia)) as K3.
          cbn [wset_s w_s w_c w_r] in K3.
          assert (HX1 : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_distance_too_far_back) r)).
          { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ _ r HXu);
              cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_mode ic_msg icset_msg];
              try reflexivity; rewrite ?Hm.
            all: first [ reflexivity | exact Xret
                       | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_distance_too_far_back; lia end
                       | unfold MATCH, HEAD; discriminate | unfold MATCH, BAD; discriminate
                       | unfold InflCtx6.live_mode, BAD, SYNC; discriminate
                       | unfold InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
          assert (HF1 : LFIXA v R1).
          { unfold LFIXA. repeat split.
            all: first [ exact B7 | rewrite Bfr by reflexivity; assumption ]. }
          destruct (ia_head_entryN v C RNG (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_distance_too_far_back) r)
                      R1 _ FP K3 HX1 HF1
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V24)
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V26)
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V19)
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V30)
                      ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                      ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
            as (R2 & M2 & Ms2 & HE2 & MF2).
          assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
          { eapply MFRAMEAN_trans; [| exact MF2].
            apply (MFRAMEAN_trans v _ (ir_put r) _ _
                     (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (ZP + 48))
                             (Z_to_le_bytes 8 IA_MSG_FB))); [| mfw].
            apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))));
              mfw. }
          exists R2, M2, (pca_arm (is_mode (iset_mode s BAD))).
          split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
          split.
          -- cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
             split; [split; [reflexivity | split; reflexivity]|]. exact (MFRAMEAN_of v _ _ _ _ MFN).
          -- cbn [res_frameN w_r]. exact MFN.
        * (* from the window *)
          destruct (iamt_pre_win M R FA S ZP (I0 + ir_next r) (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                      (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB RNG F9 V30 F7 F28 V21 H22' F25 FA0 HS2
                      HZ2 Hnx Hoff Hout Hl2 Hpp Hlen2 Hwin HWB47 DSF DZF DZS AmF AmS AmZ ZS ZZ C208 C376 C448 C152
                      C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8 Rf Rs Rsh Rz Rzsh
                      LT BW)
            as (R1 & Ms1 & W13 & W14 & W17 & W27 & Wfr).
          assert (HWS : is_wsize s = WN).
          { assert (X : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws. clear - X Hwin BW LT. lia. }
          unfold mt_wsel, mt_clamp in W13, W14.
          destruct (Z.ltb_spec (is_wnext s) (is_offset s - (ir_out r - ir_left r))) as [WR|NW];
            cbn [fst snd] in W13, W14; cbv beta iota.
          -- set (cw := is_offset s - (ir_out r - ir_left r) - is_wnext s) in *.
             set (c0 := if is_length s <? cw then is_length s else cw) in *.
             pose proof (mt_tailA v C RNG FP s c r R M R1 (FWin (is_wsize s - cw)) c0 Hm HD HMN HX HF HV C504 L0
                           ltac:(subst c0; destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           ltac:(cbn [ffitsA]; unfold InflA_Match2.mclamp; destruct (Z.ltb_spec (ir_left r) c0); subst c0;
                                 destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           Wfr W13 W14 W17 W27) as T.
             cbv zeta in T.
             destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin (is_wsize s - cw), InflA_Match2.mclamp r c0))
               as [[[ob put'] fr'] c'] eqn:EM.
             destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
             exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
          -- set (cw := is_offset s - (ir_out r - ir_left r)) in *.
             set (c0 := if is_length s <? cw then is_length s else cw) in *.
             pose proof (mt_tailA v C RNG FP s c r R M R1 (FWin (is_wnext s - cw)) c0 Hm HD HMN HX HF HV C504 L0
                           ltac:(subst c0; destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           ltac:(cbn [ffitsA]; unfold InflA_Match2.mclamp; destruct (Z.ltb_spec (ir_left r) c0); subst c0;
                                 destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           Wfr W13 W14 W17 W27) as T.
             cbv zeta in T.
             destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin (is_wnext s - cw), InflA_Match2.mclamp r c0))
               as [[[ob put'] fr'] c'] eqn:EM.
             destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
             exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
      + (* from the output *)
        destruct (iamt_pre_out M R FA S ZP (I0 + ir_next r) (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                    (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB RNG F9 V30 F7 F28 V21 H22' F25 FA0 HS2
                    HZ2 Hnx Hoff Hout Hl2 Hpp Hlen2 Hwin HWB47 DSF DZF DZS AmF AmS AmZ ZS ZZ C208 C376 C448 C152
                    C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8 Rf Rs Rsh Rz Rzsh GE)
          as (R1 & Ms1 & O13 & O14 & O17 & O27 & Ofr).
        cbv beta iota.
        pose proof (mt_tailA v C RNG FP s c r R M R1 (FOut (ir_put r - is_offset s)) (is_length s) Hm HD HMN HX HF HV
                      C504 L0 ltac:(lia) ltac:(cbn [ffitsA]; lia) Ofr O13
                      ltac:(rewrite O14; cbn [faddrA]; f_equal; lia) O17 O27) as T.
        cbv zeta in T.
        destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FOut (ir_put r - is_offset s),
                              InflA_Match2.mclamp r (is_length s)))
          as [[[ob put'] fr'] c'] eqn:EM.
        destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
  Qed.
End MtArm.

Theorem match_armA_L : arm_stmtA_L MATCH.
Proof.
  intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) MATCH) with (arm_MATCH ivar_16).
  destruct HE as (HM & HX & HF & HV & C504).
  exact (match_coreA v C RNG FP s c r R M Hm (LMEMAN_of v _ _ HM) HX HF HV C504
           (InflA_Match3.match_facts_of_pinv (iaU v) s c r Hm HP)).
Qed.

Theorem match_armA : arm_stmtA MATCH.
Proof. exact (arm_stmtA_of_L MATCH match_armA_L). Qed.
End FXG.
