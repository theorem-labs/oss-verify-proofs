(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzExt4.v (md5 4c1128fd), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*        (E12, 2026-10-30): the EXTRA arm (inflate + 0x14b8) assembled from InflGzExt1 / 2 / 3, chained into NAME's
   code (InflGzName3.arm_NAME_core) where EXTRA's code falls through + 0x17a4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzHcrc3p InflGzComMp InflGzName3p InflGzExtMp InflGzExt1p InflGzExt2p InflGzExt3p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma hc_sr_length : forall s, SRNGq s -> 0 <= is_length s < 2 ^ 32.
Proof. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Section ArmEXTRA.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** length := 0, mode := NAME on (s, r) at memory M (the stores of + 0x1794), then NAME's code *)
  Lemma ex_to_name : forall v s0 c0 r0 M0 s c r R M, ictx v ->
    is_mode s = EXTRA -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> same_blocks s0 s -> ir_put r = ir_put r0 ->
    MFRAME v (ir_put r0) (ir_put r0) M0 M ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c)))
                         (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)) s6p_rom)
        (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s0 c0 r0) M0 (arm_NAME (mkW (iset_mode (iset_length s 0) NAME) c r)) R' M' pc'.
  Proof.
    intros v s0 c0 r0 M0 s c r R M C Hmode Hhd Hck SB Ep HF0 HM HRC HX HF HV RI CI HN4.
    pose proof HX as HX0. open_lx HX0. open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)).
    set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16186)).
    assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM1 : LMEM v (mkW (iset_mode (iset_length s 0) NAME) c r) M1).
    { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Ma (cv_S v) _ _ NAME (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC1 : RETC v (mkW (iset_mode (iset_length s 0) NAME) c r) M1) by (subst M1 Ma; retc_tower C HRC).
    assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) NAME) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
    destruct (arm_NAME_core ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) NAME) c r R M1 C eq_refl Hhd Hck HM1 HRC1 HX1 HF HV RI CI HN4)
      as (R' & M' & pc' & Hms & HP).
    exists R', M', pc'. split; [exact Hms|].
    apply (arm_post_chain v (mkW s0 c0 r0) (mkW (iset_mode (iset_length s 0) NAME) c r) M0 M1); [| | exact HP].
    { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s 0) NAME)) with (is_self_blk s).
      change (is_window_blk (iset_mode (iset_length s 0) NAME)) with (is_window_blk s).
      change (is_wbits (iset_mode (iset_length s 0) NAME)) with (is_wbits s). exact SB. }
    cbn [w_r]. rewrite Ep. subst M1 Ma.
    apply (MFRAME_store v (ir_put r0) (ir_put r0) (ir_put r0)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r0) (ir_put r0) (ir_put r0)); [exact HF0 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  Lemma arm_EXTRA_core : forall v s c r R M, ictx v ->
    is_mode s = EXTRA -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_EXTRA (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr HM HRC HX HF HV RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [F0 | F1].
    - (* FEXTRA clear *)
      rewrite (arm_EXTRA_skip_run s c r F0).
      destruct (ex_skip v C s c r R M F0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (ex_to_name v s c r M s c r R1 M C Hmode Hhd Hck (same_blocks_refl s) eq_refl (MFRAME_refl v _ M)
                  HM HRC HX HF1 HV1 RI CI HN4) as (R' & M' & pc' & Hms2 & HP).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
    - destruct (Z.eq_dec (ex_copy s r) 0) as [K0 | K1].
      + rewrite (arm_EXTRA_zero_run s c r F1 K0).
        destruct (Z.eq_dec (is_length s) 0) as [L0 | L1].
        * (* nothing to take, and the field is done: NAME *)
          rewrite L0. cbn [Z.eqb negb].
          destruct (ex_zname v C s c r R M F1 L0 HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
          destruct (ex_to_name v s c r M s c r R1 M C Hmode Hhd Hck (same_blocks_refl s) eq_refl (MFRAME_refl v _ M)
                      HM HRC HX HF1 HV1 RI CI HN4) as (R' & M' & pc' & Hms2 & HP).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP].
        * (* no input: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          assert (H0 : ir_have r = 0) by (unfold ex_copy in K0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
          destruct (ex_zleave v C s c r R M F1 H0 L1 Hlr HM HRC HF HV RI) as (R1 & Hms1 & HL1).
          exists R1, M, pc6p_leave. split; [exact Hms1|].
          cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
          split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* copy bytes taken *)
        rewrite (arm_EXTRA_copy_run s c r F1 K1).
        assert (Hcp : 0 < ex_copy s r <= ir_have r /\ ex_copy s r <= is_length s)
          by (unfold ex_copy in *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        destruct (ex_pre v C s c r R M F1 K1 Hhd Hlr HM HF HV RI) as (R1 & Hms1 & HE1 & G12).
        set (copy := ex_copy s r) in *.
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        rewrite ex_s1_length, wrap32_id by lia.
        set (s1 := cm_s1 s c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1l : is_length s1 = is_length s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1; unfold cm_s1, same_blocks; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
        assert (Ex : ex_s1 s c r copy = iset_length s1 (is_length s - copy)).
        { unfold ex_s1. change (cm_s1 s c r copy) with s1. rewrite Es1l, wrap32_id by lia. reflexivity. }
        rewrite Ex.
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R2 M2,
                   msteps DPImg.psegs (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M2 s6p_rom)
                   /\ EXR v r copy R2 /\ LMEM v (mkW s1 c r) M2 /\ RETC v (mkW s1 c r) M2
                   /\ MFRAME v (ir_put r) (ir_put r) M M2 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s) eqn:Hon.
          - exact (ex_crc v C ROM ROMok CRC s c r copy R1 M Hon Hc Hwr Hck HM HRC RI CI HE1 G12 HN4).
          - destruct (ex_nocrc v C s c r copy R1 M Hon HM RI Hwr ltac:(clear - Hc Rhv0 Rnh Rnx0 CI0; lia) HE1 G12) as (R2 & Hms2 & HE2).
            assert (Es : s1 = s) by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R2, M. split; [exact Hms2|]. split; [exact HE2|]. split; [exact HM|]. split; [exact HRC|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R2 & M2 & Hms2 & HE2 & HM2 & HRC2 & HF2 & Hck2).
        assert (HM2r : LMEM v (mkW s1 c r1) M2) by (apply (LMEM_regs v s1 c r c r1 M2 HM2); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec (is_length s) copy) as [LE | LN].
        * (* the field is done: length := 0, NAME *)
          rewrite LE, Z.sub_diag. cbn [Z.eqb negb].
          destruct (ex_post_name v C s1 c r copy R2 M2 Hc ltac:(rewrite Es1l; exact LE) HM2 RI HE2) as (R3 & M3 & Hms3 & EM3 & HF3 & HV3).
          set (Ma := wbytes M2 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
          assert (HMa : LMEM v (mkW (iset_length s1 0) c r1) Ma).
          { apply (LMEM_store_scalar v C s1 c r1 _ M2 108 _ HM2r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M2 (cv_S v) _ s1 0 (lm_sc _ _ _ HM2r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRCa : RETC v (mkW (iset_length s1 0) c r1) Ma) by (subst Ma; retc_tower C HRC2).
          assert (HXa : LX v (mkW (iset_length s1 0) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | (change (live_mode (is_mode s1)); rewrite Es1m; exact Xlive) | (change (bk_ok (is_mode s1) (is_back s1)); rewrite Es1m, Es1k; exact Xbk)]. }
          assert (HFa : MFRAME v (ir_put r) (ir_put r) M Ma).
          { subst Ma. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
          assert (SBa : same_blocks s (iset_length s1 0)).
          { unfold same_blocks in *. change (is_self_blk (iset_length s1 0)) with (is_self_blk s1).
            change (is_window_blk (iset_length s1 0)) with (is_window_blk s1). change (is_wbits (iset_length s1 0)) with (is_wbits s1). exact SB1. }
          destruct (ex_to_name v s c r M (iset_length s1 0) c r1 R3 Ma C ltac:(change (is_mode s1 = EXTRA); rewrite Es1m; exact Hmode)
                      Hhd Hck2 SBa eq_refl HFa HMa HRCa HXa HF3 HV3 RI1 CI ltac:(rewrite E1n; clear - HN4 Hc; lia))
            as (R' & M' & pc' & Hms4 & HP).
          exists R', M', pc'. split; [|exact HP].
          eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [| exact Hms4].
          rewrite EM3 in Hms3. exact Hms3.
        * (* the field goes on: leave *)
          assert (LN' : is_length s - copy <> 0) by (clear - LN Hcp; lia).
          rewrite (proj2 (Z.eqb_neq _ _) LN'). cbn [negb].
          destruct (ex_post_leave v C s1 c r copy R2 M2 Hc ltac:(rewrite Es1l; clear - LN Hcp Hlr; lia) HM2 HRC2 RI HE2) as (R3 & M3 & Hms3 & EM3 & HL3).
          rewrite Es1l in EM3.
          assert (HM3 : LMEM v (mkW (iset_length s1 (is_length s - copy)) c r1) M3).
          { rewrite EM3. apply (LMEM_store_scalar v C s1 c r1 _ M2 108 _ HM2r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M2 (cv_S v) _ s1 (is_length s - copy) (lm_sc _ _ _ HM2r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          exists R3, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
          cbn [arm_post w_r]. split; [reflexivity|]. split.
          -- split; [exact HM3|]. split.
             ++ apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
                  first [exact Xret | exact Xmsg | (change (live_mode (is_mode s1)); rewrite Es1m; exact Xlive) | (change (bk_ok (is_mode s1) (is_back s1)); rewrite Es1m, Es1k; exact Xbk)].
             ++ split; [| exact HL3].
                unfold same_blocks in *. cbn [w_s]. change (is_self_blk (iset_length s1 (is_length s - copy))) with (is_self_blk s1).
                change (is_window_blk (iset_length s1 (is_length s - copy))) with (is_window_blk s1).
                change (is_wbits (iset_length s1 (is_length s - copy))) with (is_wbits s1). exact SB1.
          -- rewrite EM3. change (ir_put r1) with (ir_put r).
             apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF2 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  Theorem arm_EXTRA_sim : arm_stmt0N EXTRA.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) EXTRA) with arm_EXTRA.
    change (arm6p_pc EXTRA) with (addr! (AddrP.f_inflate + 0xf6c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_EXTRA_core v s c r R M C Hmode HD0 (hc_sr_check s SR) (hc_sr_length s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmEXTRA.
End FXG.
