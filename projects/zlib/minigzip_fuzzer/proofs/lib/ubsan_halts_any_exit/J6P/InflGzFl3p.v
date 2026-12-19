(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzFl3.v (md5 8ee7bfdf), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*        (E12, 2026-10-30): the FLAGS arm (inflate + 0x3e0). After NEEDBITS(16): flags := hold; a method other than 8
   or a reserved flag goes BAD (back to the dispatch at + 0x170); else the header crc over hold's two bytes when it is
   on, INITBITS, mode := TIME, into TIME's loop at + 0x11e0 (InflGzTm3.arm_TIME_core0). The crc branch keeps the crc
   value a variable (A): the kernel never meets a concrete crc. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp InflGzLibp InflGzExl3p InflGzHcrc3p InflGzExt4p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCrcBp InflGzTm1p InflGzTm3p InflGzFlMp InflGzFl1p InflGzFl2p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the BAD paths' memory: flags := hold, msg, mode := BAD *)
Definition fl_mbad (v : icv) (M : word -> option byte) (h m : Z) : word -> option byte :=
  wbytes (wbytes (wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 h)) (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 (msg6p_addr m)))
    (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209).

Section ArmFLAGS.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** a BAD path from the dispatch at + 0x170 on *)
  Lemma fl_bad_post : forall v s c r R1 M h m, ictx v ->
    is_mode s = FLAGS -> -1 <= m <= 27 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> RINV (cv_NI v) (cv_NO v) r ->
    LFIX v R1 -> LVARS v (mkW s c r) R1 -> getr R1 26 = zw (cv_I0 v + ir_next r) ->
    exists R2,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 pc6p_disp) (fl_mbad v M h m) s6p_rom) (mkst R2 (Z_to_bv 64 (arm6p_pc BAD)) (fl_mbad v M h m) s6p_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode (fl_s1 s h) BAD) (icset_msg c m) r)) R2 (fl_mbad v M h m) (arm6p_pc BAD).
  Proof.
    intros v s c r R1 M h m C Hmode Hmr HM HRC HX RI HF1 HV1 H27.
    open_ictx C. pose proof HX as HX0. open_lx HX0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (fl_flags_mem v C s c r M h RI HM HRC) as (HM1 & HRC1 & HF1m).
    set (M1 := wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 h)) in *.
    set (c' := icset_msg c m).
    assert (HM2 : LMEM v (mkW (fl_s1 s h) c' r) (wbytes M1 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 (msg6p_addr m))))
      by (exact (LMEM_store_msg v C _ c r M1 m HM1 Hput)).
    set (M2 := wbytes M1 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 (msg6p_addr m))) in *.
    assert (HM3 : LMEM v (mkW (iset_mode (fl_s1 s h) BAD) c' r) (wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209))).
    { apply (LMEM_store_scalar v C _ c' r _ M2 8 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M2 (cv_S v) _ _ BAD (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    change (wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) with (fl_mbad v M h m) in HM3.
    pose proof (icset_msg_facts c m) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof HF1 as HF1'. unfold LFIX, INF_FRAME in HF1'. destruct HF1' as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
    destruct (disp6p v (iset_mode (fl_s1 s h) BAD) c' r R1 (fl_mbad v M h m) C HM3 G25 G31 G29 G24
                ltac:(cbn [is_mode iset_mode]; cbv [HEAD MEM BAD]; lia))
      as (R2 & Hms2 & G8 & G26' & Hfr2).
    exists R2. split; [exact Hms2|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [split; [reflexivity | split; reflexivity] |]].
    - split; [exact HM3|]. split; [unfold fl_mbad; fold M1; subst M2 M1; retc_tower C HRC|]. split.
      + assert (W8 : 8 <= is_wbits s).
        { destruct Xwbits as [[(_ & [XM | XM]) | XW] _]; [rewrite Hmode in XM; unfold FLAGS, HEAD in XM; lia | rewrite Hmode in XM; unfold FLAGS, BAD in XM; lia | lia]. }
        apply (LX_step8 v s c r (iset_mode (fl_s1 s h) BAD) c' r HX); try reflexivity;
          [live_mode_tac | exact W8 | | exact Xret | subst c'; rewrite E11; exact Hmr | bk_side].
        right; right; right. split; [exact (Xfg Hmode) | exact (swrap32_range h)].
      + unfold LREG_arm, LVARS in *; cbn [w_r w_s] in *. destruct HV1 as (V9 & V18 & V1 & V22 & V23 & V26).
        split; [| split; [| intros _; exact G8]].
        * unfold LFIX, INF_FRAME. repeat split; rewrite Hfr2 by reflexivity; assumption.
        * repeat split; first [rewrite Hfr2 by reflexivity; assumption | rewrite G26'; exact H27].
    - unfold fl_mbad. fold M1. subst M2 M1.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF1m | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.

  (** + 0x11cc .. TIME's loop, for the state s1 the field left (flags := hold, check maybe updated), mode := TIME *)
  Lemma fl_init_core : forall v s s1 c r R M1, ictx v ->
    is_mode s = FLAGS -> cv_hd v = 0 -> 0 <= is_check s1 < 2 ^ 64 -> 0 <= is_length s1 < 2 ^ 32 ->
    is_wrap s1 = is_wrap s -> is_wbits s1 = is_wbits s -> - 2 ^ 31 <= is_flags s1 < 2 ^ 31 -> is_havedict s1 = is_havedict s ->
    LMEM v (mkW s1 c r) M1 -> RETC v (mkW s1 c r) M1 -> LX v (mkW s c r) -> FLJM v r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xd20))) M1 s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s1 c r) M1 (arm_TIME (mkW (iset_mode s1 TIME) c (irset_bits (irset_hold r 0) 0))) R' M' pc'.
  Proof.
    intros v s s1 c r R M1 C Hmode Hhd Hck Hlr Ew Eb Hfl Eh HM HRC HX HJ RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    set (r2 := irset_bits (irset_hold r 0) 0).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (s2 := iset_mode s1 TIME).
    assert (W8 : 8 <= is_wbits s).
    { destruct Xwbits as [[(_ & [XM | XM]) | XW] _]; [rewrite Hmode in XM; unfold FLAGS, HEAD in XM; lia | rewrite Hmode in XM; unfold FLAGS, BAD in XM; lia | lia]. }
    assert (HX2 : LX v (mkW s2 c r2)).
    { apply (LX_step8 v s c r s2 c r2 HX); subst s2; try reflexivity;
        [exact Ew | exact Eb | live_mode_tac | exact W8 | | exact Xret | exact Xmsg | exact Eh | bk_side].
      right; right; right. split; [change (is_wrap s1 = 2 \/ is_wrap s1 = 3 \/ is_wrap s1 = 6 \/ is_wrap s1 = 7); rewrite Ew; exact (Xfg Hmode) | exact Hfl]. }
    destruct (gz_mode_mem v C s1 c r M1 TIME RI HM HRC) as (HM2 & HRC2 & HF2).
    change (Z_to_le_bytes 4 TIME) with (Z_to_le_bytes 4 16182) in HM2, HRC2, HF2.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16182)) in *.
    destruct (fl_init v C s1 c r R M1 HM RI HJ) as (R1 & Hms1 & HF1i & HV1i).
    destruct (arm_TIME_core0 ROM ROMok CRC CRCN v s2 c r2 R1 M2 C eq_refl Hhd Hck Hlr ltac:(subst r2; cbn; lia) HM2 HRC2 HX2 HF1i HV1i RI2 CI
                ltac:(subst r2; irnorm; exact HN4))
      as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_chain v (mkW s1 c r) (mkW s2 c r2) M1 M2); [subst s2; apply same_blocks_mode | exact HF2 | exact HP].
  Qed.

  (** method 8, no reserved flags: + 0x7b4 .. TIME's loop *)
  Lemma fl_ok_core : forall v s c r R M, ictx v ->
    is_mode s = FLAGS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    Z.land (ir_hold r) 255 = 8 -> Z.land (ir_hold r) 57344 = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> FLJE v c r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x384))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r)) TIME) c (irset_bits (irset_hold r 0) 0))) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr Hm Hf HM HRC HX HJ RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    destruct (fl_flags_mem v C s c r M (ir_hold r) RI HM HRC) as (HM1 & HRC1 & HF1).
    set (M1 := wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 (ir_hold r))) in *.
    assert (SB1 : same_blocks s (fl_s1 s (ir_hold r))) by (split; [reflexivity | split; reflexivity]).
    assert (Hon : hcrc_on (fl_s1 s (ir_hold r)) = negb (Z.land (ir_hold r) 512 =? 0) && negb (Z.land (is_wrap s) 4 =? 0)).
    { unfold hcrc_on. change (is_flags (fl_s1 s (ir_hold r))) with (swrap32 (ir_hold r)).
      change (is_wrap (fl_s1 s (ir_hold r))) with (is_wrap s). rewrite land_swrap32 by lia. reflexivity. }
    destruct (Z.eq_dec (Z.land (ir_hold r) 512) 0) as [F0 | F1];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0 | W1]].
    1, 2: assert (E1 : fl_s2 s (ir_hold r) = fl_s1 s (ir_hold r))
            by (unfold fl_s2; rewrite Hon; first [rewrite (proj2 (Z.eqb_eq _ _) F0) | rewrite (proj2 (Z.eqb_eq _ _) W0), andb_false_r]; reflexivity);
          rewrite E1; clear E1;
          destruct (fl_off v C s c r R M Hm Hf ltac:(first [left; exact F0 | right; exact W0]) Hhd Hwr HM RI HJ) as (R1 & Hms1 & HJ1);
          destruct (fl_init_core v s (fl_s1 s (ir_hold r)) c r R1 M1 C Hmode Hhd Hck Hlr eq_refl eq_refl (swrap32_range (ir_hold r)) eq_refl
                      HM1 HRC1 HX HJ1 RI CI HN4) as (R' & M' & pc' & Hms2 & HP);
          exists R', M', pc'; split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|];
          apply (arm_post_chain v (mkW s c r) (mkW (fl_s1 s (ir_hold r)) c r) M M1); [exact SB1 | exact HF1 | exact HP].
    (* the header crc on *)
    assert (E1 : fl_s2 s (ir_hold r) = iset_check (fl_s1 s (ir_hold r)) (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]))
      by (unfold fl_s2; rewrite Hon, (proj2 (Z.eqb_neq _ _) F1), (proj2 (Z.eqb_neq _ _) W1); reflexivity).
    rewrite E1. clear E1.
    destruct (fl_tc_call v C s c r R M Hm Hf F1 W1 Hhd Hwr Hck HM RI HJ) as (R1 & Hms1 & HC & HO).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    set (Mb := wbytes (wbytes M1 (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) in *.
    assert (AGb : agree_out (HOLE v) M1 Mb)
      by (unfold Mb; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, M1 x <> None -> Mb x <> None) by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by (unfold Mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    assert (Emap : map bv_unsigned d = [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
      by (rewrite Ed, bytes2_val, !wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    rewrite <- Hlen in Hrdn.
    assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xd04)) (is_check s) (Z.of_nat (length d)) R1) by (rewrite Hlen; exact HC).
    assert (Hret : ret_ok (zw (addr! (AddrP.f_inflate + 0xd04)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crc_call v C ROM ROMok CRC (fl_s1 s (ir_hold r)) c r R1 M1 Mb d _ (is_check s) Hck ltac:(rewrite Hlen; lia) Hret HM1 HRC1 RI AGb Gb Hrdn HCC)
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & HM3 & HRC3 & HF3 & HA).
    rewrite Emap in B10, HA.
    remember (icrc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)]) as A eqn:EA.
    assert (HO2 : FCALL v r R2).
    { unfold FCALL in HO |- *.
        repeat match goal with |- context [getr R2 ?k] => rewrite (Hfr2 k eq_refl) end.
        exact HO. }
    destruct (fl_tc_post v C (fl_s1 s (ir_hold r)) c r R2 mem3 A HM3 RI HA B10 B2 HO2) as (R3 & Hms3 & HJ3).
    destruct (gz_check_mem v C (fl_s1 s (ir_hold r)) c r mem3 A RI HM3 HRC3) as (HMc & HRCc & HFc).
    destruct (fl_init_core v s (iset_check (fl_s1 s (ir_hold r)) A) c r R3 _ C Hmode Hhd ltac:(cbn; lia) Hlr
                eq_refl eq_refl (swrap32_range (ir_hold r)) eq_refl HMc HRCc HX HJ3 RI CI HN4)
      as (R' & M' & pc' & Hms4 & HP).
    exists R', M', pc'. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
    apply (arm_post_chain v (mkW s c r) (mkW (iset_check (fl_s1 s (ir_hold r)) A) c r) M (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)));
      [split; [reflexivity | split; reflexivity] | | exact HP].
    exact (MFRAME_trans v _ _ _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HF1 HF3) HFc).
  Qed.

  Lemma arm_FLAGS_core : forall v s c r R M, ictx v ->
    is_mode s = FLAGS -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x340))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_FLAGS (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck Hlr HM HRC HX HF HV RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (fl_need v C s c r R M HM HRC HF HV RI CI HN4) as HN.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (Z.eq_dec (Z.land (ir_hold r1) 255) 8) as [Hm | Hm].
      + destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [Hf | Hf].
        * rewrite (arm_FLAGS_run s c r r1 EN ltac:(rewrite land_swrap32 by lia; exact Hm) ltac:(rewrite land_swrap32 by lia; exact Hf)).
          destruct (fl_ok_core v s c r1 R1 M C Hmode Hhd Hck Hlr Hm Hf HM1 HRC1 HX1 HJE RI1 CI
                      ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia)) as (R' & M' & pc' & Hms2 & HP).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP].
        * rewrite (arm_FLAGS_bad2 s c r r1 EN ltac:(rewrite land_swrap32 by lia; exact Hm) ltac:(rewrite land_swrap32 by lia; exact Hf)).
          destruct (fl_bad2_run v C s c r1 R1 M Hm Hf HM1 RI1 HJE) as (R2 & Hms2 & HF2 & HV2 & H27).
          destruct (fl_bad_post v s c r1 R2 M (ir_hold r1) MSG_unknown_header_flags_set C Hmode ltac:(unfold MSG_unknown_header_flags_set; lia)
                      HM1 HRC1 HX1 RI1 HF2 HV2 H27) as (R3 & Hms3 & HP).
          exists R3, (fl_mbad v M (ir_hold r1) MSG_unknown_header_flags_set), (arm6p_pc BAD).
          split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
          apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP].
      + rewrite (arm_FLAGS_bad1 s c r r1 EN ltac:(rewrite land_swrap32 by lia; exact Hm)).
        destruct (fl_bad1_run v C s c r1 R1 M Hm HM1 RI1 HJE) as (R2 & Hms2 & HF2 & HV2 & H27).
        destruct (fl_bad_post v s c r1 R2 M (ir_hold r1) MSG_unknown_compression_method C Hmode ltac:(unfold MSG_unknown_compression_method; lia)
                    HM1 HRC1 HX1 RI1 HF2 HV2 H27) as (R3 & Hms3 & HP).
        exists R3, (fl_mbad v M (ir_hold r1) MSG_unknown_compression_method), (arm6p_pc BAD).
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_FLAGS_leave s c r _ EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  Theorem arm_FLAGS_sim : arm_stmt0N FLAGS.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) FLAGS) with arm_FLAGS.
    change (arm6p_pc FLAGS) with (addr! (AddrP.f_inflate + 0x340)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_FLAGS_core v s c r R M C Hmode HD0 (hc_sr_check s SR) (hc_sr_length s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmFLAGS.
End FXG.
