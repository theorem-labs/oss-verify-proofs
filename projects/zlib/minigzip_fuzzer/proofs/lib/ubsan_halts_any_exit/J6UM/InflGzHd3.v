(*        (E12, 2026-10-30): the HEAD arm under every wrap (was InflA_Head3.arm_HEAD_sim, zlib and raw only): after
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   NEEDBITS(16), a gzip header (wrap & 2, hold = 1f 8b) goes to FLAGS (hd_gz_ok); else an odd wrap reads the zlib header
   (InflA_Head3.head_B_sim, from + 0x1044) and an even one is BAD (InflGzHd1.hd_bad0_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import Callee6c InflGzLib InflGzExl3 InflGzCrcB InflA_Head3 InflGzHd1 InflGzHd2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflArmN6.   (* P4c (pc-inflate U5): the N-forms *)
Import InflA_Head3.InflA_Head1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c (pc-inflate U5): the cells4 read branch (InflArmLib6) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section GzHead3.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.
  Hypothesis CRCN : crc32_null_run6j ROM.

  (** LX after the gzip header: mode FLAGS, wbits 15 if it was 0, the flags kept (-1 from HEAD, or the gzip clause) *)
  Lemma hd_gz_lx : forall v s c r1 A, is_mode s = HEAD -> (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) ->
    LX v (mkW s c r1) -> LX v (mkW (iset_check (iset_mode (iset_check (hd_s0 s) 0) FLAGS) A) c (irset_bits (irset_hold r1 0) 0)).
  Proof.
    intros v s c r1 A Hmode Hg HX. unfold LX in *. cbn [w_s w_c w_r] in *.
    destruct HX as (Xwrap & (Xwb & Xwn) & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg).
    assert (Hwr0 : is_wrap s <> 0) by (clear - Hg; lia).
    unfold hd_s0. destruct (Z.eqb_spec (is_wbits s) 0) as [W0 | W1]; cbn.
    - split; [right; exact Hg|]. split.
      { split; [right; lia|]. left. destruct Xwn as [E | (E & _)]; [exact E | lia]. }
      split; [live_mode_tac|]. split.
      { destruct Xflags as [X0 | [(X1 & _ & _) | [(X1 & Xr0) | Xg4]]];
          [left; exact X0 | right; right; right; split; [exact Hg | lia] | exfalso; exact (Hwr0 Xr0) | right; right; right; exact Xg4]. }
      split; [exact Xin|]. split; [exact Xret|]. split; [exact Xmsg|]. split; [exact Xhd|]. split; [bk_side | intros _; exact Hg].
    - split; [right; exact Hg|]. split.
      { split; [right; destruct Xwb as [(E & _) | E]; [contradiction | exact E] | exact Xwn]. }
      split; [live_mode_tac|]. split.
      { destruct Xflags as [X0 | [(X1 & _ & _) | [(X1 & Xr0) | Xg4]]];
          [left; exact X0 | right; right; right; split; [exact Hg | lia] | exfalso; exact (Hwr0 Xr0) | right; right; right; exact Xg4]. }
      split; [exact Xin|]. split; [exact Xret|]. split; [exact Xmsg|]. split; [exact Xhd|]. split; [bk_side | intros _; exact Hg].
  Qed.

  (** the gzip header: + 0xf18 .. FLAGS's code *)
  Lemma hd_gz_ok : forall v s c r1 R M, ictx v ->
    is_mode s = HEAD -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 -> ir_hold r1 = 35615 -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof.
    intros v s c r1 R M C Hmode Hw W2 Hh Hhd HM HRC HX HJ RI.
    pose proof HX as HX0. open_lx HX0.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hwb : 0 <= is_wbits s < 24) by (clear - Xwbits_rng; lia).
    assert (Hg : is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
    { clear - Hw W2.
      assert (Hc : is_wrap s = 1 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 4 \/ is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia.
      destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E in *;
        first [exfalso; apply W2; reflexivity | left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]. }
    destruct (hd_wb_mem v C s c r1 M RI HM HRC) as (HM0 & HRC0 & HF0).
    destruct (hd_gz_c0 v C s c r1 R M Hw W2 Hh Hwb HM RI HJ) as (R1 & Hms1 & A1 & A2 & A11 & HC1).
    assert (Hret0 : ret_ok (zw (addr! (AddrU.f_inflate + 0xf40)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crcn_call v C ROM ROMok CRCN (hd_s0 s) c r1 R1 (hd_wbm v M s) _ Hret0 HM0 HRC0 RI A1 A2 A11)
      as (R2 & mem2 & Hms2 & B10 & B2 & Hfr2 & HM2 & HRC2 & HF2).
    pose proof (hjc_keep v r1 R1 R2 HC1 Hfr2) as HC2.
    destruct (hd_gz_c2 v C (hd_s0 s) c r1 R2 mem2 HM2 RI B10 B2 HC2) as (R3 & Hms3 & HCC0 & HC3).
    destruct (gz_check_mem v C (hd_s0 s) c r1 mem2 0 RI HM2 HRC2) as (HMa & HRCa & HFa).
    set (Ma := wbytes mem2 (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) in *.
    set (Mb := wbytes (wbytes (wbytes mem2 (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 31)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 0))
                 (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 139)) in *.
    assert (AGb : agree_out (HOLE v) Ma Mb).
    { unfold Mb, Ma. apply (hole_wbytes v C); [| lia | cbn; lia].
      apply agree_out_wb2. apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia]. }
    assert (Gb : forall x, Ma x <> None -> Mb x <> None).
    { intros x Hx. unfold Mb. apply wbytes_grows. revert x Hx. unfold Ma. apply grows_wb2. intros y Hy. apply wbytes_grows. exact Hy. }
    assert (D0 : cell s6u_segs Mb (cv_sp v - 256 + 148) 1 31)
      by (unfold Mb; repeat (apply cell_write_other; [| lia | lia | lia | cbn; lia | cbn; lia]); apply cell_write_same; lia).
    assert (D1 : cell s6u_segs Mb (cv_sp v - 256 + 148 + 1) 1 139)
      by (replace (cv_sp v - 256 + 148 + 1) with (cv_sp v - 256 + 149) by lia; unfold Mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 256 + 148) 31 139 ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    assert (Emap : map bv_unsigned d = [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) by (rewrite Ed, bytes2_val; reflexivity).
    rewrite <- Hlen in Hrdn.
    assert (HCC : CCALL v (addr! (AddrU.f_inflate + 0xf70)) 0 (Z.of_nat (length d)) R3) by (rewrite Hlen; exact HCC0).
    assert (Hret2 : ret_ok (zw (addr! (AddrU.f_inflate + 0xf70)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crc_call v C ROM ROMok CRC (iset_check (hd_s0 s) 0) c r1 R3 Ma Mb d _ 0 ltac:(lia) ltac:(rewrite Hlen; lia) Hret2 HMa HRCa RI AGb Gb Hrdn HCC)
      as (R4 & mem4 & Hms4 & B10' & B2' & Hfr4 & HM4 & HRC4 & HF4 & HA).
    rewrite Emap in B10', HA.
    change (icrc32_upd 0 [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) with (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) in B10', HA.
    remember (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) as A eqn:EA.
    pose proof (hjc_keep v r1 R3 R4 HC3 Hfr4) as HC4.
    destruct (hd_gz_post v C (iset_check (hd_s0 s) 0) c r1 R4 mem4 A HM4 RI HA B10' B2' HC4) as (R5 & Hms5 & HF5 & HV5).
    set (r2 := irset_bits (irset_hold r1 0) 0) in *.
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r1; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    destruct (gz_mode_mem v C (iset_check (hd_s0 s) 0) c r1 mem4 FLAGS RI HM4 HRC4) as (HM6 & HRC6 & HF6).
    change (Z_to_le_bytes 4 FLAGS) with (Z_to_le_bytes 4 16181) in HM6, HRC6, HF6.
    destruct (gz_check_mem v C (iset_mode (iset_check (hd_s0 s) 0) FLAGS) c r2 (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) A RI2 HM6 HRC6)
      as (HM7 & HRC7 & HF7).
    assert (ES : iset_mode (hd_gz s) FLAGS = iset_check (iset_mode (iset_check (hd_s0 s) 0) FLAGS) A).
    { rewrite EA. clear - s. unfold hd_gz, hd_s0. destruct (is_wbits s =? 0); destruct s; reflexivity. }
    rewrite ES.
    set (sF := iset_check (iset_mode (iset_check (hd_s0 s) 0) FLAGS) A) in *.
    set (MF := wbytes (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    pose proof HF5 as HF5'. unfold LFIX, INF_FRAME in HF5'. destruct HF5' as (G2 & G27 & G13 & G8 & G11 & G1 & G3 & G4).
    destruct (disp6u v sF c r2 R5 MF C HM7 G2 G27 ltac:(subst sF; cbn; unfold HEAD, FLAGS; lia)) as (R6 & Hms6 & G26' & Hfr6).
    exists R6, MF, (arm6_pc (is_mode sF)). split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
      eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HM7|]. split; [exact HRC7|]. split.
      + subst sF r2. exact (hd_gz_lx v s c r1 A Hmode Hg HX).
      + unfold LREG_arm. split; [| split].
        * unfold LFIX, INF_FRAME. repeat split; rewrite Hfr6 by reflexivity; assumption.
        * unfold LVARS in HV5 |- *. cbn [w_r] in HV5 |- *. destruct HV5 as (V24 & V9 & V22 & V18 & V25).
          repeat split; rewrite Hfr6 by reflexivity; assumption.
        * intros _. exact G26'.
    - subst sF. unfold same_blocks. cbn [w_s]. unfold hd_s0.
      destruct (Z.eqb_spec (is_wbits s) 0) as [W0 | W1]; cbn; [rewrite W0; repeat split; reflexivity | repeat split; reflexivity].
    - cbn [w_r]. subst r2. cbn [ir_put irset_bits irset_hold].
      eapply MFRAME_trans; [exact HF0|]. eapply MFRAME_trans; [exact HF2|]. eapply MFRAME_trans; [exact HFa|].
      eapply MFRAME_trans; [exact HF4|]. eapply MFRAME_trans; [exact HF6 | exact HF7].
  Qed.

  Theorem arm_HEAD_sim : arm_stmt0N HEAD.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) HEAD) with (arm_HEAD ivar_ref).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof HD0 as Hhd.
    destruct (Z.eq_dec (is_wrap s) 0) as [Xw0 | Xwn0].
    { (* E10 (      ): raw *) rewrite (arm_HEAD_raw s c r Xw0). exact (head_raw v C s c r R M Hmode Xw0 HM HRC HX HF HV RI CI). }
    assert (Hwc : is_wrap s = 1 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7).
    { clear - Xwrap Xwn0. destruct Xwrap as [[[E|E] | (E & _)] | [E|[E|[E|E]]]]; rewrite E in *; clear - Xwn0; tauto || lia. }
    assert (Hw : 0 < is_wrap s < 8) by (clear - Hwc; lia).
    pose proof (head_need v C s c r R M Hw HM HRC HF HV RI CI HN4) as HN.
    destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb16).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      pose proof RI1 as RI1'. unfold RINV in RI1'. destruct RI1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rb1 & Rh1).
      assert (WBR : is_wbits s = 0 \/ 8 <= is_wbits s <= 23) by (destruct Xwbits as ([(E & _) | E] & _); [left; exact E | right; exact E]).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
        destruct Xflags as [X0 | [(X1 & XM & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; exact (Xwn0 Xr0)
          | right; right; right; exact Xg4].
        split; [exact X1|]. split; [exact XM|]. rewrite Q2, Q4. exact XO. }
      assert (Hgz : (Z.land (is_wrap s) 2 <> 0 /\ ir_hold r1 = 35615) \/ (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615)).
      { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [E|E]; [right; left; exact E|].
        destruct (Z.eq_dec (ir_hold r1) 35615) as [E2|E2]; [left; split; assumption | right; right; exact E2]. }
      destruct Hgz as [(W2 & H35) | Hng].
      + (* the gzip header *)
        rewrite (arm_HEAD_gz s c r r1 Hw W2 EN H35).
        destruct (hd_gz_ok v s c r1 R1 M C Hmode Hw W2 H35 Hhd HM1 HRC1 HX1 HJE RI1) as (R' & M' & pc' & Hms2 & HP2).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP2].
      + destruct (hd_to_1044 v C s c r1 R1 M Hw Hng HM1 RI1 HJE) as (R2 & Hms2 & HJE2).
        destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W10 | W11].
        * (* an even wrap: BAD *)
          assert (Hw26 : is_wrap s = 2 \/ is_wrap s = 6).
          { clear - Hwc W10. destruct Hwc as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *; first [exfalso; cbv in W10; discriminate W10 | left; reflexivity | right; reflexivity]. }
          rewrite (arm_HEAD_bad0 s c r r1 Hw W10 Hng EN).
          destruct (hd_bad0_ok v C s c r1 R2 M Hmode Hw26 Hhd HM1 HRC1 HX1 HJE2 RI1) as (R' & M' & pc' & Hms3 & HP3).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
          apply (arm_post_rebase v _ c r c r1); [symmetry; exact Q1 | exact HP3].
        * (* an odd wrap: the zlib header *)
          assert (Hw4 : is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7).
          { clear - Hwc W11. destruct Hwc as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *;
              first [exfalso; apply W11; reflexivity | left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]. }
          rewrite (arm_HEAD_run s c r s c r1 Hw4 Hng EN eq_refl ltac:(clear - Hb16 Rb1; lia) Rh1).
          destruct (head_B_sim v C s c r1 R2 M Hmode Hw4 WBR Hhd HM1 HRC1 HX1 HJE2 RI1 CI Hb16) as (R' & M' & pc' & Hms3 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_HEAD_leave s c r _ Hw EN).
      exists R1, M, pc6_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
      destruct Xflags as [X0 | [(X1 & XM & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; exact (Xwn0 Xr0)
        | right; right; right; exact Xg4].
      split; [exact X1|]. split; [exact XM|]. rewrite Q2, Q4. exact XO.
  Qed.
End GzHead3.
End FXG.
